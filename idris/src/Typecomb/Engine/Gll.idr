-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified Dense-Arena GLL + Leo Right-Recursion + 1-Token `FIRST` Batch Guard
||| + Pure Persistent Streaming `ParseState`.
|||
||| Architecture:
||| - ONE shared compiled `GllTable nTok` (slots, states, predict masks) built
|||   from `VerifiedGrammar nTok` and shared between batch and streaming modes.
||| - **Batch Mode (`runGllBatch`):**
|||   Runs inside `HasIO io =>` over dense `IntArena` / generation-stamped flat
|||   `Buffer` tables (O(1) per-token reset, ZERO `Nat` cursor arithmetic),
|||   pruning dead branches via 1-token `FIRST`/`FOLLOW` lookahead BEFORE GSS
|||   node/edge allocation and compressing quasi-deterministic right-recursive
|||   chains via Leo's algorithm ($O(n)$ time and space).
||| - **Pure Persistent Streaming (`ParseState`):**
|||   100% pure persistent step-by-step parser (`initStream`, `feedStream`,
|||   `streamAlive`, `streamCanFinish`, `streamExpected`, `finishStream`)
|||   backed by a structurally total persistent AVL `IntMap` with full `SymGuard`
|||   constraint propagation and exact live `expected` token computation.
module Typecomb.Engine.Gll

import Data.Bits
import Data.Buffer
import Data.Fin
import Data.IOArray.Prims
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.Vect
import Typecomb.Compile.Analyze
import Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Cursor
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Syn
import Typecomb.Engine.Det
import Typecomb.Engine.Sppf

%default total

------------------------------------------------------------------------------
-- Structurally Total Pure Persistent AVL `IntMap a` (O(log n), Zero Nat)
------------------------------------------------------------------------------

data IntMap : Type -> Type where
  IMEmpty : IntMap a
  IMNode  : (h : Int) -> (key : Int) -> (val : a) -> (left : IntMap a) -> (right : IntMap a) -> IntMap a

imHeight : IntMap a -> Int
imHeight IMEmpty = 0
imHeight (IMNode h _ _ _ _) = h

imMkNode : Int -> a -> IntMap a -> IntMap a -> IntMap a
imMkNode k v l r =
  let hl = imHeight l
      hr = imHeight r
      h  = 1 + (if hl >= hr then hl else hr)
  in IMNode h k v l r

imRotRight : IntMap a -> IntMap a
imRotRight (IMNode _ k v (IMNode _ lk lv ll lr) r) =
  imMkNode lk lv ll (imMkNode k v lr r)
imRotRight t = t

imRotLeft : IntMap a -> IntMap a
imRotLeft (IMNode _ k v l (IMNode _ rk rv rl rr)) =
  imMkNode rk rv (imMkNode k v l rl) rr
imRotLeft t = t

imBalance : Int -> a -> IntMap a -> IntMap a -> IntMap a
imBalance k v l r =
  let bf = imHeight l - imHeight r
  in if bf > 1
       then case l of
              IMNode _ lk lv ll lr =>
                if imHeight ll >= imHeight lr
                  then imRotRight (imMkNode k v l r)
                  else imRotRight (imMkNode k v (imRotLeft l) r)
              IMEmpty => imMkNode k v l r
       else if bf < -1
         then case r of
                IMNode _ rk rv rl rr =>
                  if imHeight rr >= imHeight rl
                    then imRotLeft (imMkNode k v l r)
                    else imRotLeft (imMkNode k v l (imRotRight r))
                IMEmpty => imMkNode k v l r
         else imMkNode k v l r

imLookup : Int -> IntMap a -> Maybe a
imLookup _ IMEmpty = Nothing
imLookup target (IMNode _ k v l r) =
  if target < k then imLookup target l
  else if target > k then imLookup target r
  else Just v

imInsert : Int -> a -> IntMap a -> IntMap a
imInsert k v IMEmpty = IMNode 1 k v IMEmpty IMEmpty
imInsert k v (IMNode _ nk nv l r) =
  if k < nk then imBalance nk nv (imInsert k v l) r
  else if k > nk then imBalance nk nv l (imInsert k v r)
  else imMkNode k v l r

imFoldAsc : (acc -> Int -> a -> acc) -> acc -> IntMap a -> acc
imFoldAsc _ acc IMEmpty = acc
imFoldAsc f acc (IMNode _ k v l r) =
  let acc1 = imFoldAsc f acc l
      acc2 = f acc1 k v
  in imFoldAsc f acc2 r

------------------------------------------------------------------------------
-- Shared Compiled GLL Slot & State Grammar Table (`GllTable nTok`)
------------------------------------------------------------------------------

||| Closed classification of a single grammar slot in `GllTable`.
public export
data SlotKind : (nTok : Nat) -> Type where
  SlotEnd     : SlotKind nTok
  SlotTok     : (tokId : Int) -> SlotKind nTok
  SlotCall    : (targetState : Int) -> SlotKind nTok
  SlotGuard   : (positive : Bool) -> (mask : BitMask nTok) -> SlotKind nTok
  SlotControl : (op : ControlOp) -> SlotKind nTok

||| Metadata for one dense grammar slot (`0 <= slotId < nSlots`).
public export
record GllSlot (nTok : Nat) where
  constructor MkGllSlot
  slotId     : Int
  stateId    : Int
  branchIdx  : Int
  origRule   : Int
  origBranch : Int
  dotPos     : Int
  synBefore  : Int
  isEnd      : Bool
  kind       : SlotKind nTok

dummyGllSlot : GllSlot nTok
dummyGllSlot = MkGllSlot 0 0 0 0 0 0 0 True SlotEnd

||| Per-branch entry metadata inside a `GllStateMeta`.
public export
record GllBranchMeta (nTok : Nat) where
  constructor MkGllBranchMeta
  firstSlot   : Int
  branchIdx   : Int
  origRule    : Int
  origBranch  : Int
  isNullable  : Bool
  predictMask : BitMask nTok

||| Per-state metadata in `GllTable`.
public export
record GllStateMeta (nTok : Nat) where
  constructor MkGllStateMeta
  stateId  : Int
  origRule : Int
  branches : List (GllBranchMeta nTok)

dummyGllStateMeta : GllStateMeta nTok
dummyGllStateMeta = MkGllStateMeta 0 0 []

||| Shared pure compiled GLL grammar table used by both `runGllBatch` and
||| persistent streaming `ParseState`.
public export
record GllTable (nTok : Nat) where
  constructor MkGllTable
  nStates    : Int
  nSlots     : Int
  nTokInt    : Int
  entryState : Int
  usesLayout : Bool
  slotsMap   : IntMap (GllSlot nTok)
  statesMap  : IntMap (GllStateMeta nTok)

slotLookup : GllTable nTok -> Int -> GllSlot nTok
slotLookup tbl sid = case imLookup sid tbl.slotsMap of
  Just sl => sl
  Nothing => dummyGllSlot

stateLookup : GllTable nTok -> Int -> GllStateMeta nTok
stateLookup tbl stId = case imLookup stId tbl.statesMap of
  Just sm => sm
  Nothing => dummyGllStateMeta

symToSlotKind : FlatSym nTok nSt -> (SlotKind nTok, Bool)
symToSlotKind (SymTok tok)      = (SlotTok (intOf tok), True)
symToSlotKind (SymCall target)  = (SlotCall (intOf target), True)
symToSlotKind (SymGuard p m)    = (SlotGuard p m, False)
symToSlotKind (SymControl op)   = (SlotControl op, False)

compileBranchSlots : (stId, brIdx, origRule, origBranch, dotPos, synCnt, nextSlotId : Int) ->
                     List (FlatSym nTok nSt) ->
                     IntMap (GllSlot nTok) ->
                     (Int, IntMap (GllSlot nTok))
compileBranchSlots stId brIdx origRule origBranch dotPos synCnt sid [] smap =
  let endSlot = MkGllSlot sid stId brIdx origRule origBranch dotPos synCnt True SlotEnd
  in (sid + 1, imInsert sid endSlot smap)
compileBranchSlots stId brIdx origRule origBranch dotPos synCnt sid (sym :: rest) smap =
  let (sk, isSyn) = symToSlotKind sym
      sl = MkGllSlot sid stId brIdx origRule origBranch dotPos synCnt False sk
      smap1 = imInsert sid sl smap
      synNext = if isSyn then synCnt + 1 else synCnt
  in compileBranchSlots stId brIdx origRule origBranch (dotPos + 1) synNext (sid + 1) rest smap1

compileStateBranchesGll : (stId : Int) ->
                          List (FlatBranch nTok nSt, BitMask nTok) ->
                          Int ->
                          IntMap (GllSlot nTok) ->
                          SnocList (GllBranchMeta nTok) ->
                          (Int, IntMap (GllSlot nTok), List (GllBranchMeta nTok))
compileStateBranchesGll _ [] nextSid smap acc = (nextSid, smap, acc <>> [])
compileStateBranchesGll stId ((br, pMask) :: rest) nextSid smap acc =
  let firstSid = nextSid
      brIdxInt : Int = cast br.branchIdx
      origRInt : Int = cast br.origRule
      origBInt : Int = cast br.origBranch
      (nextSid1, smap1) = compileBranchSlots stId brIdxInt origRInt origBInt 0 0 firstSid br.rhs smap
      meta = MkGllBranchMeta firstSid brIdxInt origRInt origBInt br.isNullable pMask
  in compileStateBranchesGll stId rest nextSid1 smap1 (acc :< meta)

compileAllStatesGll : {nTok : Nat} ->
                      (g : FlatGrammar nTok) ->
                      AnalysisResult nTok g.nStates ->
                      List (Fin g.nStates) ->
                      Int ->
                      IntMap (GllSlot nTok) ->
                      IntMap (GllStateMeta nTok) ->
                      (Int, IntMap (GllSlot nTok), IntMap (GllStateMeta nTok))
compileAllStatesGll _ _ [] nextSid slotM stateM = (nextSid, slotM, stateM)
compileAllStatesGll g an (stFin :: rest) nextSid slotM stateM =
  let stRec = index stFin g.states
      stId  = finToInt stFin
      preds = index stFin an.branchPredict
      pairs = zip stRec.branches preds
      (nextSid1, slotM1, brMetas) = compileStateBranchesGll stId pairs nextSid slotM [<]
      stMeta = MkGllStateMeta stId (cast stRec.origRule) brMetas
      stateM1 = imInsert stId stMeta stateM
  in compileAllStatesGll g an rest nextSid1 slotM1 stateM1

||| Compile a `VerifiedGrammar nTok` purely into the shared `GllTable nTok`.
export
buildGllTable : {nTok : Nat} -> VerifiedGrammar nTok -> GllTable nTok
buildGllTable {nTok} vg =
  withVerifiedGrammar vg $ \g, _, an, _ =>
    let (nSlots, slotM, stateM) = compileAllStatesGll g an (allFinsList g.nStates) 0 IMEmpty IMEmpty
    in MkGllTable (cast g.nStates) nSlots (cast nTok) (intOf g.entryState) g.usesLayout slotM stateM

------------------------------------------------------------------------------
-- Pure Lookahead Guard Constraint (`GuardCond nTok`, for Streaming `SymGuard`)
------------------------------------------------------------------------------

record GuardCond (nTok : Nat) where
  constructor MkGuardCond
  hasReq     : Bool
  reqMask    : BitMask nTok
  forbidMask : BitMask nTok
  allowEof   : Bool

emptyGuard : GuardCond nTok
emptyGuard = MkGuardCond False emptyMask emptyMask True

Eq (GuardCond nTok) where
  a == b =
    a.hasReq == b.hasReq &&
    a.allowEof == b.allowEof &&
    a.forbidMask == b.forbidMask &&
    (not a.hasReq || a.reqMask == b.reqMask)

applyGuardOp : Bool -> BitMask nTok -> GuardCond nTok -> GuardCond nTok
applyGuardOp False mask g =
  MkGuardCond g.hasReq g.reqMask (union g.forbidMask mask) g.allowEof
applyGuardOp True mask g =
  let req' = if g.hasReq then intersect g.reqMask mask else mask
  in MkGuardCond True req' g.forbidMask False

andGuardCond : GuardCond nTok -> GuardCond nTok -> GuardCond nTok
andGuardCond a b =
  let (hr, rm) = case (a.hasReq, b.hasReq) of
                   (False, False) => (False, emptyMask)
                   (True,  False) => (True, a.reqMask)
                   (False, True)  => (True, b.reqMask)
                   (True,  True)  => (True, intersect a.reqMask b.reqMask)
  in MkGuardCond hr rm (union a.forbidMask b.forbidMask) (a.allowEof && b.allowEof)

isEmptyGuardCond : GuardCond nTok -> Bool
isEmptyGuardCond g = not g.hasReq && g.allowEof && isEmpty g.forbidMask

guardAllowsIntTok : {nTok : Nat} -> GuardCond nTok -> Int -> Bool
guardAllowsIntTok {nTok} g tok =
  if tok < 0 then False
  else case natToFin (cast tok) nTok of
         Nothing => False
         Just f  =>
           not (member f g.forbidMask) && (not g.hasReq || member f g.reqMask)

guardIsSatisfiable : {nTok : Nat} -> GuardCond nTok -> Bool
guardIsSatisfiable {nTok} g =
  if g.allowEof then True
  else if g.hasReq then not (isEmpty (diff g.reqMask g.forbidMask))
  else not (isEmpty (diff (fullMask {n = nTok}) g.forbidMask))

memberIntBitMask : {nTok : Nat} -> Int -> BitMask nTok -> Bool
memberIntBitMask {nTok} tok m =
  if tok < 0 then False
  else case natToFin (cast tok) nTok of
         Nothing => False
         Just f  => member f m

intToTokIdGll : {nTok : Nat} -> Int -> Maybe (TokId nTok)
intToTokIdGll {nTok} i =
  if i < 0 then Nothing
  else case natToFin (cast i) nTok of
         Just f  => Just (MkTokId f)
         Nothing => Nothing

------------------------------------------------------------------------------
-- Pure Persistent Streaming GLL Engine (`ParseState nTok`)
------------------------------------------------------------------------------

record StreamTok where
  constructor MkStreamTok
  stTokId     : Int
  stAux       : Bits32
  stByteStart : Int
  stByteEnd   : Int

record StreamGssEdge where
  constructor MkStreamGssEdge
  seNextSlot     : Int
  seLeftNode     : SppfNodeId
  seParentGss    : Int
  seLeoTarget    : Int   -- -1 if none
  seLeoInnerStep : Int   -- -1 if none

streamEdgeMatches : Int -> SppfNodeId -> Int -> StreamGssEdge -> Bool
streamEdgeMatches ns lf par e =
  e.seNextSlot == ns && e.seLeftNode == lf && e.seParentGss == par

record StreamGssNode (nTok : Nat) where
  constructor MkStreamGssNode
  sgId         : Int
  sgStateId    : Int
  sgStartPos   : Int
  sgEntryGuard : GuardCond nTok
  sgEdges      : List StreamGssEdge

record StreamFrontierItem where
  constructor MkStreamFrontierItem
  sfSlot     : Int
  sfLeftNode : SppfNodeId
  sfGssId    : Int

data StreamWork : (nTok : Nat) -> Type where
  SWDesc     : (slot : Int) -> (left : SppfNodeId) -> (gssId : Int) -> (guard : GuardCond nTok) -> StreamWork nTok
  SWComplete : (origRule : Int) -> (origBranch : Int) -> (left : SppfNodeId) -> (right : SppfNodeId) ->
               (gssId : Int) -> (guard : GuardCond nTok) -> StreamWork nTok
  SWLeo      : (targetGss : Int) -> (innerStep : Int) -> (tailNode : SppfNodeId) -> (guard : GuardCond nTok) -> StreamWork nTok

record StreamStepCtx (nTok : Nat) where
  constructor MkStreamStepCtx
  scTable       : GllTable nTok
  scBuildForest : Bool
  scPos         : Int
  scRootGss     : Int
  scNextGss     : Int
  scNextNode    : Int
  scNextLeo     : Int
  scGssMap      : IntMap (StreamGssNode nTok)
  scSppfMap     : IntMap SppfNode
  scLeoMap      : IntMap LeoStep
  -- Per-step ephemeral maps (fresh each step; zero mutation of prior ParseState!):
  scGssHere     : IntMap (List (GuardCond nTok, Int))
  scPoppedHere  : IntMap (List (GuardCond nTok, SppfNodeId))
  scInterHere   : IntMap (List (Int, SppfNodeId))
  scSeenHere    : IntMap (List (Int, SppfNodeId, GuardCond nTok))
  scFrontier    : IntMap (List StreamFrontierItem)
  scWork        : SnocList (StreamWork nTok)
  scNewEdges    : SnocList (Int, StreamGssEdge) -- (targetGssId, edge)
  scAccept      : Maybe SppfNodeId

||| Pure persistent step-by-step GLL parser state supporting incremental
||| `feedStream`, live `streamExpected`, `streamAlive`, `streamCanFinish`, and
||| `finishStream`.
export
record ParseState (nTok : Nat) where
  constructor MkParseState
  psTable       : GllTable nTok
  psBuildForest : Bool
  psPos         : Int
  psAlive       : Bool
  psRootGss     : Int
  psNextGss     : Int
  psNextNode    : Int
  psNextLeo     : Int
  psGssMap      : IntMap (StreamGssNode nTok)
  psSppfMap     : IntMap SppfNode
  psLeoMap      : IntMap LeoStep
  psFrontier    : IntMap (List StreamFrontierItem)
  psAccept      : Maybe SppfNodeId
  psTokens      : SnocList StreamTok
  psMaxByteEnd  : Int
  psFailure     : Maybe (ParseError (TokId nTok))

streamAddFrontier : Int -> StreamFrontierItem -> StreamStepCtx nTok -> StreamStepCtx nTok
streamAddFrontier tokId item ctx =
  let old = case imLookup tokId ctx.scFrontier of
              Just xs => xs
              Nothing => []
  in { scFrontier := imInsert tokId (item :: old) ctx.scFrontier } ctx

streamHasSeen : Int -> Int -> SppfNodeId -> GuardCond nTok -> IntMap (List (Int, SppfNodeId, GuardCond nTok)) -> Bool
streamHasSeen gssId slotId left g m =
  case imLookup gssId m of
    Nothing => False
    Just xs => any (\(s, l, gg) => s == slotId && l == left && gg == g) xs

streamEnqueueDesc : Int -> SppfNodeId -> Int -> GuardCond nTok -> StreamStepCtx nTok -> StreamStepCtx nTok
streamEnqueueDesc slotId left gssId guard ctx =
  if streamHasSeen gssId slotId left guard ctx.scSeenHere
    then ctx
    else
      let old = case imLookup gssId ctx.scSeenHere of
                  Just xs => xs
                  Nothing => []
          seen1 = imInsert gssId ((slotId, left, guard) :: old) ctx.scSeenHere
      in { scSeenHere := seen1, scWork := ctx.scWork :< SWDesc slotId left gssId guard } ctx

addUniqueFamily : PackedFamily -> List PackedFamily -> List PackedFamily
addUniqueFamily fam fams = if elem fam fams then fams else fams ++ [fam]

addUniqueLeo : LeoFamily -> List LeoFamily -> List LeoFamily
addUniqueLeo lf leos = if elem lf leos then leos else leos ++ [lf]

streamInternInter : Int -> Int -> Int -> Int -> SppfNodeId -> SppfNodeId ->
                    StreamStepCtx nTok -> (SppfNodeId, StreamStepCtx nTok)
streamInternInter slotId parentGss origRule origBranch left right ctx =
  if not ctx.scBuildForest
    then (-1, ctx)
    else
      let existingOpt = case imLookup parentGss ctx.scInterHere of
                          Nothing => Nothing
                          Just ps => map snd (find (\(sl, _) => sl == slotId) ps)
      in case existingOpt of
           Just nid =>
             let fam = MkPackedFamily origRule origBranch left right
                 sppf1 = case imLookup nid ctx.scSppfMap of
                           Nothing => ctx.scSppfMap
                           Just nd => imInsert nid ({ families := addUniqueFamily fam nd.families } nd) ctx.scSppfMap
             in (nid, { scSppfMap := sppf1 } ctx)
           Nothing =>
             let nid = ctx.scNextNode
                 sl  = slotLookup ctx.scTable slotId
                 lPos = case imLookup parentGss ctx.scGssMap of
                          Just g  => g.sgStartPos
                          Nothing => ctx.scPos
                 fam = MkPackedFamily origRule origBranch left right
                 nd  = MkSppfNode nid (SppfInter sl.stateId sl.branchIdx sl.dotPos lPos ctx.scPos) [fam] []
                 oldInter = case imLookup parentGss ctx.scInterHere of
                              Just xs => xs
                              Nothing => []
                 inter1 = imInsert parentGss ((slotId, nid) :: oldInter) ctx.scInterHere
                 sppf1  = imInsert nid nd ctx.scSppfMap
             in (nid, { scNextNode := nid + 1, scInterHere := inter1, scSppfMap := sppf1 } ctx)

streamPushCont : Int -> SppfNodeId -> Int -> SppfNodeId -> GuardCond nTok ->
                 StreamStepCtx nTok -> StreamStepCtx nTok
streamPushCont nextSlot left parentGss child guard ctx =
  let sl = slotLookup ctx.scTable nextSlot
  in if sl.isEnd
       then { scWork := ctx.scWork :< SWComplete sl.origRule sl.origBranch left child parentGss guard } ctx
       else if sl.synBefore <= 1
         then streamEnqueueDesc nextSlot child parentGss guard ctx
         else
           let (interId, ctx1) = streamInternInter nextSlot parentGss sl.origRule sl.origBranch left child ctx
           in streamEnqueueDesc nextSlot interId parentGss guard ctx1

streamSeedBranches : {nTok : Nat} -> Int -> GuardCond nTok -> List (GllBranchMeta nTok) ->
                     StreamStepCtx nTok -> StreamStepCtx nTok
streamSeedBranches _ _ [] ctx = ctx
streamSeedBranches gssId guard (br :: rest) ctx =
  let sl = slotLookup ctx.scTable br.firstSlot
      ctx1 = case sl.kind of
               SlotTok t =>
                 if guardAllowsIntTok guard t
                   then streamAddFrontier t (MkStreamFrontierItem br.firstSlot (-1) gssId) ctx
                   else ctx
               SlotEnd        => streamEnqueueDesc br.firstSlot (-1) gssId guard ctx
               SlotCall _     => streamEnqueueDesc br.firstSlot (-1) gssId guard ctx
               SlotGuard _ _  => streamEnqueueDesc br.firstSlot (-1) gssId guard ctx
               SlotControl _  => streamEnqueueDesc br.firstSlot (-1) gssId guard ctx
  in streamSeedBranches gssId guard rest ctx1

streamGssFor : {nTok : Nat} -> Int -> GuardCond nTok -> StreamStepCtx nTok -> (Int, Bool, StreamStepCtx nTok)
streamGssFor stateId guard ctx =
  let existingOpt = case imLookup stateId ctx.scGssHere of
                      Nothing => Nothing
                      Just ps => map snd (find (\(g, _) => g == guard) ps)
  in case existingOpt of
       Just gid => (gid, False, ctx)
       Nothing =>
         let gid = ctx.scNextGss
             node = MkStreamGssNode gid stateId ctx.scPos guard []
             oldHere = case imLookup stateId ctx.scGssHere of
                         Just xs => xs
                         Nothing => []
             ctx1 = { scNextGss := gid + 1
                    , scGssMap  := imInsert gid node ctx.scGssMap
                    , scGssHere := imInsert stateId ((guard, gid) :: oldHere) ctx.scGssHere
                    } ctx
             stMeta = stateLookup ctx1.scTable stateId
             ctx2 = streamSeedBranches gid guard stMeta.branches ctx1
         in (gid, True, ctx2)

streamDeliverPopped : Int -> SppfNodeId -> Int -> List (GuardCond nTok, SppfNodeId) ->
                      StreamStepCtx nTok -> StreamStepCtx nTok
streamDeliverPopped _ _ _ [] ctx = ctx
streamDeliverPopped nextSlot left parentGss ((popG, popNid) :: rest) ctx =
  let ctx1 = streamPushCont nextSlot left parentGss popNid popG ctx
  in streamDeliverPopped nextSlot left parentGss rest ctx1

streamProcessDesc : {nTok : Nat} -> Int -> SppfNodeId -> Int -> GuardCond nTok ->
                    StreamStepCtx nTok -> StreamStepCtx nTok
streamProcessDesc slotId left gssId guard ctx =
  let sl = slotLookup ctx.scTable slotId
  in case sl.kind of
       SlotEnd =>
         { scWork := ctx.scWork :< SWComplete sl.origRule sl.origBranch left (-1) gssId guard } ctx
       SlotTok t =>
         if guardAllowsIntTok guard t
           then streamAddFrontier t (MkStreamFrontierItem slotId left gssId) ctx
           else ctx
       SlotGuard pos mask =>
         let g1 = applyGuardOp pos mask guard
         in if guardIsSatisfiable g1
              then streamEnqueueDesc (slotId + 1) left gssId g1 ctx
              else ctx
       SlotControl _ =>
         streamEnqueueDesc (slotId + 1) left gssId guard ctx
       SlotCall targetSt =>
         let (vId, created, ctx1) = streamGssFor targetSt guard ctx
             nextSl = slotId + 1
             mV = imLookup vId ctx1.scGssMap
         in case mV of
              Nothing => ctx1
              Just vNode =>
                if any (streamEdgeMatches nextSl left gssId) vNode.sgEdges
                  then ctx1
                  else
                    let edge = MkStreamGssEdge nextSl left gssId (-1) (-1)
                        vNode1 = { sgEdges := edge :: vNode.sgEdges } vNode
                        ctx2 = { scGssMap := imInsert vId vNode1 ctx1.scGssMap
                               , scNewEdges := ctx1.scNewEdges :< (vId, edge)
                               } ctx1
                    in if created
                         then ctx2
                         else case imLookup vId ctx2.scPoppedHere of
                                Nothing   => ctx2
                                Just pops => streamDeliverPopped nextSl left gssId pops ctx2

streamPopEdges : SppfNodeId -> GuardCond nTok -> List StreamGssEdge ->
                 StreamStepCtx nTok -> StreamStepCtx nTok
streamPopEdges _ _ [] ctx = ctx
streamPopEdges nid guard (e :: rest) ctx =
  let ctx1 = if e.seLeoTarget >= 0
               then { scWork := ctx.scWork :< SWLeo e.seLeoTarget e.seLeoInnerStep nid guard } ctx
               else streamPushCont e.seNextSlot e.seLeftNode e.seParentGss nid guard ctx
  in streamPopEdges nid guard rest ctx1

streamCompleteWith : Int -> Maybe PackedFamily -> Maybe LeoFamily -> GuardCond nTok ->
                     StreamStepCtx nTok -> StreamStepCtx nTok
streamCompleteWith gssId mFam mLeo guard ctx =
  let existingOpt = case imLookup gssId ctx.scPoppedHere of
                      Nothing => Nothing
                      Just ps => map snd (find (\(g, _) => g == guard) ps)
  in case existingOpt of
       Just nid =>
         if not ctx.scBuildForest
           then ctx
           else case imLookup nid ctx.scSppfMap of
                  Nothing => ctx
                  Just nd =>
                    let nd1 = case mFam of
                                Just f  => { families := addUniqueFamily f nd.families } nd
                                Nothing => nd
                        nd2 = case mLeo of
                                Just l  => { leoFamilies := addUniqueLeo l nd1.leoFamilies } nd1
                                Nothing => nd1
                    in { scSppfMap := imInsert nid nd2 ctx.scSppfMap } ctx
       Nothing =>
         let (nid, ctx1) =
               if ctx.scBuildForest
                 then
                   let id0 = ctx.scNextNode
                       (stId, sPos) = case imLookup gssId ctx.scGssMap of
                                        Just g  => (g.sgStateId, g.sgStartPos)
                                        Nothing => (0, ctx.scPos)
                       origR = (stateLookup ctx.scTable stId).origRule
                       fams = case mFam of Just f => [f]; Nothing => []
                       leos = case mLeo of Just l => [l]; Nothing => []
                       nd = MkSppfNode id0 (SppfNonterm stId origR sPos ctx.scPos) fams leos
                   in (id0, { scNextNode := id0 + 1, scSppfMap := imInsert id0 nd ctx.scSppfMap } ctx)
                 else (0, ctx)
             oldPops = case imLookup gssId ctx1.scPoppedHere of
                         Just xs => xs
                         Nothing => []
             pops1 = imInsert gssId ((guard, nid) :: oldPops) ctx1.scPoppedHere
             acc1 = if gssId == ctx1.scRootGss && guard.allowEof
                      then Just nid
                      else ctx1.scAccept
             ctx2 = { scPoppedHere := pops1, scAccept := acc1 } ctx1
         in case imLookup gssId ctx2.scGssMap of
              Nothing => ctx2
              Just g  => streamPopEdges nid guard g.sgEdges ctx2

streamRunClosure : {nTok : Nat} -> StreamStepCtx nTok -> StreamStepCtx nTok
streamRunClosure ctx0 =
  let initQueue = ctx0.scWork <>> []
      ctxEmpty = { scWork := [<] } ctx0
  in case whileBinaryPure 26 (initQueue, ctxEmpty) stepOne of
       Left done    => done
       Right (_, c) => c
  where
    stepOne : (List (StreamWork nTok), StreamStepCtx nTok) ->
              Either (StreamStepCtx nTok) (List (StreamWork nTok), StreamStepCtx nTok)
    stepOne ([], ctx) =
      case ctx.scWork <>> [] of
        []   => Left ctx
        more => Right (more, { scWork := [<] } ctx)
    stepOne (w :: ws, ctx) =
      let ctx1 = case w of
                   SWDesc sl lf gid g => streamProcessDesc sl lf gid g ctx
                   SWComplete oR oB lf rt gid g =>
                     let mFam = if ctx.scBuildForest then Just (MkPackedFamily oR oB lf rt) else Nothing
                     in streamCompleteWith gid mFam Nothing g ctx
                   SWLeo tgt innerSt tailN g =>
                     let mLeo = if ctx.scBuildForest then Just (MkLeoFamily innerSt tailN) else Nothing
                     in streamCompleteWith tgt Nothing mLeo g ctx
      in Right (ws, ctx1)

updateStreamEdgeLeo : Int -> SppfNodeId -> Int -> Int -> Int -> List StreamGssEdge -> List StreamGssEdge
updateStreamEdgeLeo _ _ _ _ _ [] = []
updateStreamEdgeLeo ns lf par tgt stepId (e :: rest) =
  if streamEdgeMatches ns lf par e
    then MkStreamGssEdge e.seNextSlot e.seLeftNode e.seParentGss tgt stepId :: rest
    else e :: updateStreamEdgeLeo ns lf par tgt stepId rest

streamFinalizeLeo : List (Int, StreamGssEdge) -> StreamStepCtx nTok -> StreamStepCtx nTok
streamFinalizeLeo [] ctx = ctx
streamFinalizeLeo ((vId, e) :: rest) ctx =
  let slE = slotLookup ctx.scTable e.seNextSlot
  in if not slE.isEnd || e.seParentGss == ctx.scRootGss
       then streamFinalizeLeo rest ctx
       else case imLookup e.seParentGss ctx.scGssMap of
              Nothing => streamFinalizeLeo rest ctx
              Just g =>
                if not (isEmptyGuardCond g.sgEntryGuard)
                  then streamFinalizeLeo rest ctx
                  else case g.sgEdges of
                         [eg] =>
                           let slEg = slotLookup ctx.scTable eg.seNextSlot
                           in if not slEg.isEnd
                                then streamFinalizeLeo rest ctx
                                else if eg.seLeoTarget >= 0
                                  then
                                    let (stepId, ctx1) =
                                          if ctx.scBuildForest
                                            then let sid = ctx.scNextLeo
                                                     st  = MkLeoStep slE.origRule slE.origBranch g.sgStartPos e.seLeftNode eg.seLeoInnerStep
                                                 in (sid, { scNextLeo := sid + 1, scLeoMap := imInsert sid st ctx.scLeoMap } ctx)
                                            else (-1, ctx)
                                        ctx2 = case imLookup vId ctx1.scGssMap of
                                                 Nothing => ctx1
                                                 Just vN =>
                                                   let es' = updateStreamEdgeLeo e.seNextSlot e.seLeftNode e.seParentGss eg.seLeoTarget stepId vN.sgEdges
                                                   in { scGssMap := imInsert vId ({ sgEdges := es' } vN) ctx1.scGssMap } ctx1
                                    in streamFinalizeLeo rest ctx2
                                  else
                                    case imLookup eg.seParentGss ctx.scGssMap of
                                      Nothing => streamFinalizeLeo rest ctx
                                      Just p =>
                                        let (innerId, ctx1) =
                                              if ctx.scBuildForest
                                                then let outerId = ctx.scNextLeo
                                                         outerSt = MkLeoStep slEg.origRule slEg.origBranch p.sgStartPos eg.seLeftNode (-1)
                                                         inId    = outerId + 1
                                                         inSt    = MkLeoStep slE.origRule slE.origBranch g.sgStartPos e.seLeftNode outerId
                                                         lm1     = imInsert outerId outerSt ctx.scLeoMap
                                                         lm2     = imInsert inId inSt lm1
                                                     in (inId, { scNextLeo := inId + 1, scLeoMap := lm2 } ctx)
                                                else (-1, ctx)
                                            ctx2 = case imLookup vId ctx1.scGssMap of
                                                     Nothing => ctx1
                                                     Just vN =>
                                                       let es' = updateStreamEdgeLeo e.seNextSlot e.seLeftNode e.seParentGss p.sgId innerId vN.sgEdges
                                                       in { scGssMap := imInsert vId ({ sgEdges := es' } vN) ctx1.scGssMap } ctx1
                                        in streamFinalizeLeo rest ctx2
                         []           => streamFinalizeLeo rest ctx
                         (_ :: _ :: _) => streamFinalizeLeo rest ctx

streamExpectedFromFrontier : {nTok : Nat} -> IntMap (List StreamFrontierItem) -> List (TokId nTok)
streamExpectedFromFrontier fMap =
  imFoldAsc (\snoc, tokInt, items =>
               case items of
                 [] => snoc
                 (_ :: _) =>
                   case intToTokIdGll tokInt of
                     Just tid => snoc :< tid
                     Nothing  => snoc)
            (the (SnocList (TokId nTok)) [<])
            fMap <>> []

initStreamInternal : {nTok : Nat} -> Bool -> GllTable nTok -> ParseState nTok
initStreamInternal buildForest tbl =
  let ctx0 = MkStreamStepCtx tbl buildForest 0 0 0 0 0 IMEmpty IMEmpty IMEmpty
                             IMEmpty IMEmpty IMEmpty IMEmpty IMEmpty [<] [<] Nothing
      (rootId, _, ctx1) = streamGssFor tbl.entryState emptyGuard ctx0
      ctx2 = { scRootGss := rootId } ctx1
      ctx3 = streamRunClosure ctx2
      ctx4 = streamFinalizeLeo (ctx3.scNewEdges <>> []) ctx3
      isAlive = case (ctx4.scAccept, imFoldAsc (\b, _, xs => b || not (isNil xs)) False ctx4.scFrontier) of
                  (Just _, _)    => True
                  (Nothing, anyF) => anyF
  in MkParseState tbl buildForest 0 isAlive rootId ctx4.scNextGss ctx4.scNextNode ctx4.scNextLeo
                  ctx4.scGssMap ctx4.scSppfMap ctx4.scLeoMap ctx4.scFrontier ctx4.scAccept [<] 0 Nothing

||| Initialize a pure persistent streaming `ParseState` from a prebuilt `GllTable`.
export
initStreamWithTable : {nTok : Nat} -> GllTable nTok -> ParseState nTok
initStreamWithTable = initStreamInternal True

||| Initialize a pure persistent streaming `ParseState` from a `VerifiedGrammar`.
export
initStream : {nTok : Nat} -> VerifiedGrammar nTok -> ParseState nTok
initStream vg = initStreamInternal True (buildGllTable vg)

||| True iff this streaming `ParseState` has not failed (can accept more tokens or finish).
export
streamAlive : ParseState nTok -> Bool
streamAlive st = st.psAlive

||| True iff the prefix fed so far is a complete valid parse of the entry rule.
export
streamCanFinish : ParseState nTok -> Bool
streamCanFinish st = st.psAlive && isJust st.psAccept

||| Number of tokens fed so far.
export
streamPosition : ParseState nTok -> Int
streamPosition st = st.psPos

||| Exact sorted list of next tokens accepted at the current streaming position
||| (for live LLM constrained decoding / IDE completion).
export
streamExpected : {nTok : Nat} -> ParseState nTok -> List (TokId nTok)
streamExpected st =
  if not st.psAlive then [] else streamExpectedFromFrontier st.psFrontier

feedFrontierItems : SppfNodeId -> List StreamFrontierItem -> StreamStepCtx nTok -> StreamStepCtx nTok
feedFrontierItems _ [] ctx = ctx
feedFrontierItems leafId (it :: rest) ctx =
  let ctx1 = streamPushCont (it.sfSlot + 1) it.sfLeftNode it.sfGssId leafId emptyGuard ctx
  in feedFrontierItems leafId rest ctx1

||| Pure persistent step: feed one token `(tok, aux, byteStart, byteEnd)` into
||| `st`, returning a fresh successor `ParseState` without mutating `st`.
export
feedStreamAux : {nTok : Nat} -> ParseState nTok -> TokId nTok -> (aux : Bits32) ->
                (byteStart : Int) -> (byteEnd : Int) -> ParseState nTok
feedStreamAux st tok aux byteStart byteEnd =
  if not st.psAlive
    then { psPos := st.psPos + 1 } st
    else
      let tokInt = intOf tok
          mBucket = imLookup tokInt st.psFrontier
      in case mBucket of
           Nothing =>
             let ex = streamExpectedFromFrontier st.psFrontier
                 err = UnexpectedTok byteStart (Just tok) ex
             in { psAlive := False, psPos := st.psPos + 1, psFailure := Just err } st
           Just [] =>
             let ex = streamExpectedFromFrontier st.psFrontier
                 err = UnexpectedTok byteStart (Just tok) ex
             in { psAlive := False, psPos := st.psPos + 1, psFailure := Just err } st
           Just items =>
             let nextPos = st.psPos + 1
                 (leafId, nextNid, sppf1) =
                   if st.psBuildForest
                     then let lid = st.psNextNode
                              nd = MkSppfNode lid (SppfLeaf tokInt st.psPos byteStart byteEnd) [] []
                          in (lid, lid + 1, imInsert lid nd st.psSppfMap)
                     else (-1, st.psNextNode, st.psSppfMap)
                 ctx0 = MkStreamStepCtx st.psTable st.psBuildForest nextPos st.psRootGss
                                        st.psNextGss nextNid st.psNextLeo
                                        st.psGssMap sppf1 st.psLeoMap
                                        IMEmpty IMEmpty IMEmpty IMEmpty IMEmpty [<] [<] Nothing
                 ctx1 = feedFrontierItems leafId items ctx0
                 ctx2 = streamRunClosure ctx1
                 ctx3 = streamFinalizeLeo (ctx2.scNewEdges <>> []) ctx2
                 newToks = if st.psBuildForest
                             then st.psTokens :< MkStreamTok tokInt aux byteStart byteEnd
                             else st.psTokens
                 maxB = if byteEnd > st.psMaxByteEnd then byteEnd else st.psMaxByteEnd
             in MkParseState st.psTable st.psBuildForest nextPos True st.psRootGss
                             ctx3.scNextGss ctx3.scNextNode ctx3.scNextLeo
                             ctx3.scGssMap ctx3.scSppfMap ctx3.scLeoMap
                             ctx3.scFrontier ctx3.scAccept newToks maxB Nothing

||| Pure persistent step: feed one token `(tok, byteStart, byteEnd)` into `st`.
export
feedStream : {nTok : Nat} -> ParseState nTok -> TokId nTok ->
             (byteStart : Int) -> (byteEnd : Int) -> ParseState nTok
feedStream st tok byteStart byteEnd = feedStreamAux st tok 0 byteStart byteEnd

populateArenaFromIntMap : HasIO io => IntArena a -> IntMap a -> io ()
populateArenaFromIntMap arena mp = do
  let pairs = imFoldAsc (\snoc, k, v => snoc :< (k, v)) [<] mp <>> []
  _ <- whileBinary 26 pairs $ \cur =>
    case cur of
      [] => pure (Left ())
      ((k, v) :: rest) => do
        writeIntArena arena k v
        pure (Right rest)
  pure ()

growArenaToSize : HasIO io => IntArena a -> Int -> a -> io ()
growArenaToSize arena target defVal = do
  _ <- forIntRange 0 target () $ \_, () => do
    _ <- pushIntArena arena defVal
    pure (Right {a = ()} ())
  pure ()

buildTapeFromStreamToks : HasIO io => List StreamTok -> SourceBuf -> io TokenTape
buildTapeFromStreamToks toks src = do
  Just w0 <- newTapeWriter (cast (length toks) + 1)
    | Nothing => emptyTokenTape src
  res <- whileBinary 26 (w0, toks) $ \(w, cur) =>
    case cur of
      [] => pure (Left w)
      (tk :: rest) => do
        let blen = if tk.stByteEnd >= tk.stByteStart then tk.stByteEnd - tk.stByteStart else 0
        w1 <- pushTapeTok w (cast tk.stTokId) tk.stAux tk.stByteStart blen (packLC 1 1) (packLC 1 1)
        pure (Right (w1, rest))
  let wFinal = case res of Left wf => wf; Right (wf, _) => wf
  freezeTapeWriter wFinal src (packLC 1 1)

||| Finish a pure persistent streaming `ParseState` using an explicit `SourceBuf`,
||| materializing a dense `SppfForest` or exact `ParseError`.
export
finishStreamWithSource : {nTok : Nat} -> HasIO io =>
                         ParseState nTok -> SourceBuf ->
                         io (Either (ParseError (TokId nTok)) SppfForest)
finishStreamWithSource st src =
  if not st.psAlive
    then case st.psFailure of
           Just err => pure (Left err)
           Nothing  => pure (Left (UnexpectedEof (sourceLen src) []))
    else case st.psAccept of
           Nothing => do
             let eofOff = max (sourceLen src) st.psMaxByteEnd
             pure (Left (UnexpectedEof eofOff (streamExpectedFromFrontier st.psFrontier)))
           Just rootId => do
             tape <- buildTapeFromStreamToks (st.psTokens <>> []) src
             let nNodes = max 1 st.psNextNode
             let nLeos  = max 1 st.psNextLeo
             nodesArena <- newIntArena nNodes dummySppfNode
             growArenaToSize nodesArena st.psNextNode dummySppfNode
             populateArenaFromIntMap nodesArena st.psSppfMap
             leoArena <- newIntArena nLeos dummyLeoStep
             growArenaToSize leoArena st.psNextLeo dummyLeoStep
             populateArenaFromIntMap leoArena st.psLeoMap
             pure (Right (MkSppfForest nodesArena st.psNextNode leoArena st.psNextLeo rootId tape))

||| Finish a pure persistent streaming `ParseState`, synthesizing a size-matched
||| `SourceBuf` for its token spans so `Sppf.extractEvents`
||| preserve exact byte spans.
export
finishStream : {nTok : Nat} -> HasIO io =>
               ParseState nTok -> io (Either (ParseError (TokId nTok)) SppfForest)
finishStream st = do
  src <- if st.psMaxByteEnd <= 0
           then emptySourceBuf
           else do
             Just b <- newBuffer st.psMaxByteEnd
               | Nothing => emptySourceBuf
             sourceFromBytes b st.psMaxByteEnd
  finishStreamWithSource st src

------------------------------------------------------------------------------
-- Dense-Arena Batch GLL + Leo + 1-Token FIRST Lookahead (`runGllBatch`)
------------------------------------------------------------------------------

-- Generation-stamped flat hash table for `seenDesc : (gssId, slotId, leftNode)`.
record SeenTable where
  constructor MkSeenTable
  stCap  : Int     -- power of 2
  stLoad : Int
  stGen  : Int32
  stGens : Buffer  -- cap * 4 Int32
  stGss  : Buffer  -- cap * 4 Int32
  stSlot : Buffer  -- cap * 4 Int32
  stLeft : Buffer  -- cap * 4 Int32

zeroInt32Buf : HasIO io => Buffer -> Int -> io ()
zeroInt32Buf buf count = do
  _ <- forIntRange 0 count () $ \i, () => do
    setInt32 buf (prim__shl_Int i 2) 0
    pure (Right {a = ()} ())
  pure ()

newSeenTable : HasIO io => Int -> io SeenTable
newSeenTable initCap = do
  let cap = if initCap < 256 then 256 else initCap
  let bytes = prim__shl_Int cap 2
  Just bGen <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkSeenTable 1 0 1 b b b b)
  Just bGss <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkSeenTable 1 0 1 b b b b)
  Just bSl  <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkSeenTable 1 0 1 b b b b)
  Just bLf  <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkSeenTable 1 0 1 b b b b)
  zeroInt32Buf bGen cap
  pure (MkSeenTable cap 0 1 bGen bGss bSl bLf)

hashSeen : Int -> Int -> Int -> Int
hashSeen g s l =
  let h1 = prim__xor_Int (g * 1000003) (s * 9176)
      h2 = prim__xor_Int h1 ((l + 1) * 31337)
  in prim__xor_Int h2 (prim__shr_Int h2 16)

seenProbeInsertRaw : HasIO io =>
                     Buffer -> Buffer -> Buffer -> Buffer ->
                     (cap : Int) -> (gen : Int32) -> (gss, sl, lf : Int) ->
                     io Bool
seenProbeInsertRaw bGen bGss bSl bLf cap gen gss sl lf = do
  let mask = cap - 1
  let start = prim__and_Int (hashSeen gss sl lf) mask
  res <- whileBinary 20 start $ \idx => do
    let off = prim__shl_Int idx 2
    g <- getInt32 bGen off
    if g /= gen
      then do
        setInt32 bGen off gen
        setInt32 bGss off (cast gss)
        setInt32 bSl  off (cast sl)
        setInt32 bLf  off (cast lf)
        pure (Left True)
      else do
        eg <- cast {to = Int} <$> getInt32 bGss off
        es <- cast {to = Int} <$> getInt32 bSl  off
        el <- cast {to = Int} <$> getInt32 bLf  off
        if eg == gss && es == sl && el == lf
          then pure (Left False)
          else pure (Right (prim__and_Int (idx + 1) mask))
  case res of
    Left b  => pure b
    Right _ => pure True

growSeenTable : HasIO io => SeenTable -> io SeenTable
growSeenTable tbl = do
  let newCap = tbl.stCap + tbl.stCap
  let bytes  = prim__shl_Int newCap 2
  Just nGen <- newBuffer bytes | Nothing => pure tbl
  Just nGss <- newBuffer bytes | Nothing => pure tbl
  Just nSl  <- newBuffer bytes | Nothing => pure tbl
  Just nLf  <- newBuffer bytes | Nothing => pure tbl
  zeroInt32Buf nGen newCap
  _ <- forIntRange 0 tbl.stCap () $ \i, () => do
    let off = prim__shl_Int i 2
    g <- getInt32 tbl.stGens off
    when (g == tbl.stGen) $ do
      eg <- cast {to = Int} <$> getInt32 tbl.stGss  off
      es <- cast {to = Int} <$> getInt32 tbl.stSlot off
      el <- cast {to = Int} <$> getInt32 tbl.stLeft off
      _ <- seenProbeInsertRaw nGen nGss nSl nLf newCap tbl.stGen eg es el
      pure ()
    pure (Right {a = ()} ())
  pure (MkSeenTable newCap tbl.stLoad tbl.stGen nGen nGss nSl nLf)

seenAdd : HasIO io => SeenTable -> Int -> Int -> Int -> io (Bool, SeenTable)
seenAdd tbl0 gss sl lf = do
  tbl <- if (tbl0.stLoad + 1) * 2 >= tbl0.stCap then growSeenTable tbl0 else pure tbl0
  added <- seenProbeInsertRaw tbl.stGens tbl.stGss tbl.stSlot tbl.stLeft tbl.stCap tbl.stGen gss sl lf
  if added
    then pure (True, { stLoad := tbl.stLoad + 1 } tbl)
    else pure (False, tbl)

-- Generation-stamped flat hash table for `(keyA, keyB) -> val : Int`
-- (used for `interHere : (parentGss, slotId) -> sppfInterId` and layout-mode `gssHere`).
record PairIntTable where
  constructor MkPairIntTable
  ptCap  : Int
  ptLoad : Int
  ptGen  : Int32
  ptGens : Buffer
  ptKeyA : Buffer
  ptKeyB : Buffer
  ptVal  : Buffer

newPairIntTable : HasIO io => Int -> io PairIntTable
newPairIntTable initCap = do
  let cap = if initCap < 128 then 128 else initCap
  let bytes = prim__shl_Int cap 2
  Just bGen <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkPairIntTable 1 0 1 b b b b)
  Just bA   <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkPairIntTable 1 0 1 b b b b)
  Just bB   <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkPairIntTable 1 0 1 b b b b)
  Just bV   <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkPairIntTable 1 0 1 b b b b)
  zeroInt32Buf bGen cap
  pure (MkPairIntTable cap 0 1 bGen bA bB bV)

hashPair : Int -> Int -> Int
hashPair a b =
  let h = prim__xor_Int (a * 1000003) (b * 31337)
  in prim__xor_Int h (prim__shr_Int h 16)

pairLookup : HasIO io => PairIntTable -> Int -> Int -> io Int
pairLookup tbl ka kb = do
  let mask = tbl.ptCap - 1
  let start = prim__and_Int (hashPair ka kb) mask
  res <- whileBinary 20 start $ \idx => do
    let off = prim__shl_Int idx 2
    g <- getInt32 tbl.ptGens off
    if g /= tbl.ptGen
      then pure (Left (-1))
      else do
        ea <- cast {to = Int} <$> getInt32 tbl.ptKeyA off
        eb <- cast {to = Int} <$> getInt32 tbl.ptKeyB off
        if ea == ka && eb == kb
          then do
            v <- cast {to = Int} <$> getInt32 tbl.ptVal off
            pure (Left v)
          else pure (Right (prim__and_Int (idx + 1) mask))
  case res of
    Left v  => pure v
    Right _ => pure (-1)

pairInsertRaw : HasIO io => Buffer -> Buffer -> Buffer -> Buffer ->
                Int -> Int32 -> Int -> Int -> Int -> io ()
pairInsertRaw bGen bA bB bV cap gen ka kb val = do
  let mask = cap - 1
  let start = prim__and_Int (hashPair ka kb) mask
  _ <- whileBinary 20 start $ \idx => do
    let off = prim__shl_Int idx 2
    g <- getInt32 bGen off
    if g /= gen
      then do
        setInt32 bGen off gen
        setInt32 bA   off (cast ka)
        setInt32 bB   off (cast kb)
        setInt32 bV   off (cast val)
        pure (Left ())
      else do
        ea <- cast {to = Int} <$> getInt32 bA off
        eb <- cast {to = Int} <$> getInt32 bB off
        if ea == ka && eb == kb
          then do
            setInt32 bV off (cast val)
            pure (Left ())
          else pure (Right (prim__and_Int (idx + 1) mask))
  pure ()

growPairIntTable : HasIO io => PairIntTable -> io PairIntTable
growPairIntTable tbl = do
  let newCap = tbl.ptCap + tbl.ptCap
  let bytes  = prim__shl_Int newCap 2
  Just nGen <- newBuffer bytes | Nothing => pure tbl
  Just nA   <- newBuffer bytes | Nothing => pure tbl
  Just nB   <- newBuffer bytes | Nothing => pure tbl
  Just nV   <- newBuffer bytes | Nothing => pure tbl
  zeroInt32Buf nGen newCap
  _ <- forIntRange 0 tbl.ptCap () $ \i, () => do
    let off = prim__shl_Int i 2
    g <- getInt32 tbl.ptGens off
    when (g == tbl.ptGen) $ do
      ea <- cast {to = Int} <$> getInt32 tbl.ptKeyA off
      eb <- cast {to = Int} <$> getInt32 tbl.ptKeyB off
      ev <- cast {to = Int} <$> getInt32 tbl.ptVal  off
      pairInsertRaw nGen nA nB nV newCap tbl.ptGen ea eb ev
    pure (Right {a = ()} ())
  pure (MkPairIntTable newCap tbl.ptLoad tbl.ptGen nGen nA nB nV)

pairInsert : HasIO io => PairIntTable -> Int -> Int -> Int -> io PairIntTable
pairInsert tbl0 ka kb val = do
  tbl <- if (tbl0.ptLoad + 1) * 2 >= tbl0.ptCap then growPairIntTable tbl0 else pure tbl0
  pairInsertRaw tbl.ptGens tbl.ptKeyA tbl.ptKeyB tbl.ptVal tbl.ptCap tbl.ptGen ka kb val
  pure ({ ptLoad := tbl.ptLoad + 1 } tbl)

-- Generation-stamped direct-indexed map `Int -> Int` (for `gssHere` and `poppedHere`).
record DirectGenMap where
  constructor MkDirectGenMap
  dgCap  : Int
  dgGen  : Int32
  dgGens : Buffer
  dgVals : Buffer

newDirectGenMap : HasIO io => Int -> io DirectGenMap
newDirectGenMap initCap = do
  let cap = if initCap < 64 then 64 else initCap
  let bytes = prim__shl_Int cap 2
  Just bG <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkDirectGenMap 1 1 b b)
  Just bV <- newBuffer bytes | Nothing => do b <- emptyBuffer; pure (MkDirectGenMap 1 1 b b)
  zeroInt32Buf bG cap
  pure (MkDirectGenMap cap 1 bG bV)

growDirectGenMap : HasIO io => DirectGenMap -> Int -> io DirectGenMap
growDirectGenMap m minCap = do
  let newCap = max (minCap + 1) (m.dgCap + m.dgCap)
  let bytes  = prim__shl_Int newCap 2
  Just nG <- newBuffer bytes | Nothing => pure m
  Just nV <- newBuffer bytes | Nothing => pure m
  zeroInt32Buf nG newCap
  let oldBytes = prim__shl_Int m.dgCap 2
  when (oldBytes > 0) $ do
    copyBufBytes m.dgGens 0 oldBytes nG 0
    copyBufBytes m.dgVals 0 oldBytes nV 0
  pure (MkDirectGenMap newCap m.dgGen nG nV)

directGet : HasIO io => DirectGenMap -> Int -> io Int
directGet m key =
  if key < 0 || key >= m.dgCap
    then pure (-1)
    else do
      let off = prim__shl_Int key 2
      g <- getInt32 m.dgGens off
      if g == m.dgGen
        then cast {to = Int} <$> getInt32 m.dgVals off
        else pure (-1)

directSet : HasIO io => DirectGenMap -> Int -> Int -> io DirectGenMap
directSet m0 key val = do
  m <- if key >= m0.dgCap then growDirectGenMap m0 key else pure m0
  let off = prim__shl_Int key 2
  setInt32 m.dgGens off m.dgGen
  setInt32 m.dgVals off (cast val)
  pure m

-- Dense Batch GSS / Edge / Work / Frontier records
record BatchGssNode where
  constructor MkBatchGssNode
  bgId        : Int
  bgStateId   : Int
  bgStartPos  : Int
  bgLayoutCol : Int
  bgEdgeHead  : Int
  bgEdgeCount : Int

dummyBatchGssNode : BatchGssNode
dummyBatchGssNode = MkBatchGssNode (-1) 0 0 (-1) (-1) 0

record BatchGssEdge where
  constructor MkBatchGssEdge
  beId           : Int
  beTargetGss    : Int
  beNextSlot     : Int
  beLeftNode     : SppfNodeId
  beParentGss    : Int
  beLayoutCol    : Int
  beLeoTarget    : Int
  beLeoInnerStep : Int
  beNextSibling  : Int

dummyBatchGssEdge : BatchGssEdge
dummyBatchGssEdge = MkBatchGssEdge (-1) (-1) 0 (-1) (-1) (-1) (-1) (-1) (-1)

record BatchFrontierItem where
  constructor MkBatchFrontierItem
  bfSlot      : Int
  bfLeftNode  : SppfNodeId
  bfGssId     : Int
  bfLayoutCol : Int

dummyBatchFrontierItem : BatchFrontierItem
dummyBatchFrontierItem = MkBatchFrontierItem 0 (-1) (-1) (-1)

data BatchWork : Type where
  BWDesc     : (slot : Int) -> (left : SppfNodeId) -> (gssId : Int) -> (layoutCol : Int) -> BatchWork
  BWComplete : (origRule : Int) -> (origBranch : Int) -> (left : SppfNodeId) -> (right : SppfNodeId) -> (gssId : Int) -> BatchWork
  BWLeo      : (targetGss : Int) -> (innerStep : Int) -> (tailNode : SppfNodeId) -> BatchWork

dummyBatchWork : BatchWork
dummyBatchWork = BWDesc 0 (-1) (-1) (-1)

record BatchCtx (nTok : Nat) where
  constructor MkBatchCtx
  bcTable      : GllTable nTok
  bcSlotsArr   : IntArena (GllSlot nTok)
  bcStatesArr  : IntArena (GllStateMeta nTok)
  bcTape       : TokenTape
  bcPos        : Int
  bcCurTok     : Int      -- token tag at bcPos, or -1 at EOF
  bcRootGss    : Int
  bcGssArena   : IntArena BatchGssNode
  bcEdgeArena  : IntArena BatchGssEdge
  bcSppfArena  : IntArena SppfNode
  bcLeoArena   : IntArena LeoStep
  bcWorkArena  : IntArena BatchWork
  bcNewEdges   : IntArena Int
  bcFrontier   : IntArena BatchFrontierItem
  bcGssHere    : DirectGenMap
  bcGssLayout  : PairIntTable
  bcPoppedHere : DirectGenMap
  bcSeen       : SeenTable
  bcInter      : PairIntTable
  bcAccept     : SppfNodeId
  bcLayoutErr  : Maybe (Int, Int, Int) -- (byteOff, expCol, actCol)

batchCheckEdgeDup : HasIO io => IntArena BatchGssEdge -> Int -> Int -> SppfNodeId -> Int -> io Bool
batchCheckEdgeDup edgeArena headEid nextSl left par = do
  res <- whileBinary 20 headEid $ \eid =>
    if eid < 0
      then pure (Left False)
      else do
        e <- readIntArena edgeArena eid
        if e.beNextSlot == nextSl && e.beLeftNode == left && e.beParentGss == par
          then pure (Left True)
          else pure (Right e.beNextSibling)
  case res of
    Left b  => pure b
    Right _ => pure False

batchEnqueueDesc : HasIO io => Int -> SppfNodeId -> Int -> Int -> BatchCtx nTok -> io (BatchCtx nTok)
batchEnqueueDesc slotId left gssId lCol ctx = do
  (added, seen1) <- seenAdd ctx.bcSeen gssId slotId left
  when added $ do
    _ <- pushIntArena ctx.bcWorkArena (BWDesc slotId left gssId lCol)
    pure ()
  pure ({ bcSeen := seen1 } ctx)

batchInternInter : HasIO io =>
                   Int -> Int -> Int -> Int -> SppfNodeId -> SppfNodeId ->
                   BatchCtx nTok -> io (SppfNodeId, BatchCtx nTok)
batchInternInter slotId parentGss origRule origBranch left right ctx = do
  existing <- pairLookup ctx.bcInter parentGss slotId
  let fam = MkPackedFamily origRule origBranch left right
  if existing >= 0
    then do
      nd <- readIntArena ctx.bcSppfArena existing
      writeIntArena ctx.bcSppfArena existing ({ families := addUniqueFamily fam nd.families } nd)
      pure (existing, ctx)
    else do
      sl <- readIntArena ctx.bcSlotsArr slotId
      parNode <- readIntArena ctx.bcGssArena parentGss
      nid <- lenIntArena ctx.bcSppfArena
      let nd = MkSppfNode nid (SppfInter sl.stateId sl.branchIdx sl.dotPos parNode.bgStartPos ctx.bcPos) [fam] []
      _ <- pushIntArena ctx.bcSppfArena nd
      inter1 <- pairInsert ctx.bcInter parentGss slotId nid
      pure (nid, { bcInter := inter1 } ctx)

batchPushCont : HasIO io =>
                Int -> SppfNodeId -> Int -> SppfNodeId -> Int ->
                BatchCtx nTok -> io (BatchCtx nTok)
batchPushCont nextSlot left parentGss child lCol ctx = do
  sl <- readIntArena ctx.bcSlotsArr nextSlot
  if sl.isEnd
    then do
      _ <- pushIntArena ctx.bcWorkArena (BWComplete sl.origRule sl.origBranch left child parentGss)
      pure ctx
    else if sl.synBefore <= 1
      then batchEnqueueDesc nextSlot child parentGss lCol ctx
      else do
        (interId, ctx1) <- batchInternInter nextSlot parentGss sl.origRule sl.origBranch left child ctx
        batchEnqueueDesc nextSlot interId parentGss lCol ctx1

batchSeedBranches : {nTok : Nat} -> HasIO io =>
                    Int -> Int -> List (GllBranchMeta nTok) ->
                    BatchCtx nTok -> io (BatchCtx nTok)
batchSeedBranches gssId lCol brs ctx0 = do
  res <- whileBinary 20 (brs, ctx0) $ \(cur, ctx) =>
    case cur of
      [] => pure (Left ctx)
      (br :: rest) => do
        -- 1-Token FIRST/FOLLOW lookahead guard: prune dead branches before descriptors!
        let admit = if ctx.bcCurTok >= 0
                      then memberIntBitMask ctx.bcCurTok br.predictMask
                      else br.isNullable
        if not admit
          then pure (Right (rest, ctx))
          else do
            sl <- readIntArena ctx.bcSlotsArr br.firstSlot
            case sl.kind of
              SlotTok t => do
                when (ctx.bcCurTok == t) $ do
                  _ <- pushIntArena ctx.bcFrontier (MkBatchFrontierItem br.firstSlot (-1) gssId lCol)
                  pure ()
                pure (Right (rest, ctx))
              SlotEnd => do
                ctx1 <- batchEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                pure (Right (rest, ctx1))
              SlotCall _ => do
                ctx1 <- batchEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                pure (Right (rest, ctx1))
              SlotGuard _ _ => do
                ctx1 <- batchEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                pure (Right (rest, ctx1))
              SlotControl _ => do
                ctx1 <- batchEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                pure (Right (rest, ctx1))
  case res of
    Left c       => pure c
    Right (_, c) => pure c

lookupGssHere : HasIO io => BatchCtx nTok -> Int -> Int -> io Int
lookupGssHere ctx stateId lCol =
  if ctx.bcTable.usesLayout
    then pairLookup ctx.bcGssLayout stateId lCol
    else directGet ctx.bcGssHere stateId

insertGssHere : HasIO io => BatchCtx nTok -> Int -> Int -> Int -> io (BatchCtx nTok)
insertGssHere ctx stateId lCol gid =
  if ctx.bcTable.usesLayout
    then do
      gl1 <- pairInsert ctx.bcGssLayout stateId lCol gid
      pure ({ bcGssLayout := gl1 } ctx)
    else do
      gh1 <- directSet ctx.bcGssHere stateId gid
      pure ({ bcGssHere := gh1 } ctx)

batchGssFor : {nTok : Nat} -> HasIO io =>
              Int -> Int -> BatchCtx nTok -> io (Int, Bool, BatchCtx nTok)
batchGssFor stateId lCol ctx = do
  existing <- lookupGssHere ctx stateId lCol
  if existing >= 0
    then pure (existing, False, ctx)
    else do
      gid <- lenIntArena ctx.bcGssArena
      _ <- pushIntArena ctx.bcGssArena (MkBatchGssNode gid stateId ctx.bcPos lCol (-1) 0)
      ctx1 <- insertGssHere ctx stateId lCol gid
      stMeta <- readIntArena ctx1.bcStatesArr stateId
      ctx2 <- batchSeedBranches gid lCol stMeta.branches ctx1
      pure (gid, True, ctx2)

batchProcessDesc : {nTok : Nat} -> HasIO io =>
                   Int -> SppfNodeId -> Int -> Int -> BatchCtx nTok -> io (BatchCtx nTok)
batchProcessDesc slotId left gssId lCol ctx = do
  sl <- readIntArena ctx.bcSlotsArr slotId
  case sl.kind of
    SlotEnd => do
      _ <- pushIntArena ctx.bcWorkArena (BWComplete sl.origRule sl.origBranch left (-1) gssId)
      pure ctx
    SlotTok t => do
      when (ctx.bcCurTok == t) $ do
        _ <- pushIntArena ctx.bcFrontier (MkBatchFrontierItem slotId left gssId lCol)
        pure ()
      pure ctx
    SlotGuard positive mask => do
      let hit = if ctx.bcCurTok >= 0 then memberIntBitMask ctx.bcCurTok mask else False
      let ok  = if positive then hit else not hit
      if ok
        then batchEnqueueDesc (slotId + 1) left gssId lCol ctx
        else pure ctx
    SlotControl op =>
      case op of
        Layout lop => do
          r <- evalLayoutStep ctx.bcTape ctx.bcPos lCol lop
          case r of
            Right lCol1 => batchEnqueueDesc (slotId + 1) left gssId lCol1 ctx
            Left (expC, actC) => do
              off <- if ctx.bcPos < ctx.bcTape.count
                       then tapeOff ctx.bcTape ctx.bcPos
                       else pure (sourceLen ctx.bcTape.src)
              pure ({ bcLayoutErr := Just (off, expC, actC) } ctx)
        Commit         => batchEnqueueDesc (slotId + 1) left gssId lCol ctx
        WithFlag _ _   => batchEnqueueDesc (slotId + 1) left gssId lCol ctx
        Label _        => batchEnqueueDesc (slotId + 1) left gssId lCol ctx
        Hide           => batchEnqueueDesc (slotId + 1) left gssId lCol ctx
        EmitSide _     => batchEnqueueDesc (slotId + 1) left gssId lCol ctx
    SlotCall targetSt => do
      (vId, created, ctx1) <- batchGssFor targetSt lCol ctx
      let nextSl = slotId + 1
      vNode <- readIntArena ctx1.bcGssArena vId
      isDup <- batchCheckEdgeDup ctx1.bcEdgeArena vNode.bgEdgeHead nextSl left gssId
      if isDup
        then pure ctx1
        else do
          eid <- lenIntArena ctx1.bcEdgeArena
          _ <- pushIntArena ctx1.bcEdgeArena
                 (MkBatchGssEdge eid vId nextSl left gssId lCol (-1) (-1) vNode.bgEdgeHead)
          writeIntArena ctx1.bcGssArena vId
            ({ bgEdgeHead := eid, bgEdgeCount := vNode.bgEdgeCount + 1 } vNode)
          _ <- pushIntArena ctx1.bcNewEdges eid
          if created
            then pure ctx1
            else do
              poppedNid <- directGet ctx1.bcPoppedHere vId
              if poppedNid >= 0
                then batchPushCont nextSl left gssId poppedNid lCol ctx1
                else pure ctx1

batchCompleteWith : HasIO io =>
                    Int -> Maybe PackedFamily -> Maybe LeoFamily ->
                    BatchCtx nTok -> io (BatchCtx nTok)
batchCompleteWith gssId mFam mLeo ctx = do
  existing <- directGet ctx.bcPoppedHere gssId
  if existing >= 0
    then do
      nd <- readIntArena ctx.bcSppfArena existing
      let nd1 = case mFam of
                  Just f  => { families := addUniqueFamily f nd.families } nd
                  Nothing => nd
      let nd2 = case mLeo of
                  Just l  => { leoFamilies := addUniqueLeo l nd1.leoFamilies } nd1
                  Nothing => nd1
      writeIntArena ctx.bcSppfArena existing nd2
      pure ctx
    else do
      g <- readIntArena ctx.bcGssArena gssId
      stMeta <- readIntArena ctx.bcStatesArr g.bgStateId
      nid <- lenIntArena ctx.bcSppfArena
      let fams = case mFam of Just f => [f]; Nothing => []
      let leos = case mLeo of Just l => [l]; Nothing => []
      _ <- pushIntArena ctx.bcSppfArena
             (MkSppfNode nid (SppfNonterm g.bgStateId stMeta.origRule g.bgStartPos ctx.bcPos) fams leos)
      popped1 <- directSet ctx.bcPoppedHere gssId nid
      let acc1 = if gssId == ctx.bcRootGss then nid else ctx.bcAccept
      let ctx1 = { bcPoppedHere := popped1, bcAccept := acc1 } ctx
      -- Pop all outgoing edges of `g`
      res <- whileBinary 22 (g.bgEdgeHead, ctx1) $ \(eid, c) =>
        if eid < 0
          then pure (Left c)
          else do
            e <- readIntArena c.bcEdgeArena eid
            c1 <- if e.beLeoTarget >= 0
                    then do
                      _ <- pushIntArena c.bcWorkArena (BWLeo e.beLeoTarget e.beLeoInnerStep nid)
                      pure c
                    else batchPushCont e.beNextSlot e.beLeftNode e.beParentGss nid e.beLayoutCol c
            pure (Right (e.beNextSibling, c1))
      case res of
        Left cFinal       => pure cFinal
        Right (_, cFinal) => pure cFinal

batchRunClosure : {nTok : Nat} -> HasIO io => BatchCtx nTok -> io (BatchCtx nTok)
batchRunClosure ctx0 = do
  res <- whileBinary 28 (the Int 0, ctx0) $ \(headIdx, ctx) => do
    wLen <- lenIntArena ctx.bcWorkArena
    if headIdx >= wLen
      then pure (Left ctx)
      else do
        w <- readIntArena ctx.bcWorkArena headIdx
        ctx1 <- case w of
                  BWDesc sl lf gid lCol => batchProcessDesc sl lf gid lCol ctx
                  BWComplete oR oB lf rt gid =>
                    batchCompleteWith gid (Just (MkPackedFamily oR oB lf rt)) Nothing ctx
                  BWLeo tgt innerSt tailN =>
                    batchCompleteWith tgt Nothing (Just (MkLeoFamily innerSt tailN)) ctx
        pure (Right (headIdx + 1, ctx1))
  case res of
    Left c       => pure c
    Right (_, c) => pure c

-- Finalize Leo right-recursion shortcuts on all edges created during step `pos`
-- (in topological creation order; never compresses past `root`).
batchFinalizeLeo : HasIO io => BatchCtx nTok -> io ()
batchFinalizeLeo ctx = do
  nNew <- lenIntArena ctx.bcNewEdges
  _ <- forIntRange 0 nNew () $ \i, () => do
    eid <- readIntArena ctx.bcNewEdges i
    e <- readIntArena ctx.bcEdgeArena eid
    slE <- readIntArena ctx.bcSlotsArr e.beNextSlot
    when (slE.isEnd && e.beParentGss /= ctx.bcRootGss) $ do
      g <- readIntArena ctx.bcGssArena e.beParentGss
      when (g.bgEdgeCount == 1 && g.bgEdgeHead >= 0) $ do
        eg <- readIntArena ctx.bcEdgeArena g.bgEdgeHead
        slEg <- readIntArena ctx.bcSlotsArr eg.beNextSlot
        when slEg.isEnd $
          if eg.beLeoTarget >= 0
            then do
              stepId <- pushIntArena ctx.bcLeoArena
                          (MkLeoStep slE.origRule slE.origBranch g.bgStartPos e.beLeftNode eg.beLeoInnerStep)
              writeIntArena ctx.bcEdgeArena eid
                ({ beLeoTarget := eg.beLeoTarget, beLeoInnerStep := stepId } e)
            else do
              p <- readIntArena ctx.bcGssArena eg.beParentGss
              outerId <- pushIntArena ctx.bcLeoArena
                           (MkLeoStep slEg.origRule slEg.origBranch p.bgStartPos eg.beLeftNode (-1))
              innerId <- pushIntArena ctx.bcLeoArena
                           (MkLeoStep slE.origRule slE.origBranch g.bgStartPos e.beLeftNode outerId)
              writeIntArena ctx.bcEdgeArena eid
                ({ beLeoTarget := p.bgId, beLeoInnerStep := innerId } e)
    pure (Right {a = ()} ())
  pure ()

-- Cold-path exact furthest-failure ParseError using the unpruned streaming
-- recognizer (zero SPPF allocation, bit-for-bit parity with streaming GLL!).
buildExactBatchError : {nTok : Nat} -> HasIO io =>
                       GllTable nTok -> TokenTape -> Maybe (Int, Int, Int) ->
                       io (ParseError (TokId nTok))
buildExactBatchError tbl tape mLayoutErr = do
  let st0 = initStreamInternal False tbl
  res <- forIntRange 0 tape.count st0 $ \i, st => do
    if not st.psAlive
      then pure (Left st)
      else do
        tag <- tapeTag tape i
        off <- tapeOff tape i
        endOff <- tapeEndOff tape i
        case intToTokIdGll (cast tag) of
          Nothing => do
            let ex = streamExpectedFromFrontier st.psFrontier
            pure (Left ({ psAlive := False, psFailure := Just (UnexpectedTok off Nothing ex) } st))
          Just tid => do
            let st1 = feedStreamAux st tid 0 off endOff
            if not st1.psAlive
              then pure (Left st1)
              else pure (Right st1)
  let finalSt = case res of Left s => s; Right s => s
  case finalSt.psFailure of
    Just err => pure err
    Nothing =>
      case mLayoutErr of
        Just (off, expC, actC) => pure (InvalidIndent off expC actC)
        Nothing =>
          pure (UnexpectedEof (sourceLen tape.src) (streamExpectedFromFrontier finalSt.psFrontier))

buildBatchArrays : HasIO io => GllTable nTok -> io (IntArena (GllSlot nTok), IntArena (GllStateMeta nTok))
buildBatchArrays tbl = do
  slotsArr <- newIntArena (max 8 tbl.nSlots) dummyGllSlot
  growArenaToSize slotsArr tbl.nSlots dummyGllSlot
  populateArenaFromIntMap slotsArr tbl.slotsMap
  statesArr <- newIntArena (max 8 tbl.nStates) dummyGllStateMeta
  growArenaToSize statesArr tbl.nStates dummyGllStateMeta
  populateArenaFromIntMap statesArr tbl.statesMap
  pure (slotsArr, statesArr)

batchPeekTok : HasIO io => TokenTape -> Int -> Int -> io Int
batchPeekTok tape nTokInt pos =
  if pos < tape.count
    then do
      tag <- tapeTag tape pos
      let t : Int = cast tag
      pure (if t >= 0 && t < nTokInt then t else -1)
    else pure (-1)

||| Run unified dense-arena GLL + Leo + 1-token `FIRST` batch lookahead over
||| `TokenTape` using a prebuilt `GllTable nTok`.
export
runGllBatchWithTable : {nTok : Nat} -> HasIO io =>
                       GllTable nTok -> TokenTape ->
                       io (Either (ParseError (TokId nTok)) SppfForest)
runGllBatchWithTable tbl tape = do
  (slotsArr, statesArr) <- buildBatchArrays tbl
  let estNodes = max 64 (tape.count * 4)
  gssArena    <- newIntArena (max 64 (tape.count * 2)) dummyBatchGssNode
  edgeArena   <- newIntArena (max 64 (tape.count * 2)) dummyBatchGssEdge
  sppfArena   <- newIntArena estNodes dummySppfNode
  leoArena    <- newIntArena 64 dummyLeoStep
  workArena   <- newIntArena 128 dummyBatchWork
  newEdges    <- newIntArena 64 (-1)
  frontierA   <- newIntArena 64 dummyBatchFrontierItem
  frontierB   <- newIntArena 64 dummyBatchFrontierItem
  gssHere     <- newDirectGenMap (max 64 tbl.nStates)
  gssLayout   <- newPairIntTable 128
  poppedHere  <- newDirectGenMap (max 64 (tape.count * 2))
  seenTbl     <- newSeenTable 256
  interTbl    <- newPairIntTable 128
  curTok0     <- batchPeekTok tape tbl.nTokInt 0
  let ctx0 = MkBatchCtx tbl slotsArr statesArr tape 0 curTok0 0
                        gssArena edgeArena sppfArena leoArena
                        workArena newEdges frontierA
                        gssHere gssLayout poppedHere seenTbl interTbl (-1) Nothing
  (rootGss, _, ctx1) <- batchGssFor tbl.entryState (-1) ctx0
  let ctx2 = { bcRootGss := rootGss } ctx1
  ctx3 <- batchRunClosure ctx2
  batchFinalizeLeo ctx3
  -- Lockstep token loop `0 .. tape.count - 1` (ZERO `Nat` cursor arithmetic!)
  loopRes <- forIntRange 0 tape.count (ctx3, frontierB) $ \pos, (ctx, nextFront) => do
    fLen <- lenIntArena ctx.bcFrontier
    if fLen <= 0
      then pure (Left ctx)
      else do
        tag <- tapeTag tape pos
        sOff <- tapeOff tape pos
        eOff <- tapeEndOff tape pos
        leafId <- lenIntArena ctx.bcSppfArena
        _ <- pushIntArena ctx.bcSppfArena
               (MkSppfNode leafId (SppfLeaf (cast tag) pos sOff eOff) [] [])
        -- Reset per-step structures in O(1) via generation bump & arena clear!
        clearIntArena ctx.bcWorkArena
        clearIntArena ctx.bcNewEdges
        clearIntArena nextFront
        let nextPos = pos + 1
        nextTok <- batchPeekTok tape tbl.nTokInt nextPos
        let nextGen : Int32 = cast (nextPos + 1)
        let prevFront = ctx.bcFrontier
        let stepCtx0 = { bcPos        := nextPos
                       , bcCurTok     := nextTok
                       , bcFrontier   := nextFront
                       , bcGssHere    := { dgGen := nextGen } ctx.bcGssHere
                       , bcGssLayout  := { ptGen := nextGen, ptLoad := 0 } ctx.bcGssLayout
                       , bcPoppedHere := { dgGen := nextGen } ctx.bcPoppedHere
                       , bcSeen       := { stGen := nextGen, stLoad := 0 } ctx.bcSeen
                       , bcInter      := { ptGen := nextGen, ptLoad := 0 } ctx.bcInter
                       , bcAccept     := (-1)
                       } ctx
        -- Advance every matched frontier item to `slot + 1`
        advRes <- forIntRange 0 fLen stepCtx0 $ \fi, c => do
          it <- readIntArena prevFront fi
          c1 <- batchPushCont (it.bfSlot + 1) it.bfLeftNode it.bfGssId leafId it.bfLayoutCol c
          pure (Right {a = ()} c1)
        let stepCtx1 = case advRes of Left () => stepCtx0; Right c => c
        stepCtx2 <- batchRunClosure stepCtx1
        batchFinalizeLeo stepCtx2
        pure (Right (stepCtx2, prevFront))
  case loopRes of
    Left deadCtx => do
      err <- buildExactBatchError tbl tape deadCtx.bcLayoutErr
      pure (Left err)
    Right (finalCtx, _) =>
      if finalCtx.bcAccept >= 0
        then do
          nNodes <- lenIntArena finalCtx.bcSppfArena
          nLeos  <- lenIntArena finalCtx.bcLeoArena
          pure (Right (MkSppfForest finalCtx.bcSppfArena nNodes finalCtx.bcLeoArena nLeos finalCtx.bcAccept tape))
        else do
          err <- buildExactBatchError tbl tape finalCtx.bcLayoutErr
          pure (Left err)

||| Run unified dense-arena GLL + Leo + 1-token `FIRST` batch lookahead over
||| `VerifiedGrammar nTok` and `TokenTape`.
export
runGllBatch : {nTok : Nat} -> HasIO io =>
              VerifiedGrammar nTok -> TokenTape ->
              io (Either (ParseError (TokId nTok)) SppfForest)
runGllBatch vg tape = runGllBatchWithTable (buildGllTable vg) tape

------------------------------------------------------------------------------
-- Pure Total Bounded Static Ambiguity Checker (AmbiDexter/SinBAD Style)
-- 100% Pure (ZERO IO/HasIO/Buffer/AllocCaf), %default total, Zero False Positives
------------------------------------------------------------------------------

||| Closed static ambiguity verification report for a `VerifiedGrammar nTok`.
public export
data AmbiguityReport : (nTok : Nat) -> Type where
  AmbiguityProvenDet : AmbiguityReport nTok
  AmbiguityFound     : (witness : List (TokId nTok)) -> (witnessCount : Nat) -> AmbiguityReport nTok
  AmbiguityUnproven  : (maxWitnessLength : Nat) -> (maxSearchSteps : Nat) -> AmbiguityReport nTok

public export
Eq (AmbiguityReport nTok) where
  AmbiguityProvenDet == other = case other of
    AmbiguityProvenDet    => True
    AmbiguityFound _ _    => False
    AmbiguityUnproven _ _ => False
  AmbiguityFound w1 c1 == other = case other of
    AmbiguityFound w2 c2  => w1 == w2 && c1 == c2
    AmbiguityProvenDet    => False
    AmbiguityUnproven _ _ => False
  AmbiguityUnproven l1 s1 == other = case other of
    AmbiguityUnproven l2 s2 => l1 == l2 && s1 == s2
    AmbiguityProvenDet      => False
    AmbiguityFound _ _      => False

public export
Show (AmbiguityReport nTok) where
  show AmbiguityProvenDet = "AmbiguityProvenDet"
  show (AmbiguityFound w c) =
    "AmbiguityFound(len=" ++ show (length w) ++ ", count=" ++ show c ++ ")"
  show (AmbiguityUnproven maxLen maxSteps) =
    "AmbiguityUnproven(maxWitnessLength=" ++ show maxLen ++ ", maxSearchSteps=" ++ show maxSteps ++ ")"

satAddSppf : Nat -> Nat -> Nat
satAddSppf a b =
  let s = a + b
  in if s > 1000000 then 1000000 else s

satMulSppf : Nat -> Nat -> Nat
satMulSppf a b =
  if a == 0 || b == 0 then 0
  else if a >= 1000000 || b >= 1000000 then 1000000
  else
    let p = a * b
    in if p > 1000000 then 1000000 else p

unwindLeoMapPure : IntMap LeoStep -> Int -> List LeoStep
unwindLeoMapPure leoMap startId =
  case whileBinaryPure 20 (startId, the (List LeoStep) []) step of
    Left out     => out
    Right (_, a) => a
  where
    step : (Int, List LeoStep) -> Either (List LeoStep) (Int, List LeoStep)
    step (curId, acc) =
      if curId < 0 then Left acc
      else case imLookup curId leoMap of
             Nothing => Left acc
             Just st => Right (st.parentStep, st :: acc)

data SppfCountTask : Type where
  CTVisit   : Int -> SppfCountTask
  CTCompute : Int -> SppfCountTask

pushFamChildren : List PackedFamily -> List SppfCountTask -> List SppfCountTask
pushFamChildren [] stk = stk
pushFamChildren (f :: fs) stk =
  let s1 = if f.rightChild >= 0 then CTVisit f.rightChild :: stk else stk
      s2 = if f.leftChild  >= 0 then CTVisit f.leftChild  :: s1  else s1
  in pushFamChildren fs s2

pushLeoStepChildren : List LeoStep -> List SppfCountTask -> List SppfCountTask
pushLeoStepChildren [] stk = stk
pushLeoStepChildren (st :: rest) stk =
  let s1 = if st.leftChild >= 0 then CTVisit st.leftChild :: stk else stk
  in pushLeoStepChildren rest s1

pushLeoFamChildren : IntMap LeoStep -> List LeoFamily -> List SppfCountTask -> List SppfCountTask
pushLeoFamChildren _ [] stk = stk
pushLeoFamChildren leoMap (lf :: lfs) stk =
  let s1 = if lf.tailNodeId >= 0 then CTVisit lf.tailNodeId :: stk else stk
      s2 = pushLeoStepChildren (unwindLeoMapPure leoMap lf.innerStepId) s1
  in pushLeoFamChildren leoMap lfs s2

countPureSppf : IntMap SppfNode -> IntMap LeoStep -> SppfNodeId -> Nat
countPureSppf sppfMap leoMap rootId =
  if rootId < 0 then 0
  else
    let finalMemo =
          case whileBinaryPure 24 ([CTVisit rootId], the (IntMap Bool) IMEmpty, the (IntMap Nat) IMEmpty) step of
            Left m         => m
            Right (_, _, m) => m
    in fromMaybe 0 (imLookup rootId finalMemo)
  where
    childCnt : IntMap Bool -> IntMap Nat -> SppfNodeId -> Nat
    childCnt vis memo cid =
      if cid < 0 then 1
      else case imLookup cid memo of
             Just n  => n
             Nothing => if isJust (imLookup cid vis) then 2 else 1

    step : (List SppfCountTask, IntMap Bool, IntMap Nat) ->
           Either (IntMap Nat) (List SppfCountTask, IntMap Bool, IntMap Nat)
    step ([], _, memo) = Left memo
    step (CTVisit nid :: stk, vis, memo) =
      if nid < 0 || isJust (imLookup nid memo) || isJust (imLookup nid vis)
        then Right (stk, vis, memo)
        else case imLookup nid sppfMap of
               Nothing => Right (stk, vis, imInsert nid 1 memo)
               Just nd =>
                 let vis1 = imInsert nid True vis
                 in case nd.kind of
                      SppfLeaf _ _ _ _ => Right (stk, vis1, imInsert nid 1 memo)
                      SppfEps _ _      => Right (stk, vis1, imInsert nid 1 memo)
                      SppfInter _ _ _ _ _ =>
                        let stk1 = pushFamChildren nd.families (CTCompute nid :: stk)
                        in Right (stk1, vis1, memo)
                      SppfNonterm _ _ _ _ =>
                        let stk0 = CTCompute nid :: stk
                            stk1 = pushLeoFamChildren leoMap nd.leoFamilies stk0
                            stk2 = pushFamChildren nd.families stk1
                        in Right (stk2, vis1, memo)
    step (CTCompute nid :: stk, vis, memo) =
      if isJust (imLookup nid memo)
        then Right (stk, vis, memo)
        else case imLookup nid sppfMap of
               Nothing => Right (stk, vis, imInsert nid 1 memo)
               Just nd =>
                 let famSum =
                       foldl (\acc, f =>
                                satAddSppf acc (satMulSppf (childCnt vis memo f.leftChild)
                                                           (childCnt vis memo f.rightChild)))
                             0 nd.families
                     leoSum =
                       foldl (\acc, lf =>
                                let steps = unwindLeoMapPure leoMap lf.innerStepId
                                    chainP = foldl (\p, st => satMulSppf p (childCnt vis memo st.leftChild)) 1 steps
                                in satAddSppf acc (satMulSppf chainP (childCnt vis memo lf.tailNodeId)))
                             0 nd.leoFamilies
                     tot = satAddSppf famSum leoSum
                 in Right (stk, vis, imInsert nid tot memo)

feedTokensPure : {nTok : Nat} -> ParseState nTok -> Int -> List (TokId nTok) -> ParseState nTok
feedTokensPure st _ [] = st
feedTokensPure st pos (tk :: rest) =
  if not st.psAlive
    then st
    else feedTokensPure (feedStreamAux st tk 0 pos (pos + 1)) (pos + 1) rest

||| 100% pure ambiguity oracle: parses `toks` through the pure streaming GLL
||| engine and returns `Just count` (where `count > 1`) iff `toks` admits more
||| than one distinct parse tree in `tbl`, or `Nothing` if rejected or unique.
export
checkTokensAmbiguous : {nTok : Nat} -> GllTable nTok -> List (TokId nTok) -> Maybe Nat
checkTokensAmbiguous tbl toks =
  let stFinal = feedTokensPure (initStreamWithTable tbl) 0 toks
  in if not stFinal.psAlive
       then Nothing
       else case stFinal.psAccept of
              Nothing     => Nothing
              Just rootId =>
                let cnt = countPureSppf stFinal.psSppfMap stFinal.psLeoMap rootId
                in if cnt > 1 then Just cnt else Nothing

-- Sentential-form symbols & pure hash helpers for ambiguity witness search

data SentSym : (nTok : Nat) -> Type where
  SSymTok : TokId nTok -> SentSym nTok
  SSymRef : Int -> SentSym nTok

Eq (SentSym nTok) where
  SSymTok a == other = case other of
    SSymTok b => a == b
    SSymRef _ => False
  SSymRef a == other = case other of
    SSymRef b => a == b
    SSymTok _ => False

ambHashStep : Int -> Int -> Int
ambHashStep h x = prim__and_Int (prim__xor_Int (h * 16777619) x) 0x7fffffff

hashSentForm : List (SentSym nTok) -> Int
hashSentForm xs = go 216613626 xs
  where
    go : Int -> List (SentSym nTok) -> Int
    go h [] = h
    go h (SSymTok t :: rs) = go (ambHashStep (ambHashStep h 1) (intOf t)) rs
    go h (SSymRef s :: rs) = go (ambHashStep (ambHashStep h 2) s) rs

hashTokWord : List (TokId nTok) -> Int
hashTokWord xs = go 5381 xs
  where
    go : Int -> List (TokId nTok) -> Int
    go h [] = h
    go h (t :: rs) = go (ambHashStep h (intOf t)) rs

listElemEq : Eq a => a -> List a -> Bool
listElemEq _ [] = False
listElemEq x (y :: ys) = if x == y then True else listElemEq x ys

xorshift32Step : Bits32 -> Bits32
xorshift32Step s0 =
  let s  = if s0 == 0 then 0x517cc1b7 else s0
      x1 = prim__xor_Bits32 s  (prim__shl_Bits32 s 13)
      x2 = prim__xor_Bits32 x1 (prim__shr_Bits32 x1 17)
  in prim__xor_Bits32 x2 (prim__shl_Bits32 x2 5)

rngBound : Bits32 -> Nat -> (Nat, Bits32)
rngBound rng Z = (0, rng)
rngBound rng (S Z) = (0, rng)
rngBound rng bound@(S _) =
  let rng1 = xorshift32Step rng
      -- Nat remainder uses repeated subtraction on Chez. A 32-bit draw can
      -- take billions of steps even for a grammar with just two choices.
      idx  = cast (the Integer (cast rng1) `mod` cast bound)
  in (idx, rng1)

listNth : Nat -> List a -> Maybe a
listNth _ [] = Nothing
listNth Z (x :: _) = Just x
listNth (S k) (_ :: xs) = listNth k xs

imFindMinPred : (a -> Bool) -> IntMap a -> Maybe (Int, a)
imFindMinPred _ IMEmpty = Nothing
imFindMinPred p (IMNode _ k v l r) =
  case imFindMinPred p l of
    Just hit => Just hit
    Nothing  => if p v then Just (k, v) else imFindMinPred p r

-- FIFO bucket operations maintaining invariant: `isNil front` iff bucket empty.
bucketPush : a -> (List a, SnocList a) -> (List a, SnocList a)
bucketPush x ([], back) = ([x], back)
bucketPush x (front@(_ :: _), back) = (front, back :< x)

bucketPop : (List a, SnocList a) -> Maybe (a, (List a, SnocList a))
bucketPop ([], _) = Nothing
bucketPop ([x], back) = Just (x, (back <>> [], [<]))
bucketPop (x :: xs@(_ :: _), back) = Just (x, (xs, back))

flatRhsToSent : List (FlatSym nTok nSt) -> SnocList (SentSym nTok) -> List (SentSym nTok)
flatRhsToSent [] acc = acc <>> []
flatRhsToSent (SymTok t :: rs) acc     = flatRhsToSent rs (acc :< SSymTok t)
flatRhsToSent (SymCall s :: rs) acc    = flatRhsToSent rs (acc :< SSymRef (intOf s))
flatRhsToSent (SymGuard _ _ :: rs) acc = flatRhsToSent rs acc
flatRhsToSent (SymControl _ :: rs) acc = flatRhsToSent rs acc

record ShortestEntry (nTok : Nat) where
  constructor MkShortestEntry
  seLen       : Nat
  seBranchIdx : Nat
  seRhs       : List (SentSym nTok)
  seWord      : List (TokId nTok)

evalBranchShortest : {nTok, nSt : Nat} ->
                     Nat ->
                     Vect nSt (Maybe (ShortestEntry nTok)) ->
                     List (FlatSym nTok nSt) ->
                     Nat ->
                     SnocList (TokId nTok) ->
                     Maybe (Nat, List (TokId nTok))
evalBranchShortest _ _ [] len acc = Just (len, acc <>> [])
evalBranchShortest maxLen cur (sym :: rest) len acc =
  case sym of
    SymGuard _ _ => evalBranchShortest maxLen cur rest len acc
    SymControl _ => evalBranchShortest maxLen cur rest len acc
    SymTok t =>
      let len1 = S len
      in if len1 > maxLen then Nothing
         else evalBranchShortest maxLen cur rest len1 (acc :< t)
    SymCall s =>
      case index (finOf s) cur of
        Nothing => Nothing
        Just se =>
          let len1 = len + se.seLen
          in if len1 > maxLen then Nothing
             else evalBranchShortest maxLen cur rest len1 (foldl (:<) acc se.seWord)

computeShortestVect : {nTok : Nat} -> (g : FlatGrammar nTok) -> (maxLen : Nat) ->
                      Vect g.nStates (Maybe (ShortestEntry nTok))
computeShortestVect g maxLen =
  loop (S g.nStates) (replicate g.nStates Nothing)
  where
    relaxBranches : Vect g.nStates (Maybe (ShortestEntry nTok)) ->
                    List (FlatBranch nTok g.nStates) ->
                    Maybe (ShortestEntry nTok) ->
                    (Bool, Maybe (ShortestEntry nTok))
    relaxBranches _ [] best = (False, best)
    relaxBranches cur (br :: brs) best =
      let (changed1, best1) =
            case evalBranchShortest maxLen cur br.rhs 0 [<] of
              Nothing => (False, best)
              Just (wLen, word) =>
                let better = case best of
                               Nothing  => True
                               Just old => wLen < old.seLen
                in if better
                     then (True, Just (MkShortestEntry wLen br.branchIdx (flatRhsToSent br.rhs [<]) word))
                     else (False, best)
          (changed2, best2) = relaxBranches cur brs best1
      in (changed1 || changed2, best2)

    relaxAll : Vect g.nStates (Maybe (ShortestEntry nTok)) ->
               List (Fin g.nStates) ->
               Vect g.nStates (Maybe (ShortestEntry nTok)) ->
               Bool ->
               (Bool, Vect g.nStates (Maybe (ShortestEntry nTok)))
    relaxAll _ [] nextV ch = (ch, nextV)
    relaxAll cur (s :: ss) nextV ch =
      let st = index s g.states
          (c1, b1) = relaxBranches cur st.branches (index s nextV)
      in relaxAll cur ss (if c1 then replaceAt s b1 nextV else nextV) (ch || c1)

    loop : Nat -> Vect g.nStates (Maybe (ShortestEntry nTok)) ->
           Vect g.nStates (Maybe (ShortestEntry nTok))
    loop Z cur = cur
    loop (S fuel) cur =
      let (changed, nextV) = relaxAll cur (allFinsList g.nStates) cur False
      in if changed then loop fuel nextV else cur

minLenSent : IntMap (Nat, List (TokId nTok)) -> List (SentSym nTok) -> Nat -> Nat -> Maybe Nat
minLenSent _ [] _ acc = Just acc
minLenSent minMap (SSymTok _ :: rs) maxLen acc =
  let acc1 = S acc
  in if acc1 > maxLen then Nothing else minLenSent minMap rs maxLen acc1
minLenSent minMap (SSymRef stId :: rs) maxLen acc =
  case imLookup stId minMap of
    Nothing => Nothing
    Just (dLen, _) =>
      let acc1 = acc + dLen
      in if acc1 > maxLen then Nothing else minLenSent minMap rs maxLen acc1

materializeSent : IntMap (Nat, List (TokId nTok)) -> Nat -> List (SentSym nTok) ->
                  Nat -> SnocList (TokId nTok) -> Maybe (List (TokId nTok))
materializeSent _ _ [] _ acc = Just (acc <>> [])
materializeSent minMap maxLen (SSymTok t :: rs) len acc =
  let len1 = S len
  in if len1 > maxLen then Nothing
     else materializeSent minMap maxLen rs len1 (acc :< t)
materializeSent minMap maxLen (SSymRef stId :: rs) len acc =
  case imLookup stId minMap of
    Nothing => Nothing
    Just (dLen, word) =>
      let len1 = len + dLen
      in if len1 > maxLen then Nothing
         else materializeSent minMap maxLen rs len1 (foldl (:<) acc word)

splitFirstRef : List (SentSym nTok) -> SnocList (SentSym nTok) ->
                Maybe (List (SentSym nTok), Int, List (SentSym nTok))
splitFirstRef [] _ = Nothing
splitFirstRef (SSymTok t :: rs) pref = splitFirstRef rs (pref :< SSymTok t)
splitFirstRef (SSymRef stId :: rs) pref = Just (pref <>> [], stId, rs)

collectRefIndices : Nat -> List (SentSym nTok) -> SnocList Nat -> List Nat
collectRefIndices _ [] acc = acc <>> []
collectRefIndices idx (SSymTok _ :: rs) acc = collectRefIndices (S idx) rs acc
collectRefIndices idx (SSymRef _ :: rs) acc = collectRefIndices (S idx) rs (acc :< idx)

spliceAt : Nat -> List (SentSym nTok) -> List (SentSym nTok) -> List (SentSym nTok)
spliceAt _ _ [] = []
spliceAt Z repl (_ :: xs) = repl ++ xs
spliceAt (S k) repl (x :: xs) = x :: spliceAt k repl xs

insertSortedByLen : (Nat, List (SentSym nTok)) -> List (Nat, List (SentSym nTok)) -> List (Nat, List (SentSym nTok))
insertSortedByLen x [] = [x]
insertSortedByLen x@(lx, _) (y@(ly, _) :: ys) =
  if lx <= ly then x :: y :: ys else y :: insertSortedByLen x ys

record AmbSearchEnv (nTok : Nat) where
  constructor MkAmbSearchEnv
  aeTable          : GllTable nTok
  aeEntryState     : Int
  aeMaxLen         : Nat
  aeMaxFormLen     : Nat
  aeMinMap         : IntMap (Nat, List (TokId nTok))
  aeMinBranchMap   : IntMap (List (SentSym nTok))
  aeAllBranchesMap : IntMap (List (List (SentSym nTok)))
  aeConfBranchMap  : IntMap (List (List (SentSym nTok)))

record AmbBfsState (nTok : Nat) where
  constructor MkAmbBfsState
  abBuckets    : IntMap (List (List (SentSym nTok)), SnocList (List (SentSym nTok)))
  abSeenForms  : IntMap (List (List (SentSym nTok)))
  abTested     : IntMap (List (List (TokId nTok)))
  abStepsUsed  : Nat
  abExpansions : Nat

record AmbSampleState (nTok : Nat) where
  constructor MkAmbSampleState
  asRng       : Bits32
  asTested    : IntMap (List (List (TokId nTok)))
  asStepsUsed : Nat
  asAttempts  : Nat

||| 100% pure, `%default total` bounded static ambiguity checker (AmbiDexter/SinBAD
||| style).
|||
||| - If `verifiedIsDet vg` is `True`, returns `AmbiguityProvenDet` in O(1).
||| - Otherwise computes shortest productive derivations per state, runs
|||   conflict-prioritized shortest-first BFS followed by deterministic
|||   xorshift32 derivation sampling up to `(maxWitnessLength, maxSearchSteps)`,
|||   and verifies every candidate through the pure streaming GLL SPPF oracle
|||   (zero false positives).
||| - Returns `AmbiguityFound witness count` as soon as a genuine ambiguous
|||   witness (`count > 1`) is verified, or `AmbiguityUnproven maxWitnessLength
|||   maxSearchSteps` if the search budget is exhausted without finding one.
export
checkAmbiguity : {nTok : Nat} -> VerifiedGrammar nTok ->
                 (maxWitnessLength : Nat) -> (maxSearchSteps : Nat) ->
                 AmbiguityReport nTok
checkAmbiguity vg maxWitnessLength maxSearchSteps =
  if verifiedIsDet vg then AmbiguityProvenDet
  else if maxSearchSteps == 0 then AmbiguityUnproven maxWitnessLength 0
  else
    withVerifiedGrammar vg $ \g, _, an, _ =>
      let shortestV = computeShortestVect g maxWitnessLength
          entryFin  = finOf g.entryState
      in case index entryFin shortestV of
           Nothing => AmbiguityUnproven maxWitnessLength maxSearchSteps
           Just entrySe =>
             let tbl = buildGllTable vg
                 confBranchPairs : List (Int, Nat) =
                   concatMap (\c => [(intOf c.stateId, c.branchA), (intOf c.stateId, c.branchB)]) an.conflicts
                 isConfBr : Int -> Nat -> Bool =
                   \stId, bIdx => any (\(s, b) => s == stId && b == bIdx) confBranchPairs
                 minMap = buildMinMap g shortestV (allFinsList g.nStates) IMEmpty
                 minBrMap = buildMinBranchMap g shortestV (allFinsList g.nStates) IMEmpty
                 (allBrMap, confBrMap) = buildBranchMaps g minMap isConfBr (allFinsList g.nStates) IMEmpty IMEmpty
                 maxFormLen = maxWitnessLength + maxWitnessLength + 8
                 env = MkAmbSearchEnv tbl (intOf g.entryState) maxWitnessLength maxFormLen
                                      minMap minBrMap allBrMap confBrMap
                 bfsBudget = if maxSearchSteps <= 4 then maxSearchSteps
                             else max 1 (divNatNZ (maxSearchSteps * 3) 4 ItIsSucc)
                 maxExp = maxSearchSteps * 4 + 64
                 initForm : List (SentSym nTok) = [SSymRef env.aeEntryState]
                 initH = hashSentForm initForm
                 initBuckets : IntMap (List (List (SentSym nTok)), SnocList (List (SentSym nTok))) =
                   imInsert (cast entrySe.seLen) ([initForm], [<]) IMEmpty
                 initSeen : IntMap (List (List (SentSym nTok))) =
                   imInsert initH [initForm] IMEmpty
                 bfs0 = MkAmbBfsState initBuckets initSeen IMEmpty 0 0
             in case whileBinaryPure 18 bfs0 (bfsStep env bfsBudget maxExp) of
                  Left (Left found) => found
                  Left (Right bfsDone) => runSampling env bfsDone.abTested bfsDone.abStepsUsed
                  Right bfsDone => runSampling env bfsDone.abTested bfsDone.abStepsUsed
  where
    buildMinMap : (g : FlatGrammar nTok) ->
                  Vect g.nStates (Maybe (ShortestEntry nTok)) ->
                  List (Fin g.nStates) ->
                  IntMap (Nat, List (TokId nTok)) ->
                  IntMap (Nat, List (TokId nTok))
    buildMinMap _ _ [] acc = acc
    buildMinMap g sv (s :: ss) acc =
      case index s sv of
        Nothing => buildMinMap g sv ss acc
        Just se => buildMinMap g sv ss (imInsert (finToInt s) (se.seLen, se.seWord) acc)

    buildMinBranchMap : (g : FlatGrammar nTok) ->
                        Vect g.nStates (Maybe (ShortestEntry nTok)) ->
                        List (Fin g.nStates) ->
                        IntMap (List (SentSym nTok)) ->
                        IntMap (List (SentSym nTok))
    buildMinBranchMap _ _ [] acc = acc
    buildMinBranchMap g sv (s :: ss) acc =
      case index s sv of
        Nothing => buildMinBranchMap g sv ss acc
        Just se => buildMinBranchMap g sv ss (imInsert (finToInt s) se.seRhs acc)

    buildBranchMaps : (g : FlatGrammar nTok) ->
                      IntMap (Nat, List (TokId nTok)) ->
                      (Int -> Nat -> Bool) ->
                      List (Fin g.nStates) ->
                      IntMap (List (List (SentSym nTok))) ->
                      IntMap (List (List (SentSym nTok))) ->
                      (IntMap (List (List (SentSym nTok))), IntMap (List (List (SentSym nTok))))
    buildBranchMaps _ _ _ [] allM confM = (allM, confM)
    buildBranchMaps g minMap isConfBr (s :: ss) allM confM =
      let stId = finToInt s
          st = index s g.states
          (confPairs, normPairs) = partitionBrs stId st.branches [] []
          confList = map snd confPairs
          allList  = confList ++ map snd normPairs
      in buildBranchMaps g minMap isConfBr ss
                         (imInsert stId allList allM)
                         (if isNil confList then confM else imInsert stId confList confM)
      where
        partitionBrs : Int -> List (FlatBranch nTok g.nStates) ->
                       List (Nat, List (SentSym nTok)) -> List (Nat, List (SentSym nTok)) ->
                       (List (Nat, List (SentSym nTok)), List (Nat, List (SentSym nTok)))
        partitionBrs _ [] cs ns = (cs, ns)
        partitionBrs stId (br :: brs) cs ns =
          let rhs = flatRhsToSent br.rhs [<]
          in case minLenSent minMap rhs maxWitnessLength 0 of
               Nothing => partitionBrs stId brs cs ns
               Just ml =>
                 if isConfBr stId br.branchIdx
                   then partitionBrs stId brs (insertSortedByLen (ml, rhs) cs) ns
                   else partitionBrs stId brs cs (insertSortedByLen (ml, rhs) ns)

    testCandidate : AmbSearchEnv nTok ->
                    List (TokId nTok) ->
                    IntMap (List (List (TokId nTok))) ->
                    (Maybe Nat, Bool, IntMap (List (List (TokId nTok))))
    testCandidate env word tested =
      let h = hashTokWord word
          b = fromMaybe [] (imLookup h tested)
      in if listElemEq word b
           then (Nothing, False, tested)
           else
             let tested1 = imInsert h (word :: b) tested
             in (checkTokensAmbiguous env.aeTable word, True, tested1)

    enqueueExpansions : AmbSearchEnv nTok ->
                        List (SentSym nTok) ->
                        List (SentSym nTok) ->
                        List (List (SentSym nTok)) ->
                        IntMap (List (List (SentSym nTok)), SnocList (List (SentSym nTok))) ->
                        IntMap (List (List (SentSym nTok))) ->
                        (IntMap (List (List (SentSym nTok)), SnocList (List (SentSym nTok))),
                         IntMap (List (List (SentSym nTok))))
    enqueueExpansions _ _ _ [] buckets seen = (buckets, seen)
    enqueueExpansions env pref suf (rhs :: rest) buckets seen =
      let expanded = pref ++ rhs ++ suf
      in if length expanded > env.aeMaxFormLen
           then enqueueExpansions env pref suf rest buckets seen
           else case minLenSent env.aeMinMap expanded env.aeMaxLen 0 of
                  Nothing => enqueueExpansions env pref suf rest buckets seen
                  Just ml =>
                    let h = hashSentForm expanded
                        sb = fromMaybe [] (imLookup h seen)
                    in if listElemEq expanded sb
                         then enqueueExpansions env pref suf rest buckets seen
                         else
                           let seen1 = imInsert h (expanded :: sb) seen
                               bKey : Int = cast ml
                               oldB = fromMaybe ([], [<]) (imLookup bKey buckets)
                               buckets1 = imInsert bKey (bucketPush expanded oldB) buckets
                           in enqueueExpansions env pref suf rest buckets1 seen1

    bfsStep : AmbSearchEnv nTok -> Nat -> Nat -> AmbBfsState nTok ->
              Either (Either (AmbiguityReport nTok) (AmbBfsState nTok)) (AmbBfsState nTok)
    bfsStep env bfsBudget maxExp st =
      if st.abStepsUsed >= bfsBudget || st.abExpansions >= maxExp
        then Left (Right st)
        else case imFindMinPred (\(f, _) => not (isNil f)) st.abBuckets of
               Nothing => Left (Right st)
               Just (bKey, bPair) =>
                 case bucketPop bPair of
                   Nothing => Left (Right st)
                   Just (form, bPair1) =>
                     let buckets1 = imInsert bKey bPair1 st.abBuckets
                         (mHit, steps1, tested1) =
                           case materializeSent env.aeMinMap env.aeMaxLen form 0 [<] of
                             Nothing => (Nothing, st.abStepsUsed, st.abTested)
                             Just word =>
                               let (res, wasNew, t1) = testCandidate env word st.abTested
                                   s1 = if wasNew then S st.abStepsUsed else st.abStepsUsed
                               in (map (\cnt => AmbiguityFound word cnt) res, s1, t1)
                     in case mHit of
                          Just found => Left (Left found)
                          Nothing =>
                            let (buckets2, seen2) =
                                  case splitFirstRef form [<] of
                                    Nothing => (buckets1, st.abSeenForms)
                                    Just (pref, targetSt, suf) =>
                                      let brs = fromMaybe [] (imLookup targetSt env.aeAllBranchesMap)
                                      in enqueueExpansions env pref suf brs buckets1 st.abSeenForms
                            in Right (MkAmbBfsState buckets2 seen2 tested1 steps1 (S st.abExpansions))

    sampleOneCandidate : AmbSearchEnv nTok -> Bits32 -> (Maybe (List (TokId nTok)), Bits32)
    sampleOneCandidate env rng0 =
      let (targetLen, rng1) : (Nat, Bits32) =
            if env.aeMaxLen == 0 then (Z, rng0)
            else let (rOff, r1) = rngBound rng0 env.aeMaxLen in (S rOff, r1)
          maxExpSteps = env.aeMaxLen * 4 + 8
          initSyms : List (SentSym nTok) = [SSymRef env.aeEntryState]
          (finalSyms, rngFinal) =
            case whileBinaryPure 10 (the Nat 0, initSyms, rng1) (expandOne targetLen maxExpSteps) of
              Left done       => done
              Right (_, s, r) => (s, r)
      in (materializeSent env.aeMinMap env.aeMaxLen finalSyms 0 [<], rngFinal)
      where
        expandOne : Nat -> Nat -> (Nat, List (SentSym nTok), Bits32) ->
                    Either (List (SentSym nTok), Bits32) (Nat, List (SentSym nTok), Bits32)
        expandOne targetLen maxExpSteps (eStep, syms, rng) =
          if eStep >= maxExpSteps then Left (syms, rng)
          else
            let refIdxs = collectRefIndices 0 syms [<]
            in case refIdxs of
                 [] => Left (syms, rng)
                 (_ :: _) =>
                   case minLenSent env.aeMinMap syms env.aeMaxLen 0 of
                     Nothing => Left (syms, rng)
                     Just curMin =>
                       let (slotPos, rng1) = rngBound rng (length refIdxs)
                       in case listNth slotPos refIdxs of
                            Nothing => Left (syms, rng1)
                            Just symIdx =>
                              case listNth symIdx syms of
                                Just (SSymRef stId) =>
                                  let minRhs = fromMaybe [] (imLookup stId env.aeMinBranchMap)
                                      (chosenRhs, rng2) =
                                        if curMin >= targetLen || eStep >= env.aeMaxLen * 2 + 4
                                          then (minRhs, rng1)
                                          else
                                            let confBrs = fromMaybe [] (imLookup stId env.aeConfBranchMap)
                                                allBrs  = fromMaybe [] (imLookup stId env.aeAllBranchesMap)
                                                (bias, rng1a) = rngBound rng1 4
                                                pool = if not (isNil confBrs) && bias /= 0 then confBrs else allBrs
                                            in case pool of
                                                 [] => (minRhs, rng1a)
                                                 (_ :: _) =>
                                                   let (bIdx, rng1b) = rngBound rng1a (length pool)
                                                   in (fromMaybe minRhs (listNth bIdx pool), rng1b)
                                      candSyms = spliceAt symIdx chosenRhs syms
                                      nextSyms =
                                        if length candSyms <= env.aeMaxFormLen &&
                                           isJust (minLenSent env.aeMinMap candSyms env.aeMaxLen 0)
                                          then candSyms
                                          else spliceAt symIdx minRhs syms
                                  in Right (S eStep, nextSyms, rng2)
                                Just (SSymTok _) => Left (syms, rng1)
                                Nothing          => Left (syms, rng1)

    runSampling : AmbSearchEnv nTok -> IntMap (List (List (TokId nTok))) -> Nat -> AmbiguityReport nTok
    runSampling env tested0 steps0 =
      if steps0 >= maxSearchSteps
        then AmbiguityUnproven maxWitnessLength maxSearchSteps
        else
          let remBudget = minus maxSearchSteps steps0
              maxAtt = remBudget * 3 + 16
              st0 = MkAmbSampleState 0x517cc1b7 tested0 steps0 0
          in case whileBinaryPure 18 st0 (sampleStep maxAtt) of
               Left rep => rep
               Right _  => AmbiguityUnproven maxWitnessLength maxSearchSteps
      where
        sampleStep : Nat -> AmbSampleState nTok -> Either (AmbiguityReport nTok) (AmbSampleState nTok)
        sampleStep maxAtt st =
          if st.asStepsUsed >= maxSearchSteps || st.asAttempts >= maxAtt
            then Left (AmbiguityUnproven maxWitnessLength maxSearchSteps)
            else
              let (mWord, rng1) = sampleOneCandidate env st.asRng
              in case mWord of
                   Nothing =>
                     Right (MkAmbSampleState rng1 st.asTested st.asStepsUsed (S st.asAttempts))
                   Just word =>
                     let (mCnt, wasNew, tested1) = testCandidate env word st.asTested
                     in case mCnt of
                          Just cnt => Left (AmbiguityFound word cnt)
                          Nothing =>
                            let s1 = if wasNew then S st.asStepsUsed else st.asStepsUsed
                            in Right (MkAmbSampleState rng1 tested1 s1 (S st.asAttempts))
