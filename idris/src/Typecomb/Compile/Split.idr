-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified parametric state splitter (`SplitKey` BFS specialization).
|||
||| Replaces separate precedence-splitting and follow-state passes with ONE
||| uniform reachable specialization BFS over `SplitKey`:
|||   - Precedence DAG (`CorePrecDag`): filters left/right recursive corners by
|||     `coreIsTighter` + `LeftAssoc`/`RightAssoc`/`NonAssoc`/`Asymmetric`/`Closed`
|||   - `Guard` (`notFollowedBy` / `followedBy`): propagates `forbidNext` into
|||     trailing right-boundary symbols and prunes impossible token branches
|||   - `WithFlag`: statically specializes finite boolean registers (`flagMask : Bits32`)
|||     into separate states with zero runtime flag checks
|||   - `Ref(forbidBr)`: filters branch-exclusion masks (`Bits64`)
|||
||| Emits a dense, compact, `Fin`-indexed `FlatGrammar nTok` with exact branch
||| nullability populated.
module Typecomb.Compile.Split

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.Vect
import public Typecomb.Compile.Ir
import Typecomb.Compile.Optimize
import Typecomb.Core.BitMask
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn

%default total

------------------------------------------------------------------------------
-- Uniform Parametric State Key (`SplitKey`)
------------------------------------------------------------------------------

||| Uniform parametric state key unifying rule identity, precedence level/side,
||| finite scoped boolean registers (`WithFlag`), token-level right-boundary
||| negative lookahead (`forbidNext`), and `Ref` branch-exclusion (`forbidBr`).
public export
record SplitKey (nRule, nTok : Nat) where
  constructor MkSplitKey
  ruleId     : Fin nRule
  precLevel  : Nat          -- 0 = unrestricted; S g = precedence group index g in CorePrecDag
  precSide   : Nat          -- 0 = none, 1 = left corner, 2 = right corner
  flagMask   : Bits32       -- specialized finite scoped registers (WithFlag, bits 0..31)
  forbidNext : BitMask nTok -- token-level notFollowedBy restriction on right boundary
  forbidBr   : Bits64       -- branch-exclusion mask from Ref(forbid)

public export
Eq (SplitKey nRule nTok) where
  a == b =
    a.ruleId == b.ruleId &&
    a.precLevel == b.precLevel &&
    a.precSide == b.precSide &&
    a.flagMask == b.flagMask &&
    a.forbidNext == b.forbidNext &&
    a.forbidBr == b.forbidBr

||| Unrestricted entry `SplitKey` for `entryRule`.
public export
entrySplitKey : {nRule, nTok : Nat} -> RuleId nRule -> SplitKey nRule nTok
entrySplitKey r = MkSplitKey (finOf r) 0 0 0 emptyMask 0

||| Default reachable state specialization cap.
public export
defaultMaxSplitStates : Nat
defaultMaxSplitStates = 4096

||| Detailed output of `splitGrammarDetailed` pairing the lowered `FlatGrammar`
||| with the exact `SplitKey` of every generated state.
public export
record SplitResult (nTok, nRule : Nat) where
  constructor MkSplitResult
  grammar : FlatGrammar nTok
  keys    : Vect grammar.nStates (SplitKey nRule nTok)

------------------------------------------------------------------------------
-- Bit Helpers for `flagMask : Bits32` and `forbidBr : Bits64`
------------------------------------------------------------------------------

setFlagBit : Bits32 -> Nat -> Bool -> Bits32
setFlagBit cur fid True  = prim__or_Bits32 cur (prim__shl_Bits32 1 (cast fid))
setFlagBit cur fid False =
  prim__and_Bits32 cur (prim__xor_Bits32 0xffffffff (prim__shl_Bits32 1 (cast fid)))

isBranchForbidden : Bits64 -> Nat -> Bool
isBranchForbidden mask brIdx =
  if brIdx < 64
    then prim__and_Bits64 mask (prim__shl_Bits64 1 (cast brIdx)) /= 0
    else False

------------------------------------------------------------------------------
-- Lookahead FIRST Extraction (`Guard` Token Mask)
------------------------------------------------------------------------------

mutual
  astLookFirst : {nTok, nRule : Nat} -> Vect nRule (CoreRuleBody nTok nRule) ->
                 (fuel : Nat) -> SynAst nTok nRule -> (BitMask nTok, Bool)
  astLookFirst _ _ AstFail = (emptyMask, False)
  astLookFirst _ _ AstPure = (emptyMask, True)
  astLookFirst _ _ (AstTok t) = (singleton (finOf t), False)
  astLookFirst rules fuel (AstSeq a b) =
    let (fa, na) = astLookFirst rules fuel a
    in if na
         then let (fb, nb) = astLookFirst rules fuel b
              in (union fa fb, nb)
         else (fa, False)
  astLookFirst rules fuel (AstAlt a b) =
    let (fa, na) = astLookFirst rules fuel a
        (fb, nb) = astLookFirst rules fuel b
    in (union fa fb, na || nb)
  astLookFirst rules fuel (AstSelect u _) = astLookFirst rules fuel u
  astLookFirst _ Z (AstRef _ _) = (emptyMask, False)
  astLookFirst rules (S fuel) (AstRef r _) = bodyLookFirst rules fuel (index (finOf r) rules)
  astLookFirst rules fuel (AstGuard _ _ b) = astLookFirst rules fuel b
  astLookFirst rules fuel (AstFoldMany b) =
    let (fb, _) = astLookFirst rules fuel b
    in (fb, True)
  astLookFirst rules fuel (AstSpanned e) = astLookFirst rules fuel e
  astLookFirst rules fuel (AstControl _ e) = astLookFirst rules fuel e

  bodyLookFirst : {nTok, nRule : Nat} -> Vect nRule (CoreRuleBody nTok nRule) ->
                  (fuel : Nat) -> CoreRuleBody nTok nRule -> (BitMask nTok, Bool)
  bodyLookFirst rules fuel (CorePlain body) = astLookFirst rules fuel body
  bodyLookFirst rules fuel (CorePrec _ _ brs) =
    foldl (\(accM, accN), br =>
            let (fm, fn) = astLookFirst rules fuel br.body
            in (union accM fm, accN || fn))
          (emptyMask, False)
          brs

extractLookaheadMask : {nTok, nRule : Nat} -> Vect nRule (CoreRuleBody nTok nRule) ->
                       SynAst nTok nRule -> BitMask nTok
extractLookaheadMask {nRule} rules look = fst (astLookFirst rules (S nRule) look)

------------------------------------------------------------------------------
-- Branch Sequence Flattening (With `WithFlag` Scoping)
------------------------------------------------------------------------------

data SeqItem : (nTok, nRule : Nat) -> Type where
  ItemTok     : TokId nTok -> SeqItem nTok nRule
  ItemRef     : RuleId nRule -> Bits64 -> Bits32 -> SeqItem nTok nRule
  ItemGuard   : Bool -> BitMask nTok -> SeqItem nTok nRule
  ItemControl : ControlOp -> SeqItem nTok nRule

-- Flatten a single branch AST into `Maybe (List (SeqItem nTok nRule))`
-- (`Nothing` indicates a dead `AstFail` branch).
flattenSeqItems : {nTok, nRule : Nat} -> Vect nRule (CoreRuleBody nTok nRule) ->
                  Bits32 -> SynAst nTok nRule -> SnocList (SeqItem nTok nRule) ->
                  Maybe (SnocList (SeqItem nTok nRule))
flattenSeqItems _ _ AstFail _ = Nothing
flattenSeqItems _ _ AstPure acc = Just acc
flattenSeqItems _ _ (AstTok t) acc = Just (acc :< ItemTok t)
flattenSeqItems rules flags (AstSeq a b) acc =
  case flattenSeqItems rules flags a acc of
    Nothing   => Nothing
    Just acc1 => flattenSeqItems rules flags b acc1
flattenSeqItems rules flags (AstAlt a _) acc =
  -- Top-level Alts are split before calling `flattenSeqItems`; defensive fallback picks left.
  flattenSeqItems rules flags a acc
flattenSeqItems rules flags (AstSelect u _) acc =
  -- Desugared in `Optimize`; defensive fallback lowers scrutinee.
  flattenSeqItems rules flags u acc
flattenSeqItems _ flags (AstRef r forbidMask) acc =
  Just (acc :< ItemRef r forbidMask flags)
flattenSeqItems rules flags (AstGuard pos look body) acc =
  let mask = extractLookaheadMask rules look
  in flattenSeqItems rules flags body (acc :< ItemGuard pos mask)
flattenSeqItems rules flags (AstFoldMany body) acc =
  -- Desugared in `Optimize`; defensive fallback treats as empty.
  Just acc
flattenSeqItems rules flags (AstSpanned inner) acc =
  flattenSeqItems rules flags inner acc
flattenSeqItems rules flags (AstControl op inner) acc =
  case op of
    WithFlag fid val =>
      if fid < 32
        then flattenSeqItems rules (setFlagBit flags fid val) inner acc
        else flattenSeqItems rules flags inner (acc :< ItemControl (WithFlag fid val))
    Commit => flattenSeqItems rules flags inner (acc :< ItemControl Commit)
    Layout lop => flattenSeqItems rules flags inner (acc :< ItemControl (Layout lop))
    Label lid => flattenSeqItems rules flags inner (acc :< ItemControl (Label lid))
    Hide => flattenSeqItems rules flags inner (acc :< ItemControl Hide)
    EmitSide sid => flattenSeqItems rules flags inner (acc :< ItemControl (EmitSide sid))

splitPlainAlts : SynAst nTok nRule -> List (SynAst nTok nRule)
splitPlainAlts AstFail          = []
splitPlainAlts AstPure          = [AstPure]
splitPlainAlts (AstTok t)       = [AstTok t]
splitPlainAlts (AstSeq a b)     = [AstSeq a b]
splitPlainAlts (AstAlt a b)     = splitPlainAlts a ++ splitPlainAlts b
splitPlainAlts (AstSelect u f)  = [AstSelect u f]
splitPlainAlts (AstRef r m)     = [AstRef r m]
splitPlainAlts (AstGuard p l b) = [AstGuard p l b]
splitPlainAlts (AstFoldMany b)  = [AstFoldMany b]
splitPlainAlts (AstSpanned e)   = [AstSpanned e]
splitPlainAlts (AstControl o e) = [AstControl o e]

------------------------------------------------------------------------------
-- Precedence DAG Admission & Corner Resolution
------------------------------------------------------------------------------

-- Returns `(admitted, admittedViaAmbiguousIncomparable)`.
checkPrecOrder : CorePrecDag nGroups -> Fin nGroups -> (precSide : Nat) ->
                 (leftGrp, rightGrp : Fin nGroups) -> (Bool, Bool)
checkPrecOrder dag parentGrp precSide lg rg =
  let brGrp = if precSide == 1 then rg else lg
  in if coreIsTighter dag brGrp parentGrp
       then (True, False)
       else if brGrp == parentGrp
         then case coreAssocOf dag parentGrp of
                LeftAssoc  => (precSide == 1, False)
                RightAssoc => (precSide == 2, False)
                NonAssoc   => (False, False)
         else if coreIsLooser dag brGrp parentGrp
           then (False, False)
           else case dag.incomp of
                  RejectIncomparable    => (False, False)
                  AmbiguousIncomparable => (True, True)

dagGroupHasIncomparable : {nGroups : Nat} -> CorePrecDag nGroups -> Fin nGroups -> Bool
dagGroupHasIncomparable {nGroups} dag g =
  any (\other => not (coreIsComparable dag g other)) (allFinsList nGroups)

admitPrecBranch : {nGroups : Nat} -> CorePrecDag nGroups ->
                  (precLevel, precSide : Nat) -> PrecSpec (Fin nGroups) ->
                  (Bool, Bool)
admitPrecBranch {nGroups} dag Z _ spec =
  case dag.incomp of
    RejectIncomparable => (True, False)
    AmbiguousIncomparable =>
      case spec of
        Closed          => (True, False)
        InGroup g       => (True, dagGroupHasIncomparable dag g)
        Asymmetric lg rg => (True, dagGroupHasIncomparable dag lg || dagGroupHasIncomparable dag rg)
admitPrecBranch {nGroups} dag (S pNat) precSide spec =
  case natToFin pNat nGroups of
    Nothing => (True, False)
    Just parentGrp =>
      case spec of
        Closed          => (True, False)
        InGroup g       => checkPrecOrder dag parentGrp precSide g g
        Asymmetric lg rg => checkPrecOrder dag parentGrp precSide lg rg

isSyntacticItem : SeqItem nTok nRule -> Bool
isSyntacticItem (ItemTok _)     = True
isSyntacticItem (ItemRef _ _ _) = True
isSyntacticItem (ItemGuard _ _) = False
isSyntacticItem (ItemControl _) = False

findSynBounds : Nat -> List (SeqItem nTok nRule) -> (Maybe Nat, Maybe Nat) ->
                (Maybe Nat, Maybe Nat)
findSynBounds _ [] bounds = bounds
findSynBounds idx (it :: rest) (mFirst, mLast) =
  if isSyntacticItem it
    then let mFirst' = case mFirst of
                         Nothing => Just idx
                         Just f  => Just f
         in findSynBounds (S idx) rest (mFirst', Just idx)
    else findSynBounds (S idx) rest (mFirst, mLast)

indexItems : Nat -> List a -> List (Nat, a)
indexItems _ [] = []
indexItems i (x :: xs) = (i, x) :: indexItems (S i) xs

data PrecCornerSpec : Type where
  NoPrecCorner  : PrecCornerSpec
  HasPrecCorner : (leftLevel, rightLevel : Nat) -> PrecCornerSpec

cornerSpecOf : PrecSpec (Fin nGroups) -> PrecCornerSpec
cornerSpecOf Closed           = NoPrecCorner
cornerSpecOf (InGroup g)      = HasPrecCorner (S (finToNat g)) (S (finToNat g))
cornerSpecOf (Asymmetric l r) = HasPrecCorner (S (finToNat l)) (S (finToNat r))

branchPrecInfo : CorePrecDag nGroups -> PrecSpec (Fin nGroups) -> Bool -> Maybe (Nat, Assoc)
branchPrecInfo _ _ True = Nothing -- AmbiguousIncomparable: do not certify as Pratt
branchPrecInfo _ Closed False = Nothing
branchPrecInfo dag (InGroup g) False = Just (S (finToNat g), coreAssocOf dag g)
branchPrecInfo dag (Asymmetric lg _) False = Just (S (finToNat lg), coreAssocOf dag lg)

------------------------------------------------------------------------------
-- Reachable Specialization BFS Engine
------------------------------------------------------------------------------

data RawFlatSym : (nTok : Nat) -> Type where
  RSymTok     : TokId nTok -> RawFlatSym nTok
  RSymCall    : Nat -> RawFlatSym nTok
  RSymGuard   : Bool -> BitMask nTok -> RawFlatSym nTok
  RSymControl : ControlOp -> RawFlatSym nTok

record RawFlatBranch (nTok : Nat) where
  constructor MkRawFlatBranch
  branchIdx  : Nat
  origRule   : Nat
  origBranch : Nat
  rhs        : List (RawFlatSym nTok)
  precInfo   : Maybe (Nat, Assoc)

record RawFlatState (nTok : Nat) where
  constructor MkRawFlatState
  stateIdx   : Nat
  origRule   : Nat
  branches   : List (RawFlatBranch nTok)
  usesLayout : Bool
  hasCommit  : Bool

record BfsTable (nRule, nTok : Nat) where
  constructor MkBfsTable
  maxStates : Nat
  count     : Nat
  keys      : SnocList (Nat, SplitKey nRule nTok)
  queue     : SnocList (Nat, SplitKey nRule nTok)

lookupKeyIdx : SplitKey nRule nTok -> List (Nat, SplitKey nRule nTok) -> Maybe Nat
lookupKeyIdx _ [] = Nothing
lookupKeyIdx target ((idx, k) :: rest) =
  if k == target then Just idx else lookupKeyIdx target rest

internKey : {nRule, nTok : Nat} -> SplitKey nRule nTok -> BfsTable nRule nTok ->
            (Nat, BfsTable nRule nTok)
internKey key tbl =
  case lookupKeyIdx key (tbl.keys <>> []) of
    Just idx => (idx, tbl)
    Nothing =>
      if tbl.count < tbl.maxStates
        then
          let idx = tbl.count
              tbl' = MkBfsTable tbl.maxStates (S idx)
                                (tbl.keys :< (idx, key))
                                (tbl.queue :< (idx, key))
          in (idx, tbl')
        else
          -- Cap reached: fall back to unrestricted base state for this rule.
          let baseKey = MkSplitKey key.ruleId 0 0 0 emptyMask 0
          in case lookupKeyIdx baseKey (tbl.keys <>> []) of
               Just idx => (idx, tbl)
               Nothing  =>
                 let idx = tbl.count
                     tbl' = MkBfsTable tbl.maxStates (S idx)
                                       (tbl.keys :< (idx, baseKey))
                                       (tbl.queue :< (idx, baseKey))
                 in (idx, tbl')

prependForbid : BitMask nTok -> List (RawFlatSym nTok) -> List (RawFlatSym nTok)
prependForbid mask syms =
  if isEmpty mask then syms else RSymGuard False mask :: syms

-- Right-to-left specialization of a branch's `SeqItem`s:
-- propagates `forbidNext` into trailing `Ref`s / `Tok`s, folds token guards,
-- prunes statically impossible guard+token collisions, and interns child `SplitKey`s.
record RtlAcc (nRule, nTok : Nat) where
  constructor MkRtlAcc
  pruned    : Bool
  curForbid : BitMask nTok
  outSyms   : List (RawFlatSym nTok)
  table     : BfsTable nRule nTok

headRawTok : List (RawFlatSym nTok) -> Maybe (TokId nTok)
headRawTok [] = Nothing
headRawTok (RSymTok t :: _) = Just t
headRawTok (RSymCall _ :: _) = Nothing
headRawTok (RSymGuard _ _ :: _) = Nothing
headRawTok (RSymControl _ :: _) = Nothing

specializeItemsRtl : {nRule, nTok : Nat} ->
                     (curRule : Fin nRule) ->
                     (cornerSpec : PrecCornerSpec) ->
                     (firstSyn, lastSyn : Maybe Nat) ->
                     List (Nat, SeqItem nTok nRule) ->
                     RtlAcc nRule nTok -> RtlAcc nRule nTok
specializeItemsRtl _ _ _ _ [] acc = acc
specializeItemsRtl curRule cornerSpec firstSyn lastSyn ((idx, item) :: rest) acc =
  if acc.pruned
    then acc
    else case item of
           ItemTok tok =>
             let syms' = RSymTok tok :: prependForbid acc.curForbid acc.outSyms
             in specializeItemsRtl curRule cornerSpec firstSyn lastSyn rest
                  (MkRtlAcc False emptyMask syms' acc.table)
           ItemRef targetR refForbid itemFlags =>
             let cornerPair : (Nat, Nat) =
                   if finOf targetR == curRule
                     then case cornerSpec of
                            NoPrecCorner => (0, 0)
                            HasPrecCorner lLvl rLvl =>
                              if Just idx == firstSyn && Just idx /= lastSyn
                                then (lLvl, 1)
                                else if Just idx == lastSyn && Just idx /= firstSyn
                                  then (rLvl, 2)
                                  else (0, 0)
                     else (0, 0)
                 cPrec = fst cornerPair
                 cSide = snd cornerPair
                 childKey = MkSplitKey (finOf targetR) cPrec cSide itemFlags acc.curForbid refForbid
                 (childIdx, tbl') = internKey childKey acc.table
                 syms' = RSymCall childIdx :: acc.outSyms
             in specializeItemsRtl curRule cornerSpec firstSyn lastSyn rest
                  (MkRtlAcc False emptyMask syms' tbl')
           ItemGuard False mask =>
             case headRawTok acc.outSyms of
               Just nextTok =>
                 if member (finOf nextTok) mask
                   then MkRtlAcc True emptyMask [] acc.table
                   else specializeItemsRtl curRule cornerSpec firstSyn lastSyn rest acc
               Nothing =>
                 let forbid' = union acc.curForbid mask
                 in specializeItemsRtl curRule cornerSpec firstSyn lastSyn rest
                      (MkRtlAcc False forbid' acc.outSyms acc.table)
           ItemGuard True mask =>
             case headRawTok acc.outSyms of
               Just nextTok =>
                 if member (finOf nextTok) mask
                   then specializeItemsRtl curRule cornerSpec firstSyn lastSyn rest acc
                   else MkRtlAcc True emptyMask [] acc.table
               Nothing =>
                 let syms1 = prependForbid acc.curForbid acc.outSyms
                 in specializeItemsRtl curRule cornerSpec firstSyn lastSyn rest
                      (MkRtlAcc False emptyMask (RSymGuard True mask :: syms1) acc.table)
           ItemControl op =>
             let syms' = RSymControl op :: acc.outSyms
             in specializeItemsRtl curRule cornerSpec firstSyn lastSyn rest
                  (MkRtlAcc False acc.curForbid syms' acc.table)

specializeOneBranch : {nRule, nTok : Nat} ->
                      Vect nRule (CoreRuleBody nTok nRule) ->
                      (curRule : Fin nRule) ->
                      (origRule : Nat) ->
                      (origBranch : Nat) ->
                      (cornerSpec : PrecCornerSpec) ->
                      (precInfo : Maybe (Nat, Assoc)) ->
                      (key : SplitKey nRule nTok) ->
                      (body : SynAst nTok nRule) ->
                      BfsTable nRule nTok ->
                      (Maybe (RawFlatBranch nTok), BfsTable nRule nTok)
specializeOneBranch rules curRule origRule origBranch cornerSpec precInfo key body tbl =
  case flattenSeqItems rules key.flagMask body [<] of
    Nothing => (Nothing, tbl)
    Just snocItems =>
      let items = snocItems <>> []
          (mFirst, mLast) = findSynBounds 0 items (Nothing, Nothing)
          indexedRev = reverse (indexItems 0 items)
          initAcc = MkRtlAcc False key.forbidNext [] tbl
          finalAcc = specializeItemsRtl curRule cornerSpec mFirst mLast indexedRev initAcc
      in if finalAcc.pruned
           then (Nothing, finalAcc.table)
           else
             let finalSyms = prependForbid finalAcc.curForbid finalAcc.outSyms
                 br = MkRawFlatBranch 0 origRule origBranch finalSyms precInfo
             in (Just br, finalAcc.table)

numberBranches : Nat -> List (RawFlatBranch nTok) -> List (RawFlatBranch nTok)
numberBranches _ [] = []
numberBranches idx (b :: bs) =
  MkRawFlatBranch idx b.origRule b.origBranch b.rhs b.precInfo :: numberBranches (S idx) bs

specializePlainAlts : {nRule, nTok : Nat} ->
                      Vect nRule (CoreRuleBody nTok nRule) ->
                      (curRule : Fin nRule) ->
                      (origRule : Nat) ->
                      (origBrIdx : Nat) ->
                      (key : SplitKey nRule nTok) ->
                      List (SynAst nTok nRule) ->
                      SnocList (RawFlatBranch nTok) ->
                      BfsTable nRule nTok ->
                      (List (RawFlatBranch nTok), BfsTable nRule nTok)
specializePlainAlts _ _ _ _ _ [] acc tbl = (numberBranches 0 (acc <>> []), tbl)
specializePlainAlts rules curRule origRule origBrIdx key (a :: as) acc tbl =
  if isBranchForbidden key.forbidBr origBrIdx
    then specializePlainAlts rules curRule origRule (S origBrIdx) key as acc tbl
    else
      let (mBr, tbl1) = specializeOneBranch rules curRule origRule origBrIdx
                                            NoPrecCorner Nothing key a tbl
          acc' = case mBr of
                   Nothing => acc
                   Just br => acc :< br
      in specializePlainAlts rules curRule origRule (S origBrIdx) key as acc' tbl1

specializePrecBranches : {nRule, nTok, nGroups : Nat} ->
                         Vect nRule (CoreRuleBody nTok nRule) ->
                         CorePrecDag nGroups ->
                         (curRule : Fin nRule) ->
                         (origRule : Nat) ->
                         (key : SplitKey nRule nTok) ->
                         List (CorePrecBranch nTok nRule nGroups) ->
                         SnocList (RawFlatBranch nTok) ->
                         BfsTable nRule nTok ->
                         (List (RawFlatBranch nTok), BfsTable nRule nTok)
specializePrecBranches _ _ _ _ _ [] acc tbl = (numberBranches 0 (acc <>> []), tbl)
specializePrecBranches rules dag curRule origRule key (br :: brs) acc tbl =
  if isBranchForbidden key.forbidBr br.origBranch
    then specializePrecBranches rules dag curRule origRule key brs acc tbl
    else
      let (admitted, viaAmbig) = admitPrecBranch dag key.precLevel key.precSide br.prec
      in if not admitted
           then specializePrecBranches rules dag curRule origRule key brs acc tbl
           else
             let cSpec = cornerSpecOf br.prec
                 pInfo = branchPrecInfo dag br.prec viaAmbig
                 (mBr, tbl1) = specializeOneBranch rules curRule origRule br.origBranch
                                                   cSpec pInfo key br.body tbl
                 acc' = case mBr of
                          Nothing => acc
                          Just b  => acc :< b
             in specializePrecBranches rules dag curRule origRule key brs acc' tbl1

symUsesLayout : RawFlatSym nTok -> Bool
symUsesLayout (RSymTok _)             = False
symUsesLayout (RSymCall _)            = False
symUsesLayout (RSymGuard _ _)         = False
symUsesLayout (RSymControl Commit)        = False
symUsesLayout (RSymControl (Layout _))    = True
symUsesLayout (RSymControl (WithFlag _ _)) = False
symUsesLayout (RSymControl (Label _))     = False
symUsesLayout (RSymControl Hide)          = False
symUsesLayout (RSymControl (EmitSide _))  = False

symHasCommit : RawFlatSym nTok -> Bool
symHasCommit (RSymTok _)                  = False
symHasCommit (RSymCall _)                 = False
symHasCommit (RSymGuard _ _)              = False
symHasCommit (RSymControl Commit)         = True
symHasCommit (RSymControl (Layout _))     = False
symHasCommit (RSymControl (WithFlag _ _)) = False
symHasCommit (RSymControl (Label _))      = False
symHasCommit (RSymControl Hide)           = False
symHasCommit (RSymControl (EmitSide _))   = False

specializeState : {nRule, nTok : Nat} ->
                  Vect nRule (CoreRuleBody nTok nRule) ->
                  Vect nRule Nat ->
                  (stateIdx : Nat) ->
                  (key : SplitKey nRule nTok) ->
                  BfsTable nRule nTok ->
                  (RawFlatState nTok, BfsTable nRule nTok)
specializeState rules origRuleOf stIdx key tbl =
  let origR = index key.ruleId origRuleOf
      (brs, tbl') = case index key.ruleId rules of
                      CorePlain body =>
                        specializePlainAlts rules key.ruleId origR 0 key (splitPlainAlts body) [<] tbl
                      CorePrec _ dag precBrs =>
                        specializePrecBranches rules dag key.ruleId origR key precBrs [<] tbl
      stLayout = any (\b => any symUsesLayout b.rhs) brs
      stCommit = any (\b => any symHasCommit b.rhs) brs
  in (MkRawFlatState stIdx origR brs stLayout stCommit, tbl')

bfsLoop : {nRule, nTok : Nat} ->
          (fuel : Nat) ->
          Vect nRule (CoreRuleBody nTok nRule) ->
          Vect nRule Nat ->
          List (Nat, SplitKey nRule nTok) ->
          BfsTable nRule nTok ->
          SnocList (RawFlatState nTok) ->
          (List (RawFlatState nTok), List (Nat, SplitKey nRule nTok))
bfsLoop Z _ _ _ tbl done = (done <>> [], tbl.keys <>> [])
bfsLoop (S fuel) rules origRuleOf pending tbl done =
  case pending of
    [] =>
      case tbl.queue <>> [] of
        [] => (done <>> [], tbl.keys <>> [])
        nextBatch =>
          let tblEmptyQ = MkBfsTable tbl.maxStates tbl.count tbl.keys [<]
          in bfsLoop fuel rules origRuleOf nextBatch tblEmptyQ done
    ((stIdx, key) :: restPending) =>
      let (rawSt, tbl1) = specializeState rules origRuleOf stIdx key tbl
      in bfsLoop fuel rules origRuleOf restPending tbl1 (done :< rawSt)

------------------------------------------------------------------------------
-- Finalize `RawFlatState` -> Dense `Fin nStates`-Indexed `FlatGrammar`
------------------------------------------------------------------------------

finOfNatBounded : (k : Nat) -> Nat -> Fin (S k)
finOfNatBounded k i = case natToFin i (S k) of
  Just f  => f
  Nothing => FZ

finalizeSym : (k : Nat) -> RawFlatSym nTok -> FlatSym nTok (S k)
finalizeSym _ (RSymTok t)      = SymTok t
finalizeSym k (RSymCall idx)   = SymCall (MkStateId (finOfNatBounded k idx))
finalizeSym _ (RSymGuard p m)  = SymGuard p m
finalizeSym _ (RSymControl op) = SymControl op

finalizeBranch : (k : Nat) -> RawFlatBranch nTok -> FlatBranch nTok (S k)
finalizeBranch k br =
  MkFlatBranch br.branchIdx br.origRule br.origBranch
               (map (finalizeSym k) br.rhs)
               br.precInfo
               False

finalizeState : (k : Nat) -> RawFlatState nTok -> FlatRuleState nTok (S k)
finalizeState k st =
  MkFlatRuleState (MkStateId (finOfNatBounded k st.stateIdx))
                  st.origRule
                  (map (finalizeBranch k) st.branches)
                  st.usesLayout
                  st.hasCommit

alignKeys : (n : Nat) -> List (Nat, SplitKey nRule nTok) -> SplitKey nRule nTok ->
            Vect n (SplitKey nRule nTok)
alignKeys Z _ _ = []
alignKeys (S k) [] defK = defK :: alignKeys k [] defK
alignKeys (S k) ((_, key) :: rest) defK = key :: alignKeys k rest defK

rhsNullableSplit : Vect m Bool -> List (FlatSym nTok m) -> Bool
rhsNullableSplit _ [] = True
rhsNullableSplit nv (SymTok _ :: _)      = False
rhsNullableSplit nv (SymCall s :: rs)    = index (finOf s) nv && rhsNullableSplit nv rs
rhsNullableSplit nv (SymGuard _ _ :: rs) = rhsNullableSplit nv rs
rhsNullableSplit nv (SymControl _ :: rs) = rhsNullableSplit nv rs

buildSplitResult : {nTok, nR : Nat} ->
                   (k : Nat) ->
                   (origCnt : Nat) ->
                   (roleFn : Fin nTok -> TokRole) ->
                   (usesSel : Bool) ->
                   (eKey : SplitKey nR nTok) ->
                   (keyPairs : List (Nat, SplitKey nR nTok)) ->
                   Vect (S k) (RawFlatState nTok) ->
                   SplitResult nTok nR
buildSplitResult k origCnt roleFn usesSel eKey keyPairs rawVect =
  let stsVect : Vect (S k) (FlatRuleState nTok (S k)) = map (finalizeState k) rawVect
      anyLayout = any (\s => s.usesLayout) stsVect
      nVec : Vect (S k) Bool =
        computeNullableFlat (MkFlatGrammar (S k) origCnt (MkStateId FZ) stsVect roleFn anyLayout usesSel)
      updBr : FlatBranch nTok (S k) -> FlatBranch nTok (S k)
      updBr br = MkFlatBranch br.branchIdx br.origRule br.origBranch br.rhs br.precInfo
                              (rhsNullableSplit nVec br.rhs)
      stsVect1 = map (\s => MkFlatRuleState s.stateId s.origRule (map updBr s.branches)
                                            s.usesLayout s.hasCommit) stsVect
      keysVect = alignKeys (S k) keyPairs eKey
  in MkSplitResult
       (MkFlatGrammar (S k) origCnt (MkStateId FZ) stsVect1 roleFn anyLayout usesSel)
       keysVect

||| Run the unified parametric state splitter with an explicit state cap,
||| returning both the `FlatGrammar` (with exact branch nullability populated)
||| and the `Vect` of `SplitKey`s for every generated state.
export
splitGrammarDetailed : {nTok : Nat} -> (maxStates : Nat) -> (core : CoreGrammar nTok) ->
                       SplitResult nTok core.nRules
splitGrammarDetailed {nTok} maxStates (MkCoreGrammar nR origCnt entry origRuleOf rules roleFn usesSel) =
  let cap      = max 1 maxStates
      eKey     = entrySplitKey {nRule = nR} {nTok} entry
      initTbl  = MkBfsTable cap 1 ([<] :< (0, eKey)) [<]
      -- Total fuel: at most `cap + nR` state pops plus queue flushes.
      fuel     = S (2 * (cap + nR) + 2)
      (rawStates, keyPairs) = bfsLoop fuel rules origRuleOf [(0, eKey)] initTbl [<]
  in case rawStates of
       [] =>
         -- Unreachable since entry state 0 is always seeded; total fallback.
         let emptySt = MkFlatRuleState (MkStateId FZ) (index (finOf entry) origRuleOf) [] False False
         in MkSplitResult
              (MkFlatGrammar 1 origCnt (MkStateId FZ) [emptySt] roleFn False usesSel)
              [eKey]
       (st0 :: restSts) =>
         buildSplitResult (length restSts) origCnt roleFn usesSel eKey keyPairs
                          (st0 :: fromList restSts)

||| Run the unified parametric state splitter with `defaultMaxSplitStates`,
||| producing a dense, `Fin`-indexed `FlatGrammar nTok`.
export
splitGrammar : {nTok : Nat} -> CoreGrammar nTok -> FlatGrammar nTok
splitGrammar core = (splitGrammarDetailed defaultMaxSplitStates core).grammar
