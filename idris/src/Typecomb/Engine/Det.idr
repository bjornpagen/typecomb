-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tier 0 Flat-Table LL(1) + Pratt Deterministic Stack VM.
|||
||| Compiles a certified deterministic `VerifiedGrammar nTok` ONCE into dense
||| `Data.Buffer`-backed flat dispatch tables (`predictTable`, `ledTable`,
||| `rhsSyms`, `branchStart`) and executes directly over SoA `TokenTape` using
||| an explicit growable flat `Int32` `Buffer` call stack:
||| - ZERO `Token` heap allocations, ZERO `Nat` cursor arithmetic inside hot loops
||| - 1 single `getInt16` lookup per nonterminal dispatch
||| - Handles 100,000+ nested delimiters and left-recursive Pratt chains with
|||   zero native call-stack recursion
||| - Emits post-order `"HDT1"` `TapeEvent`s via zero-allocation `foldDet`,
|||   `parseDetEvents`, or single-pass `parseDetHdt1`
||| - Computes exact cold-path expected token sets directly from `predictTable`
module Typecomb.Engine.Det

import Data.Bits
import Data.Buffer
import Data.Fin
import Data.List
import Data.Maybe
import Data.SnocList
import Data.Vect
import Typecomb.Compile.Analyze
import Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Cursor
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Syn
import Typecomb.Engine.Sppf
import Typecomb.Hadal.Tape

%default total

------------------------------------------------------------------------------
-- Closed Build Error Sum & Packed Int32 Bytecode Opcodes
------------------------------------------------------------------------------

||| Closed error sum for compiling a `VerifiedGrammar` into `DetTables`.
public export
data DetBuildErr
  = NotDeterministic
  | TableTooLarge
  | AllocFailed

public export
Eq DetBuildErr where
  NotDeterministic == other = case other of
    NotDeterministic => True
    TableTooLarge    => False
    AllocFailed      => False
  TableTooLarge == other = case other of
    TableTooLarge    => True
    NotDeterministic => False
    AllocFailed      => False
  AllocFailed == other = case other of
    AllocFailed      => True
    NotDeterministic => False
    TableTooLarge    => False

public export
Show DetBuildErr where
  show NotDeterministic = "NotDeterministic"
  show TableTooLarge    = "TableTooLarge"
  show AllocFailed      = "AllocFailed"

-- Flat Int32 bytecode opcodes packed in `rhsSyms : Buffer`.
public export
OP_TOK : Int32
OP_TOK = 0

public export
OP_CALL : Int32
OP_CALL = 1

public export
OP_REDUCE : Int32
OP_REDUCE = 2

public export
OP_FORBID_NEXT : Int32
OP_FORBID_NEXT = 3

public export
OP_REQUIRE_NEXT : Int32
OP_REQUIRE_NEXT = 4

public export
OP_LAYOUT_CHECK : Int32
OP_LAYOUT_CHECK = 5

public export
OP_COMMIT : Int32
OP_COMMIT = 6

public export
OP_FORBID_NEXT_WIDE : Int32
OP_FORBID_NEXT_WIDE = 7

public export
OP_REQUIRE_NEXT_WIDE : Int32
OP_REQUIRE_NEXT_WIDE = 8

public export
OP_END : Int32
OP_END = 9

-- Explicit flat stack frame kinds.
public export
FRAME_LL1 : Int32
FRAME_LL1 = 0

public export
FRAME_PRATT_NUD : Int32
FRAME_PRATT_NUD = 1

public export
FRAME_PRATT_LED : Int32
FRAME_PRATT_LED = 2

-- Frame stride in bytes: 6 x Int32 = 24 bytes per call-stack frame.
FRAME_BYTES : Int
FRAME_BYTES = 24

public export
layoutOpToInt32 : LayoutOp -> Int32
layoutOpToInt32 Block              = 0
layoutOpToInt32 BlockAfter         = 1
layoutOpToInt32 NonEmptyBlock      = 2
layoutOpToInt32 NonEmptyBlockAfter = 3
layoutOpToInt32 CheckAtEnd         = 4
layoutOpToInt32 CheckContinue      = 5
layoutOpToInt32 MustContinue       = 6

public export
int32ToLayoutOp : Int32 -> LayoutOp
int32ToLayoutOp code =
  if code == 0 then Block
  else if code == 1 then BlockAfter
  else if code == 2 then NonEmptyBlock
  else if code == 3 then NonEmptyBlockAfter
  else if code == 4 then CheckAtEnd
  else if code == 5 then CheckContinue
  else MustContinue

------------------------------------------------------------------------------
-- Dense Flat Buffer-Backed Dispatch Tables (`DetTables nTok`)
------------------------------------------------------------------------------

||| Compiled Tier 0 LL(1) + Pratt flat dispatch tables backed by `Data.Buffer`.
public export
record DetTables (nTok : Nat) where
  constructor MkDetTables
  nStates             : Int
  nTokInt             : Int
  stride              : Int     -- nTok + 1 (column `nTok` is EOF)
  entryState          : Int
  usesLayout          : Bool
  totalBranches       : Int
  maxOrigBranch       : Int
  predictTable        : Buffer  -- nStates * stride Int16 cells (-1 = fail)
  ledTable            : Buffer  -- nStates * stride Int16 cells (-1 = no led)
  isPrattBuf          : Buffer  -- nStates Bits8 cells (1 = Pratt, 0 = LL(1))
  stateBranchBase     : Buffer  -- nStates Int32 cells (first global branch idx)
  branchStart         : Buffer  -- totalBranches Int32 cells (word offset into rhsSyms)
  branchTrailStart    : Buffer  -- totalBranches Int32 cells (-1 = none)
  ledLeftState        : Buffer  -- totalBranches Int32 cells (-1 = not led)
  stateAdmitsOrig     : Buffer  -- nStates * maxOrigBranch Bits8 cells
  stateOrigTrailStart : Buffer  -- nStates * maxOrigBranch Int32 cells (-1 = none)
  rhsSyms             : Buffer  -- packed flat Int32 bytecode instructions
  rhsWordCount        : Int
  wideMaskWords       : Int     -- wordCount nTok
  wideGuards          : Buffer  -- packed Bits64 words for nTok > 64 guards
  roleParseBuf        : Buffer  -- nTok Bits8 cells (1 = Parse, 0 = Skip)

------------------------------------------------------------------------------
-- Bytecode & Table Compilation (`buildDetTables`)
------------------------------------------------------------------------------

-- Helper mirroring `Analyze.idr` to classify Pratt leading self-calls.
detSplitLeadingSelf : Vect nSt (FlatRuleState nTok nSt) ->
                      (ownOrigRule : Nat) ->
                      List (FlatSym nTok nSt) ->
                      Maybe (StateId nSt, List (FlatSym nTok nSt))
detSplitLeadingSelf _ _ [] = Nothing
detSplitLeadingSelf sts ownOrig (sym :: rest) =
  case sym of
    SymTok _ => Nothing
    SymCall child =>
      if (index (finOf child) sts).origRule == ownOrig
        then Just (child, rest)
        else Nothing
    SymGuard _ _ => detSplitLeadingSelf sts ownOrig rest
    SymControl _ => detSplitLeadingSelf sts ownOrig rest

-- Compute FIRST(suffix) filtered by leading guards (for Pratt `led` dispatch).
record LedSeqInfo (nTok : Nat) where
  constructor MkLedSeqInfo
  lFirst  : BitMask nTok
  lNull   : Bool
  lForbid : BitMask nTok
  lReq    : Maybe (BitMask nTok)

combineLedReq : Maybe (BitMask nTok) -> BitMask nTok -> Maybe (BitMask nTok)
combineLedReq Nothing  m = Just m
combineLedReq (Just a) m = Just (intersect a m)

applyLedReq : Maybe (BitMask nTok) -> BitMask nTok -> BitMask nTok
applyLedReq Nothing  m = m
applyLedReq (Just r) m = intersect r m

scanLedSeq : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
             Bool -> List (FlatSym nTok nSt) -> LedSeqInfo nTok -> LedSeqInfo nTok
scanLedSeq _ _ _ [] acc = acc
scanLedSeq nVec fVec seenSym (sym :: rest) acc =
  case sym of
    SymTok tok =>
      MkLedSeqInfo (union acc.lFirst (singleton (finOf tok))) False acc.lForbid acc.lReq
    SymCall target =>
      let tFin = finOf target
          f'   = union acc.lFirst (index tFin fVec)
      in if index tFin nVec
           then scanLedSeq nVec fVec True rest (MkLedSeqInfo f' True acc.lForbid acc.lReq)
           else MkLedSeqInfo f' False acc.lForbid acc.lReq
    SymGuard False mask =>
      let lf' = if seenSym then acc.lForbid else union acc.lForbid mask
      in scanLedSeq nVec fVec seenSym rest (MkLedSeqInfo acc.lFirst acc.lNull lf' acc.lReq)
    SymGuard True mask =>
      let lr' = if seenSym then acc.lReq else combineLedReq acc.lReq mask
      in scanLedSeq nVec fVec seenSym rest (MkLedSeqInfo acc.lFirst acc.lNull acc.lForbid lr')
    SymControl _ =>
      scanLedSeq nVec fVec seenSym rest acc

ledSuffixFirst : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
                 List (FlatSym nTok nSt) -> BitMask nTok
ledSuffixFirst nVec fVec syms =
  let info = scanLedSeq nVec fVec False syms (MkLedSeqInfo emptyMask True emptyMask Nothing)
  in applyLedReq info.lReq (diff info.lFirst info.lForbid)

-- True iff a nullable branch contains no positive lookahead (`SymGuard True`)
-- that would reject EOF.
branchAllowsEof : List (FlatSym nTok nSt) -> Bool
branchAllowsEof [] = True
branchAllowsEof (sym :: rest) = case sym of
  SymTok _       => False
  SymCall _      => branchAllowsEof rest
  SymGuard True _  => False
  SymGuard False _ => branchAllowsEof rest
  SymControl _   => branchAllowsEof rest

isSyntacticFlatSym : FlatSym nTok nSt -> Bool
isSyntacticFlatSym (SymTok _)     = True
isSyntacticFlatSym (SymCall _)    = True
isSyntacticFlatSym (SymGuard _ _) = False
isSyntacticFlatSym (SymControl _) = False

-- Split a symbol list into `(upToLastSyntactic, trailingGuardsAndControls)`.
splitTrailingNonSyn : List (FlatSym nTok nSt) -> (List (FlatSym nTok nSt), List (FlatSym nTok nSt))
splitTrailingNonSyn syms =
  let rev = reverse syms
      (revTrail, revCore) = takeNonSyn rev []
  in (reverse revCore, revTrail)
  where
    takeNonSyn : List (FlatSym nTok nSt) -> List (FlatSym nTok nSt) ->
                 (List (FlatSym nTok nSt), List (FlatSym nTok nSt))
    takeNonSyn [] acc = (acc, [])
    takeNonSyn (s :: rs) acc =
      if isSyntacticFlatSym s
        then (acc, s :: rs)
        else takeNonSyn rs (s :: acc)

record BytecodeAcc (nTok : Nat) where
  constructor MkBytecodeAcc
  words    : SnocList Bits32
  wordCnt  : Int
  wideList : SnocList (BitMask nTok)
  wideCnt  : Int

pushWord : Bits32 -> BytecodeAcc nTok -> BytecodeAcc nTok
pushWord w acc = MkBytecodeAcc (acc.words :< w) (acc.wordCnt + 1) acc.wideList acc.wideCnt

pushI32 : Int32 -> BytecodeAcc nTok -> BytecodeAcc nTok
pushI32 x acc = pushWord (cast x) acc

pushIntAsWord : Int -> BytecodeAcc nTok -> BytecodeAcc nTok
pushIntAsWord x acc = pushWord (cast (the Int32 (cast x))) acc

pushWideMask : BitMask nTok -> BytecodeAcc nTok -> (Int, BytecodeAcc nTok)
pushWideMask m acc =
  (acc.wideCnt, MkBytecodeAcc acc.words acc.wordCnt (acc.wideList :< m) (acc.wideCnt + 1))

smallMaskWord : BitMask nTok -> Bits64
smallMaskWord (SmallMask w)  = w
smallMaskWord (BigMask ws)   = headOrZero ws

emitSymCode : {nTok : Nat} -> FlatSym nTok nSt -> BytecodeAcc nTok -> BytecodeAcc nTok
emitSymCode {nTok} sym acc =
  case sym of
    SymTok tok =>
      pushIntAsWord (intOf tok) (pushI32 OP_TOK acc)
    SymCall target =>
      pushIntAsWord (intOf target) (pushI32 OP_CALL acc)
    SymGuard pos mask =>
      if nTok <= 64
        then
          let w  = smallMaskWord mask
              lo : Bits32 = cast (prim__and_Bits64 w 0xffffffff)
              hi : Bits32 = cast (prim__and_Bits64 (prim__shr_Bits64 w 32) 0xffffffff)
              op = if pos then OP_REQUIRE_NEXT else OP_FORBID_NEXT
          in pushWord hi (pushWord lo (pushI32 op acc))
        else
          let (gIdx, acc1) = pushWideMask mask acc
              op = if pos then OP_REQUIRE_NEXT_WIDE else OP_FORBID_NEXT_WIDE
          in pushIntAsWord gIdx (pushI32 op acc1)
    SymControl op =>
      case op of
        Commit         => pushI32 OP_COMMIT acc
        Layout lop     => pushI32 (layoutOpToInt32 lop) (pushI32 OP_LAYOUT_CHECK acc)
        WithFlag _ _   => acc
        Label _        => acc
        Hide           => acc
        EmitSide _     => acc

emitSymsCode : {nTok : Nat} -> List (FlatSym nTok nSt) -> BytecodeAcc nTok -> BytecodeAcc nTok
emitSymsCode [] acc = acc
emitSymsCode (s :: ss) acc = emitSymsCode ss (emitSymCode s acc)

hasExecutableGuardOrLayout : List (FlatSym nTok nSt) -> Bool
hasExecutableGuardOrLayout [] = False
hasExecutableGuardOrLayout (s :: ss) = case s of
  SymTok _                => True
  SymCall _               => True
  SymGuard _ _            => True
  SymControl (Layout _)   => True
  SymControl Commit       => hasExecutableGuardOrLayout ss
  SymControl (WithFlag _ _) => hasExecutableGuardOrLayout ss
  SymControl (Label _)    => hasExecutableGuardOrLayout ss
  SymControl Hide         => hasExecutableGuardOrLayout ss
  SymControl (EmitSide _) => hasExecutableGuardOrLayout ss

public export
record CompiledBranchMeta where
  constructor MkCompiledBranchMeta
  stIdx      : Int
  localBrIdx : Int
  globalBr   : Int
  origRule   : Int
  origBranch : Int
  codeStart  : Int
  trailStart : Int
  ledLeftSt  : Int
  isLed      : Bool

||| Pure, IO-free compiled representation of Tier 0 LL(1) + Pratt dispatch
||| tables and bytecode, shared between native `Data.Buffer` (`buildDetTables`)
||| and the freestanding Wasm64 `TGC1` binary serializer (`Kernel.idr`).
public export
record PureDetProgram (nTok : Nat) where
  constructor MkPureDetProgram
  nStates        : Int
  nTokInt        : Int
  stride         : Int
  entryState     : Int
  usesLayout     : Bool
  totalBranches  : Int
  maxOrigBranch  : Int
  stateBases     : List (Int, Int)
  branchMetas    : List CompiledBranchMeta
  isPrattStates  : List Bool
  roleParseFlags : List Bool
  predictEntries : List (Int, Int)  -- (cellIdx = stIdx * stride + tokOrEof, localBrIdx)
  ledEntries     : List (Int, Int)  -- (cellIdx = stIdx * stride + tok, localBrIdx)
  rhsWords       : List Bits32
  wideMaskWords  : Int
  wideMasks      : List (BitMask nTok)

record CompileStateAcc (nTok : Nat) where
  constructor MkCompileStateAcc
  bc          : BytecodeAcc nTok
  nextGlobBr  : Int
  stateBases  : SnocList (Int, Int)
  branchMetas : SnocList CompiledBranchMeta

compileStateBranches : {nTok, nSt : Nat} ->
                       Vect nSt (FlatRuleState nTok nSt) ->
                       (stIdx : Int) ->
                       (ownOrig : Nat) ->
                       (isPratt : Bool) ->
                       List (FlatBranch nTok nSt) ->
                       CompileStateAcc nTok ->
                       CompileStateAcc nTok
compileStateBranches _ _ _ _ [] acc = acc
compileStateBranches sts stIdx ownOrig isPratt (br :: rest) acc =
  let gBr = acc.nextGlobBr
      oRule : Int = cast br.origRule
      oBr   : Int = cast br.origBranch
      locBr : Int = cast br.branchIdx
      (isLedBr, leftStId, bodySyms) =
        if isPratt
          then case detSplitLeadingSelf sts ownOrig br.rhs of
                 Just (childSt, suffix) => (True, intOf childSt, suffix)
                 Nothing                => (False, -1, br.rhs)
          else (False, -1, br.rhs)
      (coreSyms, trailSyms) = splitTrailingNonSyn bodySyms
      hasTrail = hasExecutableGuardOrLayout trailSyms
      codeStart = acc.bc.wordCnt
      bc1 = if isPratt
              then
                let b0 = emitSymsCode coreSyms acc.bc
                in pushIntAsWord oBr (pushIntAsWord oRule (pushI32 OP_REDUCE b0))
              else
                let b0 = emitSymsCode bodySyms acc.bc
                in pushIntAsWord oBr (pushIntAsWord oRule (pushI32 OP_REDUCE b0))
      (trailStart, bc2) =
        if hasTrail
          then
            let ts = bc1.wordCnt
                b1 = emitSymsCode trailSyms bc1
            in (ts, pushI32 OP_END b1)
          else (-1, bc1)
      meta = MkCompiledBranchMeta stIdx locBr gBr oRule oBr codeStart trailStart leftStId isLedBr
      acc1 = MkCompileStateAcc bc2 (gBr + 1) acc.stateBases (acc.branchMetas :< meta)
  in compileStateBranches sts stIdx ownOrig isPratt rest acc1

compileAllStates : {nTok : Nat} ->
                   (g : FlatGrammar nTok) ->
                   Vect g.nStates Bool ->
                   List (Fin g.nStates) ->
                   CompileStateAcc nTok ->
                   CompileStateAcc nTok
compileAllStates _ _ [] acc = acc
compileAllStates g prattVec (stFin :: rest) acc =
  let stRec = index stFin g.states
      stIdx = finToInt stFin
      isP   = index stFin prattVec
      acc0  = MkCompileStateAcc acc.bc acc.nextGlobBr (acc.stateBases :< (stIdx, acc.nextGlobBr)) acc.branchMetas
      acc1  = compileStateBranches g.states stIdx stRec.origRule isP stRec.branches acc0
  in compileAllStates g prattVec rest acc1

fillInt16Buf : HasIO io => Buffer -> Int -> Int16 -> io ()
fillInt16Buf buf count val = do
  _ <- forIntRange 0 count () $ \i, () => do
    setInt16 buf (prim__shl_Int i 1) val
    pure (Right {a = ()} ())
  pure ()

fillInt32Buf : HasIO io => Buffer -> Int -> Int32 -> io ()
fillInt32Buf buf count val = do
  _ <- forIntRange 0 count () $ \i, () => do
    setInt32 buf (prim__shl_Int i 2) val
    pure (Right {a = ()} ())
  pure ()

fillBits8Buf : HasIO io => Buffer -> Int -> Bits8 -> io ()
fillBits8Buf buf count val = do
  _ <- forIntRange 0 count () $ \i, () => do
    setBits8 buf i val
    pure (Right {a = ()} ())
  pure ()

writeWordsToBuf : HasIO io => Buffer -> List Bits32 -> io ()
writeWordsToBuf buf ws = do
  _ <- whileBinary 26 (the Int 0, ws) $ \(idx, cur) =>
    case cur of
      [] => pure (Left ())
      (w :: rest) => do
        setBits32 buf (prim__shl_Int idx 2) w
        pure (Right (idx + 1, rest))
  pure ()

writeWideGuardsToBuf : {nTok : Nat} -> HasIO io => Buffer -> Int -> List (BitMask nTok) -> io ()
writeWideGuardsToBuf {nTok} buf wordsPerMask masks = do
  _ <- whileBinary 24 (the Int 0, masks) $ \(gi, cur) =>
    case cur of
      [] => pure (Left ())
      (m :: rest) => do
        let ws = toList (toWords {n = nTok} m)
        _ <- whileBinary 16 (the Int 0, ws) $ \(wi, wcur) =>
          case wcur of
            [] => pure (Left ())
            (w :: wrest) => do
              setBits64 buf (prim__shl_Int (gi * wordsPerMask + wi) 3) w
              pure (Right (wi + 1, wrest))
        pure (Right (gi + 1, rest))
  pure ()

writePredictMask : {nTok : Nat} -> HasIO io =>
                   Buffer -> (rowOff : Int) -> (brIdx : Int16) -> BitMask nTok -> io ()
writePredictMask tbl rowOff brIdx mask =
  forEachSetBit mask $ \tFin =>
    setInt16 tbl (prim__shl_Int (rowOff + finToInt tFin) 1) brIdx

populateStatePredict : {nTok : Nat} -> HasIO io =>
                       (g : FlatGrammar nTok) ->
                       AnalysisResult nTok g.nStates ->
                       (stride : Int) ->
                       Buffer -> -- predictTable
                       Buffer -> -- ledTable
                       Buffer -> -- isPrattBuf
                       Fin g.nStates ->
                       io ()
populateStatePredict {nTok} g an stride predBuf ledBuf prattBuf stFin = do
  let stIdx = finToInt stFin
  let stRec = index stFin g.states
  let isP   = index stFin an.isPrattState
  let rowOff = stIdx * stride
  setBits8 prattBuf stIdx (if isP then 1 else 0)
  let brPreds = index stFin an.branchPredict
  let pairs = zip stRec.branches brPreds
  _ <- whileBinary 20 pairs $ \cur =>
    case cur of
      [] => pure (Left ())
      ((br, pMask) :: rest) => do
        let brI16 : Int16 = cast (the Int (cast br.branchIdx))
        if isP
          then case detSplitLeadingSelf g.states stRec.origRule br.rhs of
                 Nothing => do
                   writePredictMask predBuf rowOff brI16 pMask
                   when (br.isNullable && branchAllowsEof br.rhs) $
                     setInt16 predBuf (prim__shl_Int (rowOff + cast nTok) 1) brI16
                 Just (_, suffix) => do
                   let sFirst = ledSuffixFirst an.nullableState an.firstState suffix
                   writePredictMask ledBuf rowOff brI16 sFirst
          else do
            writePredictMask predBuf rowOff brI16 pMask
            when (br.isNullable && branchAllowsEof br.rhs) $
              setInt16 predBuf (prim__shl_Int (rowOff + cast nTok) 1) brI16
        pure (Right rest)
  pure ()

maxOrigBranchOf : Vect nSt (FlatRuleState nTok nSt) -> Int
maxOrigBranchOf sts =
  foldl (\m, st =>
          foldl (\m1, br => max m1 (cast br.origBranch + 1)) m st.branches)
        1
        sts

maxLocalBranchOf : Vect nSt (FlatRuleState nTok nSt) -> Int
maxLocalBranchOf sts =
  foldl (\m, st =>
          foldl (\m1, br => max m1 (cast br.branchIdx)) m st.branches)
        0
        sts

collectMaskEntries : {nTok : Nat} -> (rowOff : Int) -> (brIdx : Int) -> BitMask nTok ->
                     SnocList (Int, Int) -> SnocList (Int, Int)
collectMaskEntries rowOff brIdx mask acc =
  foldSetBits (\s, tFin => s :< (rowOff + finToInt tFin, brIdx)) acc mask

collectStatePredictPure : {nTok : Nat} ->
                          (g : FlatGrammar nTok) ->
                          AnalysisResult nTok g.nStates ->
                          (stride : Int) ->
                          List (Fin g.nStates) ->
                          SnocList (Int, Int) ->
                          SnocList (Int, Int) ->
                          (List (Int, Int), List (Int, Int))
collectStatePredictPure _ _ _ [] pAcc lAcc = (pAcc <>> [], lAcc <>> [])
collectStatePredictPure {nTok} g an stride (stFin :: rest) pAcc lAcc =
  let stIdx   = finToInt stFin
      stRec   = index stFin g.states
      isP     = index stFin an.isPrattState
      rowOff  = stIdx * stride
      pairs   = zip stRec.branches (index stFin an.branchPredict)
      (p1, l1) = goPairs isP stRec.origRule rowOff pairs pAcc lAcc
  in collectStatePredictPure g an stride rest p1 l1
  where
    goPairs : Bool -> Nat -> Int ->
              List (FlatBranch nTok g.nStates, BitMask nTok) ->
              SnocList (Int, Int) -> SnocList (Int, Int) ->
              (SnocList (Int, Int), SnocList (Int, Int))
    goPairs _ _ _ [] pa la = (pa, la)
    goPairs isP ownOrig rOff ((br, pMask) :: ps) pa la =
      let brInt : Int = cast br.branchIdx
      in if isP
           then case detSplitLeadingSelf g.states ownOrig br.rhs of
                  Nothing =>
                    let pa1 = collectMaskEntries rOff brInt pMask pa
                        pa2 = if br.isNullable && branchAllowsEof br.rhs
                                then pa1 :< (rOff + cast nTok, brInt)
                                else pa1
                    in goPairs isP ownOrig rOff ps pa2 la
                  Just (_, suffix) =>
                    let sFirst = ledSuffixFirst an.nullableState an.firstState suffix
                        la1    = collectMaskEntries rOff brInt sFirst la
                    in goPairs isP ownOrig rOff ps pa la1
           else
             let pa1 = collectMaskEntries rOff brInt pMask pa
                 pa2 = if br.isNullable && branchAllowsEof br.rhs
                         then pa1 :< (rOff + cast nTok, brInt)
                         else pa1
             in goPairs isP ownOrig rOff ps pa2 la

||| Pure, IO-free compilation of a certified deterministic `VerifiedGrammar`
||| into flat LL(1) + Pratt dispatch tables and bytecode.
export
compilePureDet : {nTok : Nat} -> VerifiedGrammar nTok -> Either DetBuildErr (PureDetProgram nTok)
compilePureDet {nTok} vg =
  withVerifiedGrammar vg $ \g, _, an, mCert =>
    case mCert of
      Nothing => Left NotDeterministic
      Just _ =>
        let nStInt     : Int = cast g.nStates
            nTokInt    : Int = cast nTok
            stride     : Int = nTokInt + 1
            maxLocal   : Int = maxLocalBranchOf g.states
            tableCells : Int = nStInt * stride
        in if nStInt <= 0 || maxLocal >= 32766 || tableCells > 16777216
             then Left TableTooLarge
             else
               let initAcc  = MkCompileStateAcc (MkBytecodeAcc [<] 0 [<] 0) 0 [<] [<]
                   stFins   = allFinsList g.nStates
                   compiled = compileAllStates g an.isPrattState stFins initAcc
                   totalBr  = max 1 compiled.nextGlobBr
                   maxOrig  = maxOrigBranchOf g.states
                   wWords   : Int = max 1 (cast (wordCount nTok))
                   (pEnt, lEnt) = collectStatePredictPure g an stride stFins [<] [<]
                   isPList  = map (\sf => index sf an.isPrattState) stFins
                   roleList = map (\tf => case g.roleOf tf of Parse => True; Skip => False) (allFinsList nTok)
               in Right (MkPureDetProgram
                    nStInt nTokInt stride (intOf g.entryState) g.usesLayout
                    totalBr maxOrig
                    (compiled.stateBases <>> [])
                    (compiled.branchMetas <>> [])
                    isPList roleList pEnt lEnt
                    (compiled.bc.words <>> [])
                    wWords (compiled.bc.wideList <>> []))

||| Compile a certified deterministic `VerifiedGrammar nTok` ONCE into flat
||| `Buffer`-backed LL(1)+Pratt dispatch tables.
export
buildDetTables : {nTok : Nat} -> HasIO io =>
                 VerifiedGrammar nTok -> io (Either DetBuildErr (DetTables nTok))
buildDetTables {nTok} vg =
  withVerifiedGrammar vg $ \g, _, an, mCert =>
    case mCert of
      Nothing => pure (Left NotDeterministic)
      Just _ => do
        let nStInt : Int = cast g.nStates
        let nTokInt : Int = cast nTok
        let stride : Int = nTokInt + 1
        let maxLocal : Int = maxLocalBranchOf g.states
        let tableCells : Int = nStInt * stride
        if nStInt <= 0 || maxLocal >= 32766 || tableCells > 16777216
          then pure (Left TableTooLarge)
          else do
            let initAcc = MkCompileStateAcc (MkBytecodeAcc [<] 0 [<] 0) 0 [<] [<]
            let compiled = compileAllStates g an.isPrattState (allFinsList g.nStates) initAcc
            let totalBr = max 1 compiled.nextGlobBr
            let maxOrig = maxOrigBranchOf g.states
            let rhsCnt  = max 1 compiled.bc.wordCnt
            let wWords : Int = max 1 (cast (wordCount nTok))
            let wideBufBytes = max 8 (prim__shl_Int (max 1 compiled.bc.wideCnt * wWords) 3)
            Just predBuf     <- newBuffer (prim__shl_Int tableCells 1)             | Nothing => pure (Left AllocFailed)
            Just ledBuf      <- newBuffer (prim__shl_Int tableCells 1)             | Nothing => pure (Left AllocFailed)
            Just prattBuf    <- newBuffer nStInt                                   | Nothing => pure (Left AllocFailed)
            Just stBaseBuf   <- newBuffer (prim__shl_Int nStInt 2)                 | Nothing => pure (Left AllocFailed)
            Just brStartBuf  <- newBuffer (prim__shl_Int totalBr 2)                | Nothing => pure (Left AllocFailed)
            Just brTrailBuf  <- newBuffer (prim__shl_Int totalBr 2)                | Nothing => pure (Left AllocFailed)
            Just ledLeftBuf  <- newBuffer (prim__shl_Int totalBr 2)                | Nothing => pure (Left AllocFailed)
            Just admitsBuf   <- newBuffer (nStInt * maxOrig)                       | Nothing => pure (Left AllocFailed)
            Just origTrBuf   <- newBuffer (prim__shl_Int (nStInt * maxOrig) 2)     | Nothing => pure (Left AllocFailed)
            Just rhsBuf      <- newBuffer (prim__shl_Int rhsCnt 2)                 | Nothing => pure (Left AllocFailed)
            Just wideBuf     <- newBuffer wideBufBytes                             | Nothing => pure (Left AllocFailed)
            Just roleBuf     <- newBuffer (max 1 nTokInt)                          | Nothing => pure (Left AllocFailed)
            fillInt16Buf predBuf tableCells (-1)
            fillInt16Buf ledBuf tableCells (-1)
            fillBits8Buf prattBuf nStInt 0
            fillInt32Buf stBaseBuf nStInt 0
            fillInt32Buf brStartBuf totalBr 0
            fillInt32Buf brTrailBuf totalBr (-1)
            fillInt32Buf ledLeftBuf totalBr (-1)
            fillBits8Buf admitsBuf (nStInt * maxOrig) 0
            fillInt32Buf origTrBuf (nStInt * maxOrig) (-1)
            writeWordsToBuf rhsBuf (compiled.bc.words <>> [])
            writeWideGuardsToBuf {nTok} wideBuf wWords (compiled.bc.wideList <>> [])
            -- Populate roleParseBuf
            _ <- whileBinary 20 (allFinsList nTok) $ \cur =>
              case cur of
                [] => pure (Left ())
                (tFin :: rest) => do
                  let flag : Bits8 = case g.roleOf tFin of
                                       Parse => 1
                                       Skip  => 0
                  setBits8 roleBuf (finToInt tFin) flag
                  pure (Right rest)
            -- Populate stateBranchBase
            _ <- whileBinary 20 (compiled.stateBases <>> []) $ \cur =>
              case cur of
                [] => pure (Left ())
                ((sIdx, base) :: rest) => do
                  setInt32 stBaseBuf (prim__shl_Int sIdx 2) (cast base)
                  pure (Right rest)
            -- Populate per-branch metadata & stateAdmitsOrig
            _ <- whileBinary 24 (compiled.branchMetas <>> []) $ \cur =>
              case cur of
                [] => pure (Left ())
                (m :: rest) => do
                  setInt32 brStartBuf (prim__shl_Int m.globalBr 2) (cast m.codeStart)
                  setInt32 brTrailBuf (prim__shl_Int m.globalBr 2) (cast m.trailStart)
                  setInt32 ledLeftBuf (prim__shl_Int m.globalBr 2) (cast m.ledLeftSt)
                  let cell = m.stIdx * maxOrig + m.origBranch
                  setBits8 admitsBuf cell 1
                  when (m.trailStart >= 0) $
                    setInt32 origTrBuf (prim__shl_Int cell 2) (cast m.trailStart)
                  pure (Right rest)
            -- Populate predictTable, ledTable, isPrattBuf
            _ <- whileBinary 20 (allFinsList g.nStates) $ \cur =>
              case cur of
                [] => pure (Left ())
                (stFin :: rest) => do
                  populateStatePredict g an stride predBuf ledBuf prattBuf stFin
                  pure (Right rest)
            pure (Right (MkDetTables
              nStInt nTokInt stride (intOf g.entryState) g.usesLayout
              totalBr maxOrig predBuf ledBuf prattBuf stBaseBuf
              brStartBuf brTrailBuf ledLeftBuf admitsBuf origTrBuf
              rhsBuf compiled.bc.wordCnt wWords wideBuf roleBuf))

------------------------------------------------------------------------------
-- Explicit Flat Int32 Buffer Call Stack (Zero Call-Stack Recursion!)
------------------------------------------------------------------------------

record DetStack where
  constructor MkDetStack
  dsSp  : Int
  dsCap : Int
  dsBuf : Buffer

newDetStack : HasIO io => Int -> io (Maybe DetStack)
newDetStack initCap = do
  let cap = if initCap < 64 then 64 else initCap
  Just buf <- newBuffer (cap * FRAME_BYTES)
    | Nothing => pure Nothing
  pure (Just (MkDetStack (-1) cap buf))

growDetStack : HasIO io => DetStack -> io DetStack
growDetStack st = do
  let newCap = if st.dsCap < 64 then 64 else st.dsCap + st.dsCap
  Just newBuf <- newBuffer (newCap * FRAME_BYTES)
    | Nothing => pure st
  let usedFrames = st.dsSp + 1
  when (usedFrames > 0) (copyBufBytes st.dsBuf 0 (usedFrames * FRAME_BYTES) newBuf 0)
  pure (MkDetStack st.dsSp newCap newBuf)

pushDetFrame : HasIO io => DetStack ->
               (kind : Int32) -> (pc : Int) -> (stId : Int) ->
               (startPos : Int) -> (globalBr : Int) -> (savedLayout : Int) ->
               io DetStack
pushDetFrame ds0 kind pc stId startPos globalBr savedLayout = do
  let nextSp = ds0.dsSp + 1
  ds <- if nextSp >= ds0.dsCap then growDetStack ds0 else pure ds0
  let off = nextSp * FRAME_BYTES
  setInt32 ds.dsBuf off        kind
  setInt32 ds.dsBuf (off + 4)  (cast pc)
  setInt32 ds.dsBuf (off + 8)  (cast stId)
  setInt32 ds.dsBuf (off + 12) (cast startPos)
  setInt32 ds.dsBuf (off + 16) (cast globalBr)
  setInt32 ds.dsBuf (off + 20) (cast savedLayout)
  pure (MkDetStack nextSp ds.dsCap ds.dsBuf)

------------------------------------------------------------------------------
-- Cold-Path Exact Error & Expected Token Set Construction (Zero Happy-Path Cost)
------------------------------------------------------------------------------

intToTokId : {nTok : Nat} -> Int -> Maybe (TokId nTok)
intToTokId {nTok} i =
  if i < 0 then Nothing
  else case natToFin (cast i) nTok of
         Just f  => Just (MkTokId f)
         Nothing => Nothing

foundTokAt : {nTok : Nat} -> HasIO io => TokenTape -> Int -> io (Maybe (TokId nTok))
foundTokAt tape pos =
  if pos < 0 || pos >= tape.count
    then pure Nothing
    else do
      tag <- tapeTag tape pos
      pure (intToTokId (cast tag))

makeSyntaxError : {nTok : Nat} -> HasIO io =>
                  TokenTape -> Int -> List (TokId nTok) -> io (ParseError (TokId nTok))
makeSyntaxError tape pos expected =
  if pos >= tape.count
    then pure (UnexpectedEof (sourceLen tape.src) expected)
    else do
      off <- tapeOff tape pos
      mFound <- foundTokAt tape pos
      pure (UnexpectedTok off mFound expected)

expectedFromPredictRow : {nTok : Nat} -> HasIO io =>
                         DetTables nTok -> Int -> io (List (TokId nTok))
expectedFromPredictRow tbl stId = do
  let rowOff = stId * tbl.stride
  res <- forIntRange 0 tbl.nTokInt (the (SnocList (TokId nTok)) [<]) $ \t, snoc => do
    cell <- getInt16 tbl.predictTable (prim__shl_Int (rowOff + t) 1)
    if cell >= 0
      then case intToTokId t of
             Just tid => pure (Right {a = ()} (snoc :< tid))
             Nothing  => pure (Right {a = ()} snoc)
      else pure (Right {a = ()} snoc)
  case res of
    Left ()    => pure []
    Right snoc => pure (snoc <>> [])

getI32AsInt : HasIO io => Buffer -> Int -> io Int
getI32AsInt buf off = cast <$> getInt32 buf off

getI16AsInt : HasIO io => Buffer -> Int -> io Int
getI16AsInt buf off = cast <$> getInt16 buf off

checkStateAdmits : HasIO io => DetTables nTok -> Int -> Int -> io Bool
checkStateAdmits tbl stId origBr =
  if stId >= 0 && origBr >= 0 && origBr < tbl.maxOrigBranch
    then do
      b <- getBits8 tbl.stateAdmitsOrig (stId * tbl.maxOrigBranch + origBr)
      pure (b /= 0)
    else pure False

expectedFromPrattLed : {nTok : Nat} -> HasIO io =>
                       DetTables nTok -> Int -> Int -> io (List (TokId nTok))
expectedFromPrattLed tbl stId lastOrigBr = do
  let rowOff = stId * tbl.stride
  base <- getI32AsInt tbl.stateBranchBase (prim__shl_Int stId 2)
  res <- forIntRange 0 tbl.nTokInt (the (SnocList (TokId nTok)) [<]) $ \t, snoc => do
    ledLoc <- getI16AsInt tbl.ledTable (prim__shl_Int (rowOff + t) 1)
    if ledLoc >= 0
      then do
        let gBr = base + ledLoc
        leftSt <- getI32AsInt tbl.ledLeftState (prim__shl_Int gBr 2)
        adm <- checkStateAdmits tbl leftSt lastOrigBr
        if adm
          then case intToTokId t of
                 Just tid => pure (Right {a = ()} (snoc :< tid))
                 Nothing  => pure (Right {a = ()} snoc)
          else pure (Right {a = ()} snoc)
      else pure (Right {a = ()} snoc)
  case res of
    Left ()    => pure []
    Right snoc => pure (snoc <>> [])

expectedFromSmallMask : {nTok : Nat} -> HasIO io =>
                        DetTables nTok -> Bits32 -> Bits32 -> Bool -> io (List (TokId nTok))
expectedFromSmallMask tbl lo hi isPositive = do
  res <- forIntRange 0 tbl.nTokInt (the (SnocList (TokId nTok)) [<]) $ \t, snoc => do
    isParse <- getBits8 tbl.roleParseBuf t
    if isParse == 0
      then pure (Right {a = ()} snoc)
      else do
        let inMask = if t < 32
                       then (lo .&. prim__shl_Bits32 1 (cast t)) /= 0
                       else if t < 64
                         then (hi .&. prim__shl_Bits32 1 (cast (t - 32))) /= 0
                         else False
        let ok = if isPositive then inMask else not inMask
        if ok
          then case intToTokId t of
                 Just tid => pure (Right {a = ()} (snoc :< tid))
                 Nothing  => pure (Right {a = ()} snoc)
          else pure (Right {a = ()} snoc)
  case res of
    Left ()    => pure []
    Right snoc => pure (snoc <>> [])

testWideGuardBit : HasIO io => DetTables nTok -> Int -> Int -> io Bool
testWideGuardBit tbl guardIdx tok =
  if tok < 0 || tok >= tbl.nTokInt
    then pure False
    else do
      let wi = prim__shr_Int tok 6
      let bi : Bits64 = cast (prim__and_Int tok 63)
      w <- getBits64 tbl.wideGuards (prim__shl_Int (guardIdx * tbl.wideMaskWords + wi) 3)
      pure (prim__and_Bits64 w (prim__shl_Bits64 1 bi) /= 0)

expectedFromWideMask : {nTok : Nat} -> HasIO io =>
                       DetTables nTok -> Int -> Bool -> io (List (TokId nTok))
expectedFromWideMask tbl guardIdx isPositive = do
  res <- forIntRange 0 tbl.nTokInt (the (SnocList (TokId nTok)) [<]) $ \t, snoc => do
    isParse <- getBits8 tbl.roleParseBuf t
    if isParse == 0
      then pure (Right {a = ()} snoc)
      else do
        inMask <- testWideGuardBit tbl guardIdx t
        let ok = if isPositive then inMask else not inMask
        if ok
          then case intToTokId t of
                 Just tid => pure (Right {a = ()} (snoc :< tid))
                 Nothing  => pure (Right {a = ()} snoc)
          else pure (Right {a = ()} snoc)
  case res of
    Left ()    => pure []
    Right snoc => pure (snoc <>> [])

------------------------------------------------------------------------------
-- Layout Column Check Helper (Shared Semantics with Gll)
------------------------------------------------------------------------------

||| Evaluate one `LayoutOp` at token index `pos` with active layout column
||| `activeCol` (`-1` = none). Returns `Right newCol` or `Left (expectedCol, actualCol)`.
export
evalLayoutStep : HasIO io =>
                 TokenTape -> (pos : Int) -> (activeCol : Int) -> LayoutOp ->
                 io (Either (Int, Int) Int)
evalLayoutStep tape pos activeCol op = do
  let atEof = pos >= tape.count
  curCol <- if atEof then pure 0 else tapeStartCol tape pos
  case op of
    Block =>
      if atEof || activeCol < 0 || curCol >= activeCol
        then pure (Right curCol)
        else pure (Left (activeCol, curCol))
    BlockAfter =>
      if atEof || activeCol < 0 || curCol > activeCol
        then pure (Right curCol)
        else pure (Left (activeCol + 1, curCol))
    NonEmptyBlock =>
      if not atEof && (activeCol < 0 || curCol >= activeCol)
        then pure (Right curCol)
        else pure (Left (if activeCol < 0 then 0 else activeCol, curCol))
    NonEmptyBlockAfter =>
      if not atEof && (activeCol < 0 || curCol > activeCol)
        then pure (Right curCol)
        else pure (Left (if activeCol < 0 then 1 else activeCol + 1, curCol))
    CheckAtEnd =>
      if atEof || activeCol < 0 || curCol < activeCol
        then pure (Right activeCol)
        else pure (Left (activeCol, curCol))
    CheckContinue =>
      if not atEof && (activeCol < 0 || curCol == activeCol)
        then pure (Right activeCol)
        else pure (Left (activeCol, curCol))
    MustContinue =>
      if not atEof && (activeCol < 0 || curCol > activeCol)
        then pure (Right activeCol)
        else pure (Left (activeCol + 1, curCol))

------------------------------------------------------------------------------
-- Trailing Guard Sequence Runner (for Pratt Right-Boundary Guards)
------------------------------------------------------------------------------

runTrailingGuards : {nTok : Nat} -> HasIO io =>
                    DetTables nTok -> TokenTape -> Int -> Int -> Int -> Int ->
                    io (Either (ParseError (TokId nTok)) Int)
runTrailingGuards tbl tape pos la initLayout startPc =
  if startPc < 0
    then pure (Right initLayout)
    else do
      res <- whileBinary 16 (startPc, initLayout) $ \(pc, lCol) => do
        op <- getInt32 tbl.rhsSyms (prim__shl_Int pc 2)
        if op == OP_END
          then pure (Left (Right lCol))
          else if op == OP_COMMIT
            then pure (Right (pc + 1, lCol))
          else if op == OP_FORBID_NEXT
            then do
              lo <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              hi <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 2) 2)
              let hit = if la >= tbl.nTokInt then False
                        else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                        else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                        else False
              if hit
                then do
                  ex <- expectedFromSmallMask tbl lo hi False
                  err <- makeSyntaxError tape pos ex
                  pure (Left (Left err))
                else pure (Right (pc + 3, lCol))
          else if op == OP_REQUIRE_NEXT
            then do
              lo <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              hi <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 2) 2)
              let hit = if la >= tbl.nTokInt then False
                        else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                        else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                        else False
              if hit
                then pure (Right (pc + 3, lCol))
                else do
                  ex <- expectedFromSmallMask tbl lo hi True
                  err <- makeSyntaxError tape pos ex
                  pure (Left (Left err))
          else if op == OP_FORBID_NEXT_WIDE
            then do
              gIdx <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              hit <- if la >= tbl.nTokInt then pure False else testWideGuardBit tbl gIdx la
              if hit
                then do
                  ex <- expectedFromWideMask tbl gIdx False
                  err <- makeSyntaxError tape pos ex
                  pure (Left (Left err))
                else pure (Right (pc + 2, lCol))
          else if op == OP_REQUIRE_NEXT_WIDE
            then do
              gIdx <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              hit <- if la >= tbl.nTokInt then pure False else testWideGuardBit tbl gIdx la
              if hit
                then pure (Right (pc + 2, lCol))
                else do
                  ex <- expectedFromWideMask tbl gIdx True
                  err <- makeSyntaxError tape pos ex
                  pure (Left (Left err))
          else if op == OP_LAYOUT_CHECK
            then do
              lCode <- getInt32 tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              r <- evalLayoutStep tape pos lCol (int32ToLayoutOp lCode)
              case r of
                Right lCol1 => pure (Right (pc + 2, lCol1))
                Left (expC, actC) => do
                  off <- if pos < tape.count then tapeOff tape pos else pure (sourceLen tape.src)
                  pure (Left (Left (InvalidIndent off expC actC)))
          else pure (Left (Right lCol))
      case res of
        Left out       => pure out
        Right (_, col) => pure (Right col)

------------------------------------------------------------------------------
-- Core Iterative Flat-Table LL(1) + Pratt VM Loop
------------------------------------------------------------------------------

record VmState (acc : Type) where
  constructor MkVmState
  vmStack       : DetStack
  vmPos         : Int
  vmLayoutCol   : Int
  vmLastPrattP  : Int
  vmLastPrattSt : Int
  vmLastPrattBr : Int
  vmAcc         : acc

peekLa : HasIO io => DetTables nTok -> TokenTape -> Int -> io Int
peekLa tbl tape pos =
  if pos < tape.count
    then do
      tag <- tapeTag tape pos
      let ti : Int = cast tag
      pure (if ti >= 0 && ti < tbl.nTokInt then ti else tbl.nTokInt)
    else pure tbl.nTokInt

callStateDet : {nTok : Nat} -> HasIO io =>
               DetTables nTok -> TokenTape -> DetStack ->
               (targetSt : Int) -> (pos : Int) -> (la : Int) -> (layoutCol : Int) ->
               io (Either (ParseError (TokId nTok)) DetStack)
callStateDet tbl tape stack targetSt pos la layoutCol = do
  let cellOff = prim__shl_Int (targetSt * tbl.stride + la) 1
  brLoc <- getI16AsInt tbl.predictTable cellOff
  if brLoc < 0
    then do
      ex <- expectedFromPredictRow tbl targetSt
      err <- makeSyntaxError tape pos ex
      pure (Left err)
    else do
      base <- getI32AsInt tbl.stateBranchBase (prim__shl_Int targetSt 2)
      let gBr = base + brLoc
      pc0 <- getI32AsInt tbl.branchStart (prim__shl_Int gBr 2)
      isP <- getBits8 tbl.isPrattBuf targetSt
      let fKind = if isP /= 0 then FRAME_PRATT_NUD else FRAME_LL1
      stack1 <- pushDetFrame stack fKind pc0 targetSt pos gBr layoutCol
      pure (Right stack1)

runDetCore : {nTok : Nat} -> HasIO io =>
             (emitEvents : Bool) ->
             DetTables nTok ->
             TokenTape ->
             (init : acc) ->
             (step : acc -> TapeEvent -> io (Either err acc)) ->
             io (Either (Either (ParseError (TokId nTok)) err) acc)
runDetCore emitEvents tbl tape init step = do
  Just ds0 <- newDetStack 256
    | Nothing => pure (Left (Left (CustomDiag 0 1)))
  la0 <- peekLa tbl tape 0
  Right ds1 <- callStateDet tbl tape ds0 tbl.entryState 0 la0 (-1)
    | Left err => pure (Left (Left err))
  let st0 = MkVmState ds1 0 (-1) (-1) (-1) (-1) init
  let maxLen = sourceLen tape.src
  res <- whileBinary 29 st0 $ \st => do
    let sp = st.vmStack.dsSp
    if sp < 0
      then
        if st.vmPos >= tape.count
          then pure (Left (Right st.vmAcc))
          else do
            ex <- if st.vmLastPrattP == st.vmPos && st.vmLastPrattSt >= 0
                    then expectedFromPrattLed tbl st.vmLastPrattSt st.vmLastPrattBr
                    else pure []
            err <- makeSyntaxError tape st.vmPos ex
            pure (Left (Left (Left err)))
      else do
        let fOff = sp * FRAME_BYTES
        let buf  = st.vmStack.dsBuf
        pc <- getI32AsInt buf (fOff + 4)
        op <- getInt32 tbl.rhsSyms (prim__shl_Int pc 2)
        if op == OP_TOK
          then do
            wantTok <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
            la <- peekLa tbl tape st.vmPos
            if la == wantTok && st.vmPos < tape.count
              then do
                setInt32 buf (fOff + 4) (cast (pc + 2))
                if emitEvents
                  then do
                    aux <- tapeAux tape st.vmPos
                    sOff <- tapeOff tape st.vmPos
                    eOff <- tapeEndOff tape st.vmPos
                    let s1 = clampInt 0 maxLen sOff
                    let e1 = clampInt s1 maxLen eOff
                    r <- step st.vmAcc (TapeTok (cast wantTok) aux (cast s1) (cast e1))
                    case r of
                      Left e     => pure (Left (Left (Right e)))
                      Right acc1 => pure (Right ({ vmPos := st.vmPos + 1, vmAcc := acc1 } st))
                  else pure (Right ({ vmPos := st.vmPos + 1 } st))
              else do
                let ex = case intToTokId wantTok of
                           Just tid => [tid]
                           Nothing  => []
                err <- makeSyntaxError tape st.vmPos ex
                pure (Left (Left (Left err)))
          else if op == OP_CALL
            then do
              targetSt <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              setInt32 buf (fOff + 4) (cast (pc + 2))
              la <- peekLa tbl tape st.vmPos
              r <- callStateDet tbl tape st.vmStack targetSt st.vmPos la st.vmLayoutCol
              case r of
                Left err     => pure (Left (Left (Left err)))
                Right stack1 => pure (Right ({ vmStack := stack1 } st))
          else if op == OP_REDUCE
            then do
              origRule <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              origBr   <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 2) 2)
              fKind    <- getInt32 buf fOff
              fState   <- getI32AsInt buf (fOff + 8)
              fStartP  <- getI32AsInt buf (fOff + 12)
              fGlobBr  <- getI32AsInt buf (fOff + 16)
              fSavedL  <- getI32AsInt buf (fOff + 20)
              if fKind == FRAME_LL1
                then do
                  let stack1 = MkDetStack (sp - 1) st.vmStack.dsCap buf
                  if emitEvents
                    then do
                      (sb, eb) <- spanBytesOf tape fStartP st.vmPos
                      r <- step st.vmAcc (TapeReduce (cast origRule) (cast origBr) sb eb)
                      case r of
                        Left e     => pure (Left (Left (Right e)))
                        Right acc1 => pure (Right ({ vmStack := stack1, vmLayoutCol := fSavedL, vmAcc := acc1 } st))
                    else pure (Right ({ vmStack := stack1, vmLayoutCol := fSavedL } st))
                else do
                  -- Pratt state: check if a `led` operator continues this expression.
                  la <- peekLa tbl tape st.vmPos
                  ledLoc <- getI16AsInt tbl.ledTable (prim__shl_Int (fState * tbl.stride + la) 1)
                  continueLed <- if ledLoc < 0
                    then pure (the (Maybe (Int, Int)) Nothing)
                    else do
                      base <- getI32AsInt tbl.stateBranchBase (prim__shl_Int fState 2)
                      let ledGBr = base + ledLoc
                      leftSt <- getI32AsInt tbl.ledLeftState (prim__shl_Int ledGBr 2)
                      adm <- checkStateAdmits tbl leftSt origBr
                      if adm
                        then pure (Just (ledGBr, leftSt))
                        else pure Nothing
                  case continueLed of
                    Just (ledGBr, leftSt) => do
                      leftTrPc <- getI32AsInt tbl.stateOrigTrailStart
                                           (prim__shl_Int (leftSt * tbl.maxOrigBranch + origBr) 2)
                      tgRes <- runTrailingGuards tbl tape st.vmPos la st.vmLayoutCol leftTrPc
                      case tgRes of
                        Left err => pure (Left (Left (Left err)))
                        Right lCol1 => do
                          nextPc <- getI32AsInt tbl.branchStart (prim__shl_Int ledGBr 2)
                          setInt32 buf fOff        FRAME_PRATT_LED
                          setInt32 buf (fOff + 4)  (cast nextPc)
                          setInt32 buf (fOff + 16) (cast ledGBr)
                          if emitEvents
                            then do
                              (sb, eb) <- spanBytesOf tape fStartP st.vmPos
                              r <- step st.vmAcc (TapeReduce (cast origRule) (cast origBr) sb eb)
                              case r of
                                Left e     => pure (Left (Left (Right e)))
                                Right acc1 => pure (Right ({ vmLayoutCol := lCol1, vmAcc := acc1 } st))
                            else pure (Right ({ vmLayoutCol := lCol1 } st))
                    Nothing => do
                      trailPc <- getI32AsInt tbl.branchTrailStart (prim__shl_Int fGlobBr 2)
                      tgRes <- runTrailingGuards tbl tape st.vmPos la st.vmLayoutCol trailPc
                      case tgRes of
                        Left err => pure (Left (Left (Left err)))
                        Right _ => do
                          let stack1 = MkDetStack (sp - 1) st.vmStack.dsCap buf
                          let upd = { vmStack := stack1
                                    , vmLayoutCol := fSavedL
                                    , vmLastPrattP := st.vmPos
                                    , vmLastPrattSt := fState
                                    , vmLastPrattBr := origBr
                                    } st
                          if emitEvents
                            then do
                              (sb, eb) <- spanBytesOf tape fStartP st.vmPos
                              r <- step st.vmAcc (TapeReduce (cast origRule) (cast origBr) sb eb)
                              case r of
                                Left e     => pure (Left (Left (Right e)))
                                Right acc1 => pure (Right ({ vmAcc := acc1 } upd))
                            else pure (Right upd)
          else if op == OP_FORBID_NEXT
            then do
              lo <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              hi <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 2) 2)
              la <- peekLa tbl tape st.vmPos
              let hit = if la >= tbl.nTokInt then False
                        else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                        else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                        else False
              if hit
                then do
                  ex <- expectedFromSmallMask tbl lo hi False
                  err <- makeSyntaxError tape st.vmPos ex
                  pure (Left (Left (Left err)))
                else do
                  setInt32 buf (fOff + 4) (cast (pc + 3))
                  pure (Right st)
          else if op == OP_REQUIRE_NEXT
            then do
              lo <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              hi <- getBits32 tbl.rhsSyms (prim__shl_Int (pc + 2) 2)
              la <- peekLa tbl tape st.vmPos
              let hit = if la >= tbl.nTokInt then False
                        else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                        else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                        else False
              if hit
                then do
                  setInt32 buf (fOff + 4) (cast (pc + 3))
                  pure (Right st)
                else do
                  ex <- expectedFromSmallMask tbl lo hi True
                  err <- makeSyntaxError tape st.vmPos ex
                  pure (Left (Left (Left err)))
          else if op == OP_FORBID_NEXT_WIDE
            then do
              gIdx <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              la <- peekLa tbl tape st.vmPos
              hit <- if la >= tbl.nTokInt then pure False else testWideGuardBit tbl gIdx la
              if hit
                then do
                  ex <- expectedFromWideMask tbl gIdx False
                  err <- makeSyntaxError tape st.vmPos ex
                  pure (Left (Left (Left err)))
                else do
                  setInt32 buf (fOff + 4) (cast (pc + 2))
                  pure (Right st)
          else if op == OP_REQUIRE_NEXT_WIDE
            then do
              gIdx <- getI32AsInt tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              la <- peekLa tbl tape st.vmPos
              hit <- if la >= tbl.nTokInt then pure False else testWideGuardBit tbl gIdx la
              if hit
                then do
                  setInt32 buf (fOff + 4) (cast (pc + 2))
                  pure (Right st)
                else do
                  ex <- expectedFromWideMask tbl gIdx True
                  err <- makeSyntaxError tape st.vmPos ex
                  pure (Left (Left (Left err)))
          else if op == OP_LAYOUT_CHECK
            then do
              lCode <- getInt32 tbl.rhsSyms (prim__shl_Int (pc + 1) 2)
              r <- evalLayoutStep tape st.vmPos st.vmLayoutCol (int32ToLayoutOp lCode)
              case r of
                Right lCol1 => do
                  setInt32 buf (fOff + 4) (cast (pc + 2))
                  pure (Right ({ vmLayoutCol := lCol1 } st))
                Left (expC, actC) => do
                  off <- if st.vmPos < tape.count then tapeOff tape st.vmPos else pure (sourceLen tape.src)
                  pure (Left (Left (Left (InvalidIndent off expC actC))))
          else if op == OP_COMMIT
            then do
              setInt32 buf (fOff + 4) (cast (pc + 1))
              pure (Right st)
          else do
            err <- makeSyntaxError tape st.vmPos []
            pure (Left (Left (Left err)))
  case res of
    Left done => pure done
    Right stF => pure (Left (Left (CustomDiag (sourceLen tape.src) 2)))

------------------------------------------------------------------------------
-- Public Tier 0 Entry Points
------------------------------------------------------------------------------

||| Zero-event-allocation Tier 0 deterministic recognizer over SoA `TokenTape`.
export
recognizeDet : {nTok : Nat} -> HasIO io =>
               DetTables nTok -> TokenTape -> io (Either (ParseError (TokId nTok)) ())
recognizeDet tbl tape = do
  res <- runDetCore False tbl tape () (\(), _ => pure (Right {a = ()} ()))
  case res of
    Left (Left err) => pure (Left err)
    Left (Right ()) => pure (Right ())
    Right ()        => pure (Right ())

||| Zero-intermediate-list Tier 0 deterministic post-order event fold.
export
foldDet : {nTok : Nat} -> HasIO io =>
          DetTables nTok -> TokenTape ->
          (init : acc) ->
          (step : acc -> TapeEvent -> io (Either err acc)) ->
          io (Either (Either (ParseError (TokId nTok)) err) acc)
foldDet tbl tape init step = runDetCore True tbl tape init step

||| Parse `TokenTape` with Tier 0 flat-table VM, returning post-order `TapeEvent`s.
export
parseDetEvents : {nTok : Nat} -> HasIO io =>
                 DetTables nTok -> TokenTape -> io (Either (ParseError (TokId nTok)) (List TapeEvent))
parseDetEvents tbl tape = do
  res <- runDetCore True tbl tape (the (SnocList TapeEvent) [<]) $ \snoc, ev =>
    pure (Right {a = ()} (snoc :< ev))
  case res of
    Left (Left err) => pure (Left err)
    Left (Right ()) => pure (Right [])
    Right snoc      => pure (Right (snoc <>> []))

||| Single-pass Tier 0 parse emitting a verified, ready-to-cross 48-byte-header
||| `"HDT1"` binary buffer (`(buf, byteLen)`) with ZERO intermediate event list.
export
parseDetHdt1 : {nTok : Nat} -> HasIO io =>
               DetTables nTok -> Sha256Digest -> TokenTape ->
               io (Either (ParseError (TokId nTok)) (Buffer, Int))
parseDetHdt1 tbl sha tape = do
  let initCap = max 32 (tape.count + tape.count)
  Just w0 <- newHdt1EventWriter initCap
    | Nothing => pure (Left (CustomDiag 0 1))
  res <- runDetCore True tbl tape w0 $ \w, ev => pushHdt1Event w ev
  case res of
    Left (Left err) => pure (Left err)
    Left (Right _)  => pure (Left (CustomDiag 0 1))
    Right finalW => do
      enc <- finalizeHdt1Writer sha tape.src finalW
      case enc of
        Left _     => pure (Left (CustomDiag 0 1))
        Right pair => pure (Right pair)
