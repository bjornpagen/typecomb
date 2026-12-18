-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total AOT stager and unboxed direct-style / CPS Idris 2 code generator.
|||
||| Emits standalone, `%default total`, zero-`AllocCaf`, zero-`Nat`-hot-loop
||| Idris 2 source modules from `(VerifiedGrammar nTok, CompiledDfa nTok)` across
||| three baking modes:
|||   1. `ModeStaticTables` (`bakeStaticTables`): pure O(1) `.rodata` `case`-table
|||      lookup functions (zero `AllocCaf`, Wasm64 `--library` safe) plus a
|||      one-shot `initBakedTables` `Buffer` materializer for native hosts.
|||   2. `ModeTier0AFused` (`flap` mode): fused pull-lex direct codegen with
|||      inline 8-byte SWAR trivia/range/string/ident loops, 1-byte lead-byte
|||      `case` jump tables, single-word `ConstLiteral` comparisons, direct
|||      first-order LL(1) + tail-recursive `FoldMany` + Pratt `led` loops, and
|||      zero heap boxing (`ActionRecognize`, `ActionHdt1`, `ActionCustom`).
|||   3. `ModeTier0BTape` (Idris 2 dogfood mode): direct first-order parser over
|||      flat SoA `TokenTape` `Buffer`s / `Linear.Packed` with sentinel
|||      `TOK_END_INPUT = 255`, direct `case tag of` dispatch, single unboxed
|||      `indentCol : Int` register for `LayoutOp`, and unboxed `savedPos : Int`.
module Typecomb.Compile.Bake

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.String
import Data.Vect
import Typecomb.Compile.Analyze
import Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn
import Typecomb.Hadal.Tape
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx

%default total

------------------------------------------------------------------------------
-- Public Baking Configuration & Closed Error Sum
------------------------------------------------------------------------------

||| Target runtime representation for baked Idris 2 modules.
public export
data BakeTarget
  = TargetBufferIO
  | TargetPureString
  | TargetWasmPacked

public export
Eq BakeTarget where
  TargetBufferIO == other = case other of
    TargetBufferIO   => True
    TargetPureString => False
    TargetWasmPacked => False
  TargetPureString == other = case other of
    TargetPureString => True
    TargetBufferIO   => False
    TargetWasmPacked => False
  TargetWasmPacked == other = case other of
    TargetWasmPacked => True
    TargetBufferIO   => False
    TargetPureString => False

public export
Show BakeTarget where
  show TargetBufferIO   = "TargetBufferIO"
  show TargetPureString = "TargetPureString"
  show TargetWasmPacked = "TargetWasmPacked"

||| Code generation mode.
public export
data BakeMode
  = ModeStaticTables
  | ModeTier0AFused
  | ModeTier0BTape

public export
Eq BakeMode where
  ModeStaticTables == other = case other of
    ModeStaticTables => True
    ModeTier0AFused  => False
    ModeTier0BTape   => False
  ModeTier0AFused == other = case other of
    ModeTier0AFused  => True
    ModeStaticTables => False
    ModeTier0BTape   => False
  ModeTier0BTape == other = case other of
    ModeTier0BTape   => True
    ModeStaticTables => False
    ModeTier0AFused  => False

public export
Show BakeMode where
  show ModeStaticTables = "ModeStaticTables"
  show ModeTier0AFused  = "ModeTier0AFused"
  show ModeTier0BTape   = "ModeTier0BTape"

||| Specification for fusing user semantic actions directly into baked parsers.
public export
record CustomActionSpec where
  constructor MkCustomActionSpec
  imports      : List String
  resultTy     : String
  stateTy      : Nat -> String
  tokExpr      : Nat -> String
  branchAction : Nat -> Nat -> String
  extraDecls   : String

||| Output/action strategy emitted by `ModeTier0AFused` and `ModeTier0BTape`.
public export
data BakeAction
  = ActionRecognize
  | ActionHdt1
  | ActionCustom CustomActionSpec

||| Complete configuration passed to `bakeModule`.
public export
record BakeOptions where
  constructor MkBakeOptions
  moduleName    : String
  target        : BakeTarget
  mode          : BakeMode
  action        : BakeAction
  emitLarkConst : Maybe (String, String, Sha256Digest)

||| Closed fail-closed error sum for AOT code generation.
public export
data BakeErr
  = ErrNotDeterministicForTier0
  | ErrEmptyDfa
  | ErrInvalidModuleName

public export
Eq BakeErr where
  ErrNotDeterministicForTier0 == other = case other of
    ErrNotDeterministicForTier0 => True
    ErrEmptyDfa                 => False
    ErrInvalidModuleName        => False
  ErrEmptyDfa == other = case other of
    ErrEmptyDfa                 => True
    ErrNotDeterministicForTier0 => False
    ErrInvalidModuleName        => False
  ErrInvalidModuleName == other = case other of
    ErrInvalidModuleName        => True
    ErrNotDeterministicForTier0 => False
    ErrEmptyDfa                 => False

public export
Show BakeErr where
  show ErrNotDeterministicForTier0 = "ErrNotDeterministicForTier0"
  show ErrEmptyDfa                 = "ErrEmptyDfa"
  show ErrInvalidModuleName        = "ErrInvalidModuleName"

------------------------------------------------------------------------------
-- Pure Data Code Builder (`CodeBuf` = `SnocList String`, Zero Closures)
------------------------------------------------------------------------------

CodeBuf : Type
CodeBuf = SnocList String

emptyCode : CodeBuf
emptyCode = [<]

spaces : Nat -> String
spaces n = pack (Data.List.replicate n ' ')

ln : Nat -> String -> CodeBuf
ln ind s = [<] :< (spaces ind ++ s)

lns : Nat -> List String -> CodeBuf
lns ind xs = go xs [<]
  where
    pref : String
    pref = spaces ind

    go : List String -> CodeBuf -> CodeBuf
    go [] acc = acc
    go (s :: ss) acc = go ss (acc :< (if s == "" then "" else pref ++ s))

joinBufs : List CodeBuf -> CodeBuf
joinBufs = foldl (<+>) [<]

joinBlocks : List CodeBuf -> CodeBuf
joinBlocks [] = [<]
joinBlocks (b :: bs) = go bs b
  where
    go : List CodeBuf -> CodeBuf -> CodeBuf
    go [] acc = acc
    go (x :: xs) acc =
      if isNil (x <>> [])
        then go xs acc
        else if isNil (acc <>> [])
          then go xs x
          else go xs ((acc :< "") <+> x)

renderCode : CodeBuf -> String
renderCode ls = fastConcat (intersperse "\n" (ls <>> [])) ++ "\n"

hexNib : Bits8 -> Char
hexNib n =
  if n == 0 then '0'
  else if n == 1 then '1'
  else if n == 2 then '2'
  else if n == 3 then '3'
  else if n == 4 then '4'
  else if n == 5 then '5'
  else if n == 6 then '6'
  else if n == 7 then '7'
  else if n == 8 then '8'
  else if n == 9 then '9'
  else if n == 10 then 'a'
  else if n == 11 then 'b'
  else if n == 12 then 'c'
  else if n == 13 then 'd'
  else if n == 14 then 'e'
  else 'f'

hexDigits64 : Nat -> Bits64 -> List Char -> List Char
hexDigits64 Z _ acc = acc
hexDigits64 (S k) w acc =
  hexDigits64 k (prim__shr_Bits64 w 4) (hexNib (cast (w .&. 0xf)) :: acc)

hex64 : Bits64 -> String
hex64 w = "0x" ++ pack (hexDigits64 16 w [])

hex32 : Bits32 -> String
hex32 w = "0x" ++ pack (hexDigits64 8 (cast w) [])

hex16 : Bits16 -> String
hex16 w = "0x" ++ pack (hexDigits64 4 (cast w) [])

intLit : Int -> String
intLit x = if x < 0 then "(" ++ show x ++ ")" else show x

escapeChar : Char -> String
escapeChar '\n' = "\\n"
escapeChar '\r' = "\\r"
escapeChar '\t' = "\\t"
escapeChar '\\' = "\\\\"
escapeChar '"'  = "\\\""
escapeChar c =
  let o = ord c
  in if o >= 32 && o <= 126
       then singleton c
       else "\\" ++ show o ++ "\\&"

escapeIdrisStr : String -> String
escapeIdrisStr s = "\"" ++ fastConcat (map escapeChar (unpack s)) ++ "\""

isUpperAscii : Char -> Bool
isUpperAscii c = let o = ord c in o >= 65 && o <= 90

isModTailChar : Char -> Bool
isModTailChar c =
  let o = ord c
  in (o >= 65 && o <= 90) || (o >= 97 && o <= 122) ||
     (o >= 48 && o <= 57) || c == '_' || c == '\''

validModSeg : List Char -> Bool
validModSeg [] = False
validModSeg (c :: cs) = isUpperAscii c && all isModTailChar cs

splitDots : List Char -> SnocList Char -> SnocList (List Char) -> List (List Char)
splitDots [] cur acc = (acc :< (cur <>> [])) <>> []
splitDots ('.' :: cs) cur acc = splitDots cs [<] (acc :< (cur <>> []))
splitDots (c :: cs) cur acc = splitDots cs (cur :< c) acc

isValidModuleName : String -> Bool
isValidModuleName s =
  case unpack s of
    [] => False
    cs => all validModSeg (splitDots cs [<] [<])

indexListInt : Int -> List a -> List (Int, a)
indexListInt _ [] = []
indexListInt i (x :: xs) = (i, x) :: indexListInt (i + 1) xs

------------------------------------------------------------------------------
-- Pure Data Key-Dispatch Combinator (Shared Across All Modes/States)
------------------------------------------------------------------------------

indentBuf : Nat -> CodeBuf -> CodeBuf
indentBuf n = map (\s => if s == "" then "" else spaces n ++ s)

singleKey : List Int -> Maybe Int
singleKey [k] = Just k
singleKey []  = Nothing
singleKey (_ :: _ :: _) = Nothing

record DispatchArm where
  constructor MkDispatchArm
  armKeys   : List Int
  armHelper : String
  armBody   : CodeBuf

emitKeyDispatch : Bool -> Nat -> String -> String -> String -> List DispatchArm -> CodeBuf
emitKeyDispatch inDo caseInd caseExpr retTy defExpr arms =
  let multis   = filter (\a => length a.armKeys > 1) arms
      letBlk   = case multis of
                   [] => emptyCode
                   (m :: ms) =>
                     if inDo
                       then joinBufs (map emitDoLet (m :: ms))
                       else emitPureLetHead m <+> joinBufs (map emitPureLetNext ms)
      caseHdr  = case multis of
                   [] => ln caseInd ("case " ++ caseExpr ++ " of")
                   (_ :: _) =>
                     if inDo
                       then ln caseInd ("case " ++ caseExpr ++ " of")
                       else ln caseInd ("in case " ++ caseExpr ++ " of")
      caseArms = joinBufs (map emitArm arms)
      defLine  = ln (caseInd + 2) ("_ => " ++ defExpr)
  in letBlk <+> caseHdr <+> caseArms <+> defLine
  where
    emitDoLet : DispatchArm -> CodeBuf
    emitDoLet a =
      lns caseInd ["let " ++ a.armHelper ++ " : " ++ retTy, "    " ++ a.armHelper ++ " ="]
      <+> indentBuf (caseInd + 6) a.armBody

    emitPureLetHead : DispatchArm -> CodeBuf
    emitPureLetHead a =
      lns caseInd ["let " ++ a.armHelper ++ " : " ++ retTy, "    " ++ a.armHelper ++ " ="]
      <+> indentBuf (caseInd + 6) a.armBody

    emitPureLetNext : DispatchArm -> CodeBuf
    emitPureLetNext a =
      lns (caseInd + 4) [a.armHelper ++ " : " ++ retTy, a.armHelper ++ " ="]
      <+> indentBuf (caseInd + 6) a.armBody

    emitArm : DispatchArm -> CodeBuf
    emitArm a = case a.armKeys of
      []  => emptyCode
      [k] => ln (caseInd + 2) (show k ++ " =>") <+> indentBuf (caseInd + 4) a.armBody
      ks  => joinBufs (map (\k => ln (caseInd + 2) (show k ++ " => " ++ a.armHelper)) ks)

------------------------------------------------------------------------------
-- Shared Grammar Analysis & Static Bytecode Lowering Helpers
------------------------------------------------------------------------------

bakeSplitLeadingSelf : Vect nSt (FlatRuleState nTok nSt) ->
                       (ownOrig : Nat) ->
                       List (FlatSym nTok nSt) ->
                       Maybe (StateId nSt, List (FlatSym nTok nSt))
bakeSplitLeadingSelf _ _ [] = Nothing
bakeSplitLeadingSelf sts ownOrig (sym :: rest) =
  case sym of
    SymTok _ => Nothing
    SymCall child =>
      if (index (finOf child) sts).origRule == ownOrig
        then Just (child, rest)
        else Nothing
    SymGuard _ _ => bakeSplitLeadingSelf sts ownOrig rest
    SymControl _ => bakeSplitLeadingSelf sts ownOrig rest

record BakeLedInfo (nTok : Nat) where
  constructor MkBakeLedInfo
  lFirst  : BitMask nTok
  lNull   : Bool
  lForbid : BitMask nTok
  lReq    : Maybe (BitMask nTok)

combineBakeReq : Maybe (BitMask nTok) -> BitMask nTok -> Maybe (BitMask nTok)
combineBakeReq Nothing  m = Just m
combineBakeReq (Just a) m = Just (intersect a m)

applyBakeReq : Maybe (BitMask nTok) -> BitMask nTok -> BitMask nTok
applyBakeReq Nothing  m = m
applyBakeReq (Just r) m = intersect r m

scanBakeLed : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
              Bool -> List (FlatSym nTok nSt) -> BakeLedInfo nTok -> BakeLedInfo nTok
scanBakeLed _ _ _ [] acc = acc
scanBakeLed nVec fVec seenSym (sym :: rest) acc =
  case sym of
    SymTok tok =>
      MkBakeLedInfo (union acc.lFirst (singleton (finOf tok))) False acc.lForbid acc.lReq
    SymCall target =>
      let tFin = finOf target
          f'   = union acc.lFirst (index tFin fVec)
      in if index tFin nVec
           then scanBakeLed nVec fVec True rest (MkBakeLedInfo f' True acc.lForbid acc.lReq)
           else MkBakeLedInfo f' False acc.lForbid acc.lReq
    SymGuard False mask =>
      let lf' = if seenSym then acc.lForbid else union acc.lForbid mask
      in scanBakeLed nVec fVec seenSym rest (MkBakeLedInfo acc.lFirst acc.lNull lf' acc.lReq)
    SymGuard True mask =>
      let lr' = if seenSym then acc.lReq else combineBakeReq acc.lReq mask
      in scanBakeLed nVec fVec seenSym rest (MkBakeLedInfo acc.lFirst acc.lNull acc.lForbid lr')
    SymControl _ =>
      scanBakeLed nVec fVec seenSym rest acc

bakeLedFirst : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
               List (FlatSym nTok nSt) -> BitMask nTok
bakeLedFirst nVec fVec syms =
  let info = scanBakeLed nVec fVec False syms (MkBakeLedInfo emptyMask True emptyMask Nothing)
  in applyBakeReq info.lReq (diff info.lFirst info.lForbid)

bakeBranchAllowsEof : List (FlatSym nTok nSt) -> Bool
bakeBranchAllowsEof [] = True
bakeBranchAllowsEof (sym :: rest) = case sym of
  SymTok _         => False
  SymCall _        => bakeBranchAllowsEof rest
  SymGuard True _  => False
  SymGuard False _ => bakeBranchAllowsEof rest
  SymControl _     => bakeBranchAllowsEof rest

isSynSym : FlatSym nTok nSt -> Bool
isSynSym (SymTok _)     = True
isSynSym (SymCall _)    = True
isSynSym (SymGuard _ _) = False
isSynSym (SymControl _) = False

splitTrailSyms : List (FlatSym nTok nSt) -> (List (FlatSym nTok nSt), List (FlatSym nTok nSt))
splitTrailSyms syms =
  let (revTrail, revCore) = takeNonSyn (reverse syms) []
  in (reverse revCore, revTrail)
  where
    takeNonSyn : List (FlatSym nTok nSt) -> List (FlatSym nTok nSt) ->
                 (List (FlatSym nTok nSt), List (FlatSym nTok nSt))
    takeNonSyn [] acc = (acc, [])
    takeNonSyn (s :: rs) acc =
      if isSynSym s then (acc, s :: rs) else takeNonSyn rs (s :: acc)

splitSelfTailCall : StateId nSt -> List (FlatSym nTok nSt) -> Maybe (List (FlatSym nTok nSt))
splitSelfTailCall selfId syms =
  case reverse syms of
    (SymCall target :: revPrefix) =>
      if target == selfId then Just (reverse revPrefix) else Nothing
    _ => Nothing

stateHasSelfTail : FlatRuleState nTok nSt -> Bool
stateHasSelfTail st =
  any (\br => isJust (splitSelfTailCall st.stateId br.rhs)) st.branches

zipBranches : {nTok, nSt : Nat} -> List (FlatBranch nTok nSt) -> List (BitMask nTok) ->
              List (FlatBranch nTok nSt, BitMask nTok)
zipBranches [] _ = []
zipBranches (b :: bs) [] = (b, emptyMask) :: zipBranches bs []
zipBranches (b :: bs) (m :: ms) = (b, m) :: zipBranches bs ms

branchDispatchKeys : {nTok : Nat} -> (eofKey : Int) -> FlatBranch nTok nSt -> BitMask nTok -> List Int
branchDispatchKeys eofKey br pm =
  let ks = map finToInt (toFins pm)
  in if br.isNullable && bakeBranchAllowsEof br.rhs then ks ++ [eofKey] else ks

emitGuardCondExpr : {nTok : Nat} -> Bool -> String -> BitMask nTok -> String
emitGuardCondExpr {nTok} positive tokVar mask =
  let ws = toList (toWords {n = nTok} mask)
      inMask = case ws of
        []   => "False"
        [w0] =>
          if w0 == 0 then "False"
          else "(" ++ tokVar ++ " >= 0 && " ++ tokVar ++ " < 64 && prim__and_Bits64 " ++ hex64 w0 ++ " (prim__shl_Bits64 1 (cast " ++ tokVar ++ ")) /= 0)"
        _ =>
          let arms = map (\(wi, w) => show wi ++ " => prim__and_Bits64 " ++ hex64 w ++ " (prim__shl_Bits64 1 (cast (prim__and_Int " ++ tokVar ++ " 63))) /= 0")
                         (indexListInt 0 ws)
          in "(" ++ tokVar ++ " >= 0 && (case prim__shr_Int " ++ tokVar ++ " 6 of { " ++ fastConcat (intersperse "; " arms) ++ "; _ => False }))"
  in if positive then inMask else "not (" ++ inMask ++ ")"

prattAdmitCond : (g : FlatGrammar nTok) ->
                 (ownSt : FlatRuleState nTok g.nStates) ->
                 (leftStId : StateId g.nStates) ->
                 (lastBrVar : String) ->
                 Maybe String
prattAdmitCond g ownSt leftStId lastBrVar =
  let leftSt = flatStateAt g leftStId
      admBrs : List Nat = map (.origBranch) leftSt.branches
      ownBrs : List Nat = map (.origBranch) ownSt.branches
      allAdm = all (\b => elem b admBrs) ownBrs
  in if allAdm
       then Nothing
       else
         let maxBr : Nat = foldl max 0 admBrs in
         if maxBr < 64
           then
             let mask64 : Bits64 = foldl (\m, b => prim__or_Bits64 m (prim__shl_Bits64 1 (cast b))) 0 admBrs
             in Just ("(" ++ lastBrVar ++ " >= 0 && " ++ lastBrVar ++ " < 64 && prim__and_Bits64 " ++ hex64 mask64 ++ " (prim__shl_Bits64 1 (cast " ++ lastBrVar ++ ")) /= 0)")
           else
             let checks = map (\b => lastBrVar ++ " == " ++ show (cast {to = Int} b)) admBrs
             in Just ("(" ++ fastConcat (intersperse " || " checks) ++ ")")

------------------------------------------------------------------------------
-- Static Table Packing & Mode A (`bakeStaticTables`)
------------------------------------------------------------------------------

layoutOpCode : LayoutOp -> Int32
layoutOpCode Block              = 0
layoutOpCode BlockAfter         = 1
layoutOpCode NonEmptyBlock      = 2
layoutOpCode NonEmptyBlockAfter = 3
layoutOpCode CheckAtEnd         = 4
layoutOpCode CheckContinue      = 5
layoutOpCode MustContinue       = 6

tierCodeOf : ExecTier -> Int
tierCodeOf Tier0A_Fused  = 0
tierCodeOf Tier0B_Direct = 1
tierCodeOf Tier1_Gll     = 2

isSwarNone : SwarSelfLoop -> Bool
isSwarNone SwarNone                  = True
isSwarNone (SwarRange _ _)           = False
isSwarNone (SwarRangeExcept _ _ _ _) = False
isSwarNone (SwarSpace _)             = False
isSwarNone (SwarIdent _)             = False
isSwarNone (SwarBitSet _)            = False

swarKindCode : SwarSelfLoop -> Int
swarKindCode SwarNone                  = 0
swarKindCode (SwarRange _ _)           = 1
swarKindCode (SwarRangeExcept _ _ _ _) = 2
swarKindCode (SwarSpace _)             = 3
swarKindCode (SwarIdent _)             = 4
swarKindCode (SwarBitSet _)            = 5

swarParam0 : SwarSelfLoop -> Bits8
swarParam0 SwarNone                   = 0
swarParam0 (SwarRange lo _)           = lo
swarParam0 (SwarRangeExcept lo _ _ _) = lo
swarParam0 (SwarSpace _)              = 0
swarParam0 (SwarIdent u)              = if u then 1 else 0
swarParam0 (SwarBitSet _)             = 0

swarParam1 : SwarSelfLoop -> Bits8
swarParam1 SwarNone                   = 0
swarParam1 (SwarRange _ hi)           = hi
swarParam1 (SwarRangeExcept _ hi _ _) = hi
swarParam1 (SwarSpace _)              = 0
swarParam1 (SwarIdent _)              = 0
swarParam1 (SwarBitSet _)             = 0

swarExcl0 : SwarSelfLoop -> Int
swarExcl0 SwarNone                   = -1
swarExcl0 (SwarRange _ _)            = -1
swarExcl0 (SwarRangeExcept _ _ e1 _) = cast e1
swarExcl0 (SwarSpace _)              = -1
swarExcl0 (SwarIdent _)              = -1
swarExcl0 (SwarBitSet _)             = -1

swarExcl1 : SwarSelfLoop -> Int
swarExcl1 SwarNone                    = -1
swarExcl1 (SwarRange _ _)             = -1
swarExcl1 (SwarRangeExcept _ _ _ me2) = case me2 of
  Nothing => -1
  Just e2 => cast e2
swarExcl1 (SwarSpace _)               = -1
swarExcl1 (SwarIdent _)               = -1
swarExcl1 (SwarBitSet _)              = -1

swarW0 : SwarSelfLoop -> Bits64
swarW0 SwarNone                  = 0
swarW0 (SwarRange _ _)           = 0
swarW0 (SwarRangeExcept _ _ _ _) = 0
swarW0 (SwarSpace bs)            = bs.w0
swarW0 (SwarIdent _)             = 0
swarW0 (SwarBitSet bs)           = bs.w0

swarW1 : SwarSelfLoop -> Bits64
swarW1 SwarNone                  = 0
swarW1 (SwarRange _ _)           = 0
swarW1 (SwarRangeExcept _ _ _ _) = 0
swarW1 (SwarSpace bs)            = bs.w1
swarW1 (SwarIdent _)             = 0
swarW1 (SwarBitSet bs)           = bs.w1

record StaticBranchRow where
  constructor MkStaticBranchRow
  globalIdx  : Int
  origRule   : Int
  origBranch : Int
  rhsStart   : Int
  rhsLen     : Int
  isNullable : Bool

record StaticBcAcc where
  constructor MkStaticBcAcc
  words    : SnocList Int32
  wordCnt  : Int
  branches : SnocList StaticBranchRow
  brCnt    : Int
  stBases  : SnocList (Int, Int, Int)

pushBcI32 : Int32 -> StaticBcAcc -> StaticBcAcc
pushBcI32 w acc =
  MkStaticBcAcc (acc.words :< w) (acc.wordCnt + 1) acc.branches acc.brCnt acc.stBases

emitStaticSym : {nTok : Nat} -> FlatSym nTok nSt -> StaticBcAcc -> StaticBcAcc
emitStaticSym sym acc = case sym of
  SymTok t  => pushBcI32 (cast (intOf t)) (pushBcI32 0 acc)
  SymCall s => pushBcI32 (cast (intOf s)) (pushBcI32 1 acc)
  SymGuard pos mask =>
    let w0 : Bits64 = case mask of
          SmallMask w => w
          BigMask ws  => headOrZero ws
        lo : Int32 = cast (the Bits32 (cast (prim__and_Bits64 w0 0xffffffff)))
        hi : Int32 = cast (the Bits32 (cast (prim__and_Bits64 (prim__shr_Bits64 w0 32) 0xffffffff)))
        op : Int32 = if pos then 4 else 3
    in pushBcI32 hi (pushBcI32 lo (pushBcI32 op acc))
  SymControl cop => case cop of
    Commit       => pushBcI32 6 acc
    Layout lop   => pushBcI32 (layoutOpCode lop) (pushBcI32 5 acc)
    WithFlag _ _ => acc
    Label _      => acc
    Hide         => acc
    EmitSide _   => acc

compileStaticBranches : {nTok : Nat} -> List (FlatBranch nTok nSt) -> StaticBcAcc -> StaticBcAcc
compileStaticBranches [] acc = acc
compileStaticBranches (br :: rest) acc =
  let startW = acc.wordCnt
      acc1   = foldl (flip emitStaticSym) acc br.rhs
      oRule  = cast {to = Int} br.origRule
      oBr    = cast {to = Int} br.origBranch
      acc2   = pushBcI32 (cast oBr) (pushBcI32 (cast oRule) (pushBcI32 2 acc1))
      lenW   = acc2.wordCnt - startW
      row    = MkStaticBranchRow acc2.brCnt oRule oBr startW lenW br.isNullable
      acc3   = MkStaticBcAcc acc2.words acc2.wordCnt (acc2.branches :< row) (acc2.brCnt + 1) acc2.stBases
  in compileStaticBranches rest acc3

compileStaticGrammar : {nTok : Nat} -> (g : FlatGrammar nTok) -> StaticBcAcc
compileStaticGrammar g =
  foldl step (MkStaticBcAcc [<] 0 [<] 0 [<]) (allFinsList g.nStates)
  where
    step : StaticBcAcc -> Fin g.nStates -> StaticBcAcc
    step acc sf =
      let st    = index sf g.states
          baseB = acc.brCnt
          acc1  = compileStaticBranches st.branches acc
          cntB  = acc1.brCnt - baseB
      in MkStaticBcAcc acc1.words acc1.wordCnt acc1.branches acc1.brCnt
                       (acc1.stBases :< (finToInt sf, baseB, cntB))

record PredictPairs where
  constructor MkPredictPairs
  predCells : SnocList (Int, Int)
  ledCells  : SnocList (Int, Int)

addMaskCells : {nTok : Nat} -> Int -> Int -> BitMask nTok ->
               SnocList (Int, Int) -> SnocList (Int, Int)
addMaskCells rowOff val mask acc =
  foldSetBits (\a, tf => a :< (rowOff + finToInt tf, val)) acc mask

collectStatePredictPairs : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                           AnalysisResult nTok g.nStates -> Int -> Fin g.nStates ->
                           PredictPairs -> PredictPairs
collectStatePredictPairs {nTok} g an stride stFin acc =
  let stRec  = index stFin g.states
      rowOff = finToInt stFin * stride
      isP    = index stFin an.isPrattState
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
  in foldl (addBr stRec rowOff isP) acc paired
  where
    addBr : FlatRuleState nTok g.nStates -> Int -> Bool ->
            PredictPairs -> (FlatBranch nTok g.nStates, BitMask nTok) -> PredictPairs
    addBr stRec rowOff isP a (br, pm) =
      let bLoc : Int = cast br.branchIdx
      in if isP
           then case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of
                  Just (_, suf) =>
                    let lm = bakeLedFirst an.nullableState an.firstState suf
                    in MkPredictPairs a.predCells (addMaskCells rowOff bLoc lm a.ledCells)
                  Nothing =>
                    let pc1 = addMaskCells rowOff bLoc pm a.predCells
                        pc2 = if br.isNullable && bakeBranchAllowsEof br.rhs
                                then pc1 :< (rowOff + cast nTok, bLoc) else pc1
                    in MkPredictPairs pc2 a.ledCells
           else
             let pc1 = addMaskCells rowOff bLoc pm a.predCells
                 pc2 = if br.isNullable && bakeBranchAllowsEof br.rhs
                         then pc1 :< (rowOff + cast nTok, bLoc) else pc1
             in MkPredictPairs pc2 a.ledCells

dedupIntPairs : List (Int, Int) -> List (Int, Int)
dedupIntPairs xs = go xs [] [<]
  where
    hasKey : Int -> List Int -> Bool
    hasKey _ [] = False
    hasKey k (y :: ys) = k == y || hasKey k ys

    go : List (Int, Int) -> List Int -> SnocList (Int, Int) -> List (Int, Int)
    go [] _ acc = acc <>> []
    go ((k, v) :: rest) seen acc =
      if hasKey k seen then go rest seen acc else go rest (k :: seen) (acc :< (k, v))

mostFreqByte : List Bits8 -> Bits8
mostFreqByte [] = 0
mostFreqByte xs = pickMax 0 0 (countAll xs [])
  where
    incCount : Bits8 -> List (Bits8, Nat) -> List (Bits8, Nat)
    incCount b [] = [(b, 1)]
    incCount b ((k, n) :: rest) = if b == k then (k, S n) :: rest else (k, n) :: incCount b rest

    countAll : List Bits8 -> List (Bits8, Nat) -> List (Bits8, Nat)
    countAll [] acc = acc
    countAll (b :: bs) acc = countAll bs (incCount b acc)

    pickMax : Bits8 -> Nat -> List (Bits8, Nat) -> Bits8
    pickMax best _ [] = best
    pickMax best bestN ((k, n) :: rest) =
      if n > bestN then pickMax k n rest else pickMax best bestN rest

emitIntLookupFn : String -> String -> String -> List (Int, String) -> String -> CodeBuf
emitIntLookupFn name argTy retTy entries defExpr =
  let hdr = lns 0 ["public export", name ++ " : " ++ argTy ++ " -> " ++ retTy]
  in case entries of
       [] => hdr <+> ln 0 (name ++ " _ = " ++ defExpr)
       _  => hdr
             <+> ln 0 (name ++ " x = case x of")
             <+> joinBufs (map (\(k, v) => ln 2 (show k ++ " => " ++ v)) entries)
             <+> ln 2 ("_ => " ++ defExpr)

emitDepthPreamble : CodeBuf
emitDepthPreamble =
  lns 0
    [ "public export"
    , "data Depth = DZ | DS Depth"
    , ""
    , "public export"
    , "makeDepth64 : Int -> Depth"
    , "makeDepth64 k ="
    , "  let d4  = DS (DS (DS (DS DZ)))"
    , "      d8  = DS (DS (DS (DS d4)))"
    , "      d16 = DS (DS (DS (DS (DS (DS (DS (DS d8)))))))"
    , "      d32 = DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS d16)))))))))))))))"
    , "  in if k <= 0 then DZ"
    , "     else DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS (DS d32)))))))))))))))))))))))))))))))"
    ]

emitLarkConstants : Maybe (String, String, Sha256Digest) -> CodeBuf
emitLarkConstants Nothing =
  lns 0
    [ "public export hasBakedLark : Bool"
    , "hasBakedLark = False"
    , "public export openaiLarkText : String"
    , "openaiLarkText = \"\""
    , "public export hadalLarkText : String"
    , "hadalLarkText = \"\""
    , "public export grammarSha256W0 : Bits64"
    , "grammarSha256W0 = 0x0000000000000000"
    , "public export grammarSha256W1 : Bits64"
    , "grammarSha256W1 = 0x0000000000000000"
    , "public export grammarSha256W2 : Bits64"
    , "grammarSha256W2 = 0x0000000000000000"
    , "public export grammarSha256W3 : Bits64"
    , "grammarSha256W3 = 0x0000000000000000"
    , "public export grammarSha256Hex : String"
    , "grammarSha256Hex = " ++ escapeIdrisStr (sha256ToHex zeroSha256)
    ]
emitLarkConstants (Just (oLark, hLark, sha)) =
  lns 0
    [ "public export hasBakedLark : Bool"
    , "hasBakedLark = True"
    , "public export openaiLarkText : String"
    , "openaiLarkText = " ++ escapeIdrisStr oLark
    , "public export hadalLarkText : String"
    , "hadalLarkText = " ++ escapeIdrisStr hLark
    , "public export grammarSha256W0 : Bits64"
    , "grammarSha256W0 = " ++ hex64 sha.w0
    , "public export grammarSha256W1 : Bits64"
    , "grammarSha256W1 = " ++ hex64 sha.w1
    , "public export grammarSha256W2 : Bits64"
    , "grammarSha256W2 = " ++ hex64 sha.w2
    , "public export grammarSha256W3 : Bits64"
    , "grammarSha256W3 = " ++ hex64 sha.w3
    , "public export grammarSha256Hex : String"
    , "grammarSha256Hex = " ++ escapeIdrisStr (sha256ToHex sha)
    ]

emitStaticDfaTables : CompiledDfa nTok -> CodeBuf
emitStaticDfaTables dfa =
  let clsList  = toList dfa.classOfByte
      defCls   = mostFreqByte clsList
      clsSp    = mapMaybe (\(i, c) => if c == defCls then Nothing else Just (i, show c)) (indexListInt 0 clsList)
      transSp  = mapMaybe (\(i, r) => if r < 0 then Nothing else Just (i, show r)) (indexListInt 0 (toList (transRowOffsets dfa)))
      accKSp   = mapMaybe (\(i, k) => if k < 0 then Nothing else Just (i, show k)) (indexListInt 0 (toList dfa.acceptKind))
      accSkSp  = mapMaybe (\(i, b) => if b then Just (i, "True") else Nothing) (indexListInt 0 (toList dfa.acceptIsSkip))
      swarList = indexListInt 0 (toList dfa.swarLoops)
      litsIdx  = indexListInt 0 dfa.constLiterals
  in joinBlocks
       [ emitIntLookupFn "classOfByte" "Bits8" "Bits8" clsSp (show defCls)
       , emitIntLookupFn "transRowOffsets" "Int" "Int" transSp "(-1)"
       , emitIntLookupFn "acceptKind" "Int" "Int" accKSp "(-1)"
       , emitIntLookupFn "acceptIsSkip" "Int" "Bool" accSkSp "False"
       , emitIntLookupFn "swarLoopKind" "Int" "Int" (mapMaybe (\(i, s) => let c = swarKindCode s in if c == 0 then Nothing else Just (i, show c)) swarList) "0"
       , emitIntLookupFn "swarLoopParam0" "Int" "Bits8" (mapMaybe (\(i, s) => let p = swarParam0 s in if p == 0 then Nothing else Just (i, show p)) swarList) "0"
       , emitIntLookupFn "swarLoopParam1" "Int" "Bits8" (mapMaybe (\(i, s) => let p = swarParam1 s in if p == 0 then Nothing else Just (i, show p)) swarList) "0"
       , emitIntLookupFn "swarLoopExcl0" "Int" "Int" (mapMaybe (\(i, s) => let e = swarExcl0 s in if e < 0 then Nothing else Just (i, show e)) swarList) "(-1)"
       , emitIntLookupFn "swarLoopExcl1" "Int" "Int" (mapMaybe (\(i, s) => let e = swarExcl1 s in if e < 0 then Nothing else Just (i, show e)) swarList) "(-1)"
       , emitIntLookupFn "swarLoopWord0" "Int" "Bits64" (mapMaybe (\(i, s) => let w = swarW0 s in if w == 0 then Nothing else Just (i, hex64 w)) swarList) "0"
       , emitIntLookupFn "swarLoopWord1" "Int" "Bits64" (mapMaybe (\(i, s) => let w = swarW1 s in if w == 0 then Nothing else Just (i, hex64 w)) swarList) "0"
       , emitIntLookupFn "constLitTokId" "Int" "Int" (map (\(i, c) => (i, show (finToNat c.tokId))) litsIdx) "(-1)"
       , emitIntLookupFn "constLitLen" "Int" "Int" (map (\(i, c) => (i, show (cast {to = Int} c.byteLen))) litsIdx) "0"
       , emitIntLookupFn "constLitPackedLE" "Int" "Bits64" (map (\(i, c) => (i, hex64 c.packedLE)) litsIdx) "0"
       , emitIntLookupFn "constLitMaskLE" "Int" "Bits64" (map (\(i, c) => (i, hex64 c.wordMaskLE)) litsIdx) "0"
       , emitIntLookupFn "constLitAcceptState" "Int" "Int" (map (\(i, c) => (i, show (cast {to = Int} c.acceptState))) litsIdx) "(-1)"
       , emitIntLookupFn "constLitHasOutgoing" "Int" "Bool" (mapMaybe (\(i, c) => if c.hasOutgoing then Just (i, "True") else Nothing) litsIdx) "False"
       ]

emitStaticGrammarTables : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                          AnalysisResult nTok g.nStates -> StaticBcAcc -> CodeBuf
emitStaticGrammarTables {nTok} g an bc =
  let stride : Int = cast nTok + 1
      pp = foldl (\a, sf => collectStatePredictPairs g an stride sf a) (MkPredictPairs [<] [<]) (allFinsList g.nStates)
      predSp = map (\(k, v) => (k, show v)) (dedupIntPairs (pp.predCells <>> []))
      ledSp  = map (\(k, v) => (k, show v)) (dedupIntPairs (pp.ledCells <>> []))
      prattSp = mapMaybe (\(i, p) => if p then Just (i, "True") else Nothing) (indexListInt 0 (toList an.isPrattState))
      rhsSp   = mapMaybe (\(i, w) => if w == 0 then Nothing else Just (i, intLit (cast w))) (indexListInt 0 (bc.words <>> []))
      brRows  = bc.branches <>> []
      stBases = bc.stBases <>> []
      tokSkSp = mapMaybe (\tf => case g.roleOf tf of
                                   Parse => Nothing
                                   Skip  => Just (finToInt tf, "True")) (allFinsList nTok)
  in joinBlocks
       [ emitIntLookupFn "predictTable" "Int" "Int" predSp "(-1)"
       , emitIntLookupFn "ledTable" "Int" "Int" ledSp "(-1)"
       , emitIntLookupFn "isPrattState" "Int" "Bool" prattSp "False"
       , emitIntLookupFn "rhsSyms" "Int" "Int32" rhsSp "0"
       , emitIntLookupFn "branchOrigRule" "Int" "Int" (mapMaybe (\r => if r.origRule == 0 then Nothing else Just (r.globalIdx, show r.origRule)) brRows) "0"
       , emitIntLookupFn "branchOrigBranch" "Int" "Int" (mapMaybe (\r => if r.origBranch == 0 then Nothing else Just (r.globalIdx, show r.origBranch)) brRows) "0"
       , emitIntLookupFn "branchRhsStart" "Int" "Int" (mapMaybe (\r => if r.rhsStart == 0 then Nothing else Just (r.globalIdx, show r.rhsStart)) brRows) "0"
       , emitIntLookupFn "branchRhsLen" "Int" "Int" (mapMaybe (\r => if r.rhsLen == 0 then Nothing else Just (r.globalIdx, show r.rhsLen)) brRows) "0"
       , emitIntLookupFn "branchIsNullable" "Int" "Bool" (mapMaybe (\r => if r.isNullable then Just (r.globalIdx, "True") else Nothing) brRows) "False"
       , emitIntLookupFn "stateBranchBase" "Int" "Int" (mapMaybe (\(si, b, _) => if b == 0 then Nothing else Just (si, show b)) stBases) "0"
       , emitIntLookupFn "stateBranchCount" "Int" "Int" (mapMaybe (\(si, _, cnt) => if cnt == 0 then Nothing else Just (si, show cnt)) stBases) "0"
       , emitIntLookupFn "tokenIsSkip" "Int" "Bool" tokSkSp "False"
       ]

emitStaticBufferInit : CodeBuf
emitStaticBufferInit =
  joinBlocks
    [ emitDepthPreamble
    , lns 0
        [ "public export"
        , "record BakedBuffers where"
        , "  constructor MkBakedBuffers"
        , "  classOfByteBuf     : Buffer"
        , "  transRowOffsetsBuf : Buffer"
        , "  acceptKindBuf      : Buffer"
        , "  acceptIsSkipBuf    : Buffer"
        , "  predictTableBuf    : Buffer"
        , "  ledTableBuf        : Buffer"
        , "  rhsSymsBuf         : Buffer"
        , "  branchMetaBuf      : Buffer"
        , ""
        , "fillLoop : Depth -> Depth -> Depth -> Depth -> Int -> Int -> (Int -> IO ()) -> IO ()"
        , "fillLoop _ DZ _ _ _ _ _ = pure ()"
        , "fillLoop dF (DS d2) DZ _ i lim f = fillLoop dF d2 dF dF i lim f"
        , "fillLoop dF d2 (DS d1) DZ i lim f = fillLoop dF d2 d1 dF i lim f"
        , "fillLoop dF d2 d1 (DS d0) i lim f ="
        , "  if i >= lim then pure ()"
        , "  else do"
        , "    f i"
        , "    fillLoop dF d2 d1 d0 (i + 1) lim f"
        , ""
        , "initBakedTablesIO : IO (Maybe BakedBuffers)"
        , "initBakedTablesIO = do"
        , "  let d = makeDepth64 1"
        , "  let transLen = max 1 (dfaStates * dfaClasses)"
        , "  let accLen = max 1 dfaStates"
        , "  let predLen = max 1 (nStates * (nTok + 1))"
        , "  let rhsLen = max 1 rhsWordCount"
        , "  let brLen = max 1 totalBranches"
        , "  Just bCls <- newBuffer 256 | Nothing => pure Nothing"
        , "  Just bTr  <- newBuffer (prim__shl_Int transLen 2) | Nothing => pure Nothing"
        , "  Just bAcc <- newBuffer (prim__shl_Int accLen 1) | Nothing => pure Nothing"
        , "  Just bSkp <- newBuffer accLen | Nothing => pure Nothing"
        , "  Just bPrd <- newBuffer (prim__shl_Int predLen 1) | Nothing => pure Nothing"
        , "  Just bLed <- newBuffer (prim__shl_Int predLen 1) | Nothing => pure Nothing"
        , "  Just bRhs <- newBuffer (prim__shl_Int rhsLen 2) | Nothing => pure Nothing"
        , "  Just bBr  <- newBuffer (prim__shl_Int brLen 4) | Nothing => pure Nothing"
        , "  fillLoop d d d d 0 256 (\\i => setBits8 bCls i (classOfByte (cast i)))"
        , "  fillLoop d d d d 0 (dfaStates * dfaClasses) (\\i => setInt32 bTr (prim__shl_Int i 2) (cast (transRowOffsets i)))"
        , "  fillLoop d d d d 0 dfaStates (\\i => do setInt16 bAcc (prim__shl_Int i 1) (cast (acceptKind i)); setBits8 bSkp i (if acceptIsSkip i then 1 else 0))"
        , "  fillLoop d d d d 0 (nStates * (nTok + 1)) (\\i => do setInt16 bPrd (prim__shl_Int i 1) (cast (predictTable i)); setInt16 bLed (prim__shl_Int i 1) (cast (ledTable i)))"
        , "  fillLoop d d d d 0 rhsWordCount (\\i => setInt32 bRhs (prim__shl_Int i 2) (rhsSyms i))"
        , "  fillLoop d d d d 0 totalBranches (\\i => do"
        , "    let off = prim__shl_Int i 4"
        , "    setInt32 bBr off (cast (branchOrigRule i))"
        , "    setInt32 bBr (off + 4) (cast (branchOrigBranch i))"
        , "    setInt32 bBr (off + 8) (cast (branchRhsStart i))"
        , "    setInt32 bBr (off + 12) (cast (branchRhsLen i)))"
        , "  pure (Just (MkBakedBuffers bCls bTr bAcc bSkp bPrd bLed bRhs bBr))"
        , ""
        , "export"
        , "initBakedTables : HasIO io => io (Maybe BakedBuffers)"
        , "initBakedTables = liftIO initBakedTablesIO"
        ]
    ]

bakeStaticTablesImpl : {nTok : Nat} -> Bool -> String -> VerifiedGrammar nTok ->
                       CompiledDfa nTok -> Maybe (String, String, Sha256Digest) -> String
bakeStaticTablesImpl {nTok} includeBuf modName vg dfa mLark =
  withVerifiedGrammar vg $ \flat, _, an, mDet =>
    let bc = compileStaticGrammar flat
        isDetBool = case mDet of
                      Just _  => True
                      Nothing => False
        hdr = lns 0
          ([ "-- SPDX-License-Identifier: 0BSD"
           , "-- Copyright (c) 2026 Bjorn Pagen"
           , "-- Auto-generated by Typecomb.Compile.Bake (ModeStaticTables)"
           , "module " ++ modName
           , ""
           , "import Data.Bits"
           ] ++ (if includeBuf then ["import Data.Buffer"] else []) ++
           [ ""
           , "%default total"
           ])
        scalars = lns 0
          [ "public export nTok : Int"
          , "nTok = " ++ show (cast {to = Int} nTok)
          , "public export nStates : Int"
          , "nStates = " ++ show (cast {to = Int} flat.nStates)
          , "public export entryState : Int"
          , "entryState = " ++ show (intOf flat.entryState)
          , "public export origRuleCount : Int"
          , "origRuleCount = " ++ show (cast {to = Int} flat.origRuleCount)
          , "public export totalBranches : Int"
          , "totalBranches = " ++ show bc.brCnt
          , "public export rhsWordCount : Int"
          , "rhsWordCount = " ++ show bc.wordCnt
          , "public export dfaStates : Int"
          , "dfaStates = " ++ show (cast {to = Int} dfa.nStates)
          , "public export dfaClasses : Int"
          , "dfaClasses = " ++ show (cast {to = Int} dfa.nClasses)
          , "public export dfaStartState : Int"
          , "dfaStartState = " ++ intLit dfa.startState
          , "public export dfaRowStride : Int"
          , "dfaRowStride = " ++ show dfa.rowStride
          , "public export dfaConstLiteralCount : Int"
          , "dfaConstLiteralCount = " ++ show (cast {to = Int} (length dfa.constLiterals))
          , "public export usesLayout : Bool"
          , "usesLayout = " ++ show flat.usesLayout
          , "public export isDeterministic : Bool"
          , "isDeterministic = " ++ show isDetBool
          , "public export execTierCode : Int"
          , "execTierCode = " ++ show (tierCodeOf an.tier)
          ]
    in renderCode (joinBlocks
         [ hdr
         , scalars
         , emitLarkConstants mLark
         , emitStaticDfaTables dfa
         , emitStaticGrammarTables flat an bc
         , if includeBuf then emitStaticBufferInit else emptyCode
         ])

||| Bake a self-contained `%default total`, zero-`AllocCaf` static lookup table
||| module (pure O(1) `.rodata` accessors + native `initBakedTables`).
export
bakeStaticTables : {nTok : Nat} -> String -> VerifiedGrammar nTok -> CompiledDfa nTok ->
                   Maybe (String, String, Sha256Digest) -> String
bakeStaticTables = bakeStaticTablesImpl True

------------------------------------------------------------------------------
-- DFA Static Analysis & Mode B Specialized Scanner
------------------------------------------------------------------------------

dfaTransInt : CompiledDfa nTok -> Int -> Int -> Int
dfaTransInt dfa s c =
  if s < 0 || c < 0 then -1
  else case natToFin (cast s) dfa.nStates of
         Nothing => -1
         Just sf => case natToFin (cast c) dfa.nClasses of
           Nothing => -1
           Just cf => cast (transAt dfa sf cf)

dfaAcceptInt : CompiledDfa nTok -> Int -> Int
dfaAcceptInt dfa s =
  if s < 0 then -1
  else case natToFin (cast s) dfa.nStates of
         Just sf => cast (index sf dfa.acceptKind)
         Nothing => -1

dfaIsSkipState : CompiledDfa nTok -> Int -> Bool
dfaIsSkipState dfa s =
  if s < 0 then False
  else case natToFin (cast s) dfa.nStates of
         Just sf => index sf dfa.acceptIsSkip
         Nothing => False

dfaSwarOf : CompiledDfa nTok -> Int -> SwarSelfLoop
dfaSwarOf dfa s =
  if s < 0 then SwarNone
  else case natToFin (cast s) dfa.nStates of
         Just sf => index sf dfa.swarLoops
         Nothing => SwarNone

dfaClassSetOf : CompiledDfa nTok -> Int -> ByteSet
dfaClassSetOf dfa c =
  if c < 0 then emptyBS
  else case natToFin (cast c) dfa.nClasses of
         Just cf => index cf dfa.classSets
         Nothing => emptyBS

stateLiveEdges : CompiledDfa nTok -> Int -> List (Int, Int)
stateLiveEdges dfa s =
  mapMaybe (\cf =>
    let ci = finToInt cf
        t  = dfaTransInt dfa s ci
    in if t >= 0 then Just (ci, t) else Nothing) (allFinsList dfa.nClasses)

isPureSkipLoopState : CompiledDfa nTok -> Int -> Bool
isPureSkipLoopState dfa s =
  dfaAcceptInt dfa s >= 0 && dfaIsSkipState dfa s && all (\(_, t) => t == s) (stateLiveEdges dfa s)

traceLinearLit : CompiledDfa nTok -> Nat -> Int -> SnocList Bits8 -> Maybe (List Bits8, Int)
traceLinearLit _ Z _ _ = Nothing
traceLinearLit dfa (S fuel) s acc =
  let edges = stateLiveEdges dfa s
      accK  = dfaAcceptInt dfa s
  in if accK >= 0
       then case edges of
              []       => Just (acc <>> [], accK)
              (_ :: _) => Nothing
       else case edges of
              [(cls, nextS)] =>
                case singletonByteBS (dfaClassSetOf dfa cls) of
                  Just b  => traceLinearLit dfa fuel nextS (acc :< b)
                  Nothing => Nothing
              _ => Nothing

packLeBytes : Nat -> List Bits8 -> Bits64
packLeBytes _ [] = 0
packLeBytes sh (b :: bs) =
  prim__or_Bits64 (prim__shl_Bits64 (cast b) (cast sh)) (packLeBytes (sh + 8) bs)

findFastWsState : CompiledDfa nTok -> Maybe (Int, ByteSet, SwarSelfLoop)
findFastWsState dfa =
  let edges0 = stateLiveEdges dfa dfa.startState
      pureSkips = mapMaybe (\(c, t) => if isPureSkipLoopState dfa t then Just (c, t) else Nothing) edges0
  in case pureSkips of
       [] => Nothing
       ((_, wsSt) :: rest) =>
         if all (\(_, t) => t == wsSt) rest
           then let leadBS = foldl (\bs, (c, _) => unionBS bs (dfaClassSetOf dfa c)) emptyBS pureSkips
                    loopBS = foldl (\bs, (c, _) => unionBS bs (dfaClassSetOf dfa c)) emptyBS (stateLiveEdges dfa wsSt)
                in if eqBS leadBS loopBS then Just (wsSt, leadBS, dfaSwarOf dfa wsSt) else Nothing
           else Nothing

hasOtherSkipState : CompiledDfa nTok -> Maybe Int -> Bool
hasOtherSkipState dfa mWsSt =
  any (\sf =>
        let isWs = case mWsSt of { Nothing => False; Just w => finToInt sf == w }
        in not isWs && index sf dfa.acceptIsSkip && index sf dfa.acceptKind >= 0)
      (allFinsList dfa.nStates)

byteSetCondExpr : String -> ByteSet -> String
byteSetCondExpr bVar bs =
  let ranges = byteRangesBS bs in
  case ranges of
    [] => "False"
    _  =>
      if length ranges <= 4
        then fastConcat (intersperse " || " (map fmtR ranges))
        else "(" ++ bVar ++ " < 64 && prim__and_Bits64 " ++ hex64 bs.w0 ++ " (prim__shl_Bits64 1 (cast " ++ bVar ++ ")) /= 0) || " ++
             "(" ++ bVar ++ " >= 64 && " ++ bVar ++ " < 128 && prim__and_Bits64 " ++ hex64 bs.w1 ++ " (prim__shl_Bits64 1 (cast (" ++ bVar ++ " - 64))) /= 0) || " ++
             "(" ++ bVar ++ " >= 128 && " ++ bVar ++ " < 192 && prim__and_Bits64 " ++ hex64 bs.w2 ++ " (prim__shl_Bits64 1 (cast (" ++ bVar ++ " - 128))) /= 0) || " ++
             "(" ++ bVar ++ " >= 192 && prim__and_Bits64 " ++ hex64 bs.w3 ++ " (prim__shl_Bits64 1 (cast (" ++ bVar ++ " - 192))) /= 0)"
  where
    fmtR : (Bits8, Bits8) -> String
    fmtR (lo, hi) =
      if lo == hi then bVar ++ " == " ++ show lo
      else "(" ++ bVar ++ " >= " ++ show lo ++ " && " ++ bVar ++ " <= " ++ show hi ++ ")"

splatByte64Const : Bits8 -> Bits64
splatByte64Const b = cast {to = Bits64} b * 0x0101010101010101

srcParamTy : BakeTarget -> String
srcParamTy TargetBufferIO   = "Buffer"
srcParamTy TargetPureString = "String"
srcParamTy TargetWasmPacked = "Packed"

retExpr : BakeTarget -> String -> String
retExpr TargetBufferIO   e = "pure (" ++ e ++ ")"
retExpr TargetPureString e = e
retExpr TargetWasmPacked e = e

ioWrapTy : BakeTarget -> String -> String
ioWrapTy TargetBufferIO   t = "IO (" ++ t ++ ")"
ioWrapTy TargetPureString t = t
ioWrapTy TargetWasmPacked t = t

pureByteReadFn : BakeTarget -> String
pureByteReadFn TargetBufferIO   = "strByteAt"
pureByteReadFn TargetPureString = "strByteAt"
pureByteReadFn TargetWasmPacked = "packedByteAt"

emitSwarPreamble : BakeTarget -> CodeBuf
emitSwarPreamble TargetBufferIO =
  lns 0
    [ "firstBadByte64 : Bits64 -> Int"
    , "firstBadByte64 x ="
    , "  let (n0, x0) = if prim__and_Bits64 x 0x00000000ffffffff == 0 then (the Int 4, prim__shr_Bits64 x 32) else (0, x)"
    , "      (n1, x1) = if prim__and_Bits64 x0 0x0000ffff == 0 then (n0 + 2, prim__shr_Bits64 x0 16) else (n0, x0)"
    , "  in if prim__and_Bits64 x1 0x00ff == 0 then n1 + 1 else n1"
    , ""
    , "eqMask64 : Bits64 -> Bits64 -> Bits64"
    , "eqMask64 w splat ="
    , "  let x = prim__xor_Bits64 w splat"
    , "  in prim__and_Bits64 (prim__and_Bits64 (x - 0x0101010101010101) (prim__xor_Bits64 0xffffffffffffffff x)) 0x8080808080808080"
    , ""
    , "rangeBad64 : Bits64 -> Bits64 -> Bits64 -> Bits64"
    , "rangeBad64 w loAdd hiAdd ="
    , "  let hi = prim__and_Bits64 w 0x8080808080808080"
    , "      w7 = prim__and_Bits64 w 0x7f7f7f7f7f7f7f7f"
    , "      lt = prim__and_Bits64 (prim__xor_Bits64 0xffffffffffffffff (w7 + loAdd)) 0x8080808080808080"
    , "      gt = prim__and_Bits64 (w7 + hiAdd) 0x8080808080808080"
    , "  in prim__or_Bits64 hi (prim__or_Bits64 lt gt)"
    , ""
    , "identBad64 : Bits64 -> Bool -> Bits64"
    , "identBad64 w allowUnder ="
    , "  let okDig = prim__xor_Bits64 0x8080808080808080 (rangeBad64 w 0x5050505050505050 0x4646464646464646)"
    , "      okUp  = prim__xor_Bits64 0x8080808080808080 (rangeBad64 w 0x3f3f3f3f3f3f3f3f 0x2525252525252525)"
    , "      okLo  = prim__xor_Bits64 0x8080808080808080 (rangeBad64 w 0x1f1f1f1f1f1f1f1f 0x0505050505050505)"
    , "      ok0   = prim__or_Bits64 okDig (prim__or_Bits64 okUp okLo)"
    , "      okAll = if allowUnder then prim__or_Bits64 ok0 (eqMask64 w 0x5f5f5f5f5f5f5f5f) else ok0"
    , "  in prim__xor_Bits64 0x8080808080808080 okAll"
    ]
emitSwarPreamble TargetPureString = emptyCode
emitSwarPreamble TargetWasmPacked = emptyCode

emitTargetByteHelpers : BakeTarget -> CodeBuf
emitTargetByteHelpers TargetBufferIO = emptyCode
emitTargetByteHelpers TargetPureString =
  lns 0
    [ "strByteAt : String -> Int -> Bits8"
    , "strByteAt s i = case strUncons (strSubstr i 1 s) of"
    , "  Nothing     => 0"
    , "  Just (c, _) => cast (ord c)"
    ]
emitTargetByteHelpers TargetWasmPacked =
  lns 0
    [ "packedByteAt : Packed -> Int -> Bits8"
    , "packedByteAt p i = case seek i (cursor p) of"
    , "  Left _ => 0"
    , "  Right c => case byte c of"
    , "    Left _       => 0"
    , "    Right (b, _) => b"
    ]

emitConstLitMatch : BakeTarget -> Nat -> List Bits8 -> Int -> CodeBuf
emitConstLitMatch TargetBufferIO ind bytes tokK =
  let l : Int = cast (length bytes)
      okE   = "pure (packTok (pos + " ++ show l ++ ") " ++ show tokK ++ ")"
      failE = "pure (-1)"
  in if l == 2 then
       lns ind
         [ "if pos + 2 <= len"
         , "  then do"
         , "    w <- getBits16 src pos"
         , "    if w == " ++ hex16 (cast (packLeBytes 0 bytes)) ++ " then " ++ okE ++ " else " ++ failE
         , "  else " ++ failE
         ]
     else if l == 3 then
       lns ind
         [ "if pos + 3 <= len"
         , "  then do"
         , "    w <- getBits16 src pos"
         , "    b2 <- getBits8 src (pos + 2)"
         , "    if w == " ++ hex16 (cast (packLeBytes 0 (take 2 bytes))) ++ " && b2 == " ++ show (fromMaybe 0 (head' (drop 2 bytes))) ++ " then " ++ okE ++ " else " ++ failE
         , "  else " ++ failE
         ]
     else if l == 4 then
       lns ind
         [ "if pos + 4 <= len"
         , "  then do"
         , "    w <- getBits32 src pos"
         , "    if w == " ++ hex32 (cast (packLeBytes 0 bytes)) ++ " then " ++ okE ++ " else " ++ failE
         , "  else " ++ failE
         ]
     else if l == 5 then
       lns ind
         [ "if pos + 5 <= len"
         , "  then do"
         , "    w <- getBits32 src pos"
         , "    b4 <- getBits8 src (pos + 4)"
         , "    if w == " ++ hex32 (cast (packLeBytes 0 (take 4 bytes))) ++ " && b4 == " ++ show (fromMaybe 0 (head' (drop 4 bytes))) ++ " then " ++ okE ++ " else " ++ failE
         , "  else " ++ failE
         ]
     else if l == 6 then
       lns ind
         [ "if pos + 6 <= len"
         , "  then do"
         , "    w <- getBits32 src pos"
         , "    w2 <- getBits16 src (pos + 4)"
         , "    if w == " ++ hex32 (cast (packLeBytes 0 (take 4 bytes))) ++ " && w2 == " ++ hex16 (cast (packLeBytes 0 (drop 4 bytes))) ++ " then " ++ okE ++ " else " ++ failE
         , "  else " ++ failE
         ]
     else if l == 7 then
       lns ind
         [ "if pos + 7 <= len"
         , "  then do"
         , "    w <- getBits32 src pos"
         , "    w2 <- getBits16 src (pos + 4)"
         , "    b6 <- getBits8 src (pos + 6)"
         , "    if w == " ++ hex32 (cast (packLeBytes 0 (take 4 bytes))) ++ " && w2 == " ++ hex16 (cast (packLeBytes 0 (take 2 (drop 4 bytes)))) ++ " && b6 == " ++ show (fromMaybe 0 (head' (drop 6 bytes))) ++ " then " ++ okE ++ " else " ++ failE
         , "  else " ++ failE
         ]
     else
       lns ind
         [ "if pos + 8 <= len"
         , "  then do"
         , "    w <- getBits64 src pos"
         , "    if w == " ++ hex64 (packLeBytes 0 bytes) ++ " then " ++ okE ++ " else " ++ failE
         , "  else " ++ failE
         ]
emitConstLitMatch tgt ind bytes tokK =
  let l : Int = cast (length bytes)
      rFn = pureByteReadFn tgt
      checks = map (\(off, bv) => rFn ++ " src (pos + " ++ show off ++ ") == " ++ show bv)
                   (indexListInt 1 (drop 1 bytes))
      cond = case checks of { [] => "True"; xs => fastConcat (intersperse " && " xs) }
  in ln ind ("if pos + " ++ show l ++ " <= len && " ++ cond ++ " then packTok (pos + " ++ show l ++ ") " ++ show tokK ++ " else (-1)")

emitSwarLoopFn : Int -> SwarSelfLoop -> CodeBuf
emitSwarLoopFn s swar =
  let fn = "swarS_" ++ show s
      hdr = lns 0
        [ fn ++ " : Depth -> Depth -> Depth -> Depth -> Buffer -> Int -> Int -> IO Int"
        , fn ++ " _ DZ _ _ _ _ pos = pure pos"
        , fn ++ " dF (DS d2) DZ _ src len pos = " ++ fn ++ " dF d2 dF dF src len pos"
        , fn ++ " dF d2 (DS d1) DZ src len pos = " ++ fn ++ " dF d2 d1 dF src len pos"
        , fn ++ " dF d2 d1 (DS d0) src len pos ="
        ]
      swarBadBody : String -> String -> CodeBuf
      swarBadBody badE byteCond = lns 2
        [ "if pos + 8 <= len"
        , "  then do"
        , "    w <- getBits64 src pos"
        , "    let bad = " ++ badE
        , "    if bad == 0"
        , "      then " ++ fn ++ " dF d2 d1 d0 src len (pos + 8)"
        , "      else pure (pos + firstBadByte64 bad)"
        , "  else if pos < len"
        , "    then do"
        , "      b <- getBits8 src pos"
        , "      if " ++ byteCond
        , "        then " ++ fn ++ " dF d2 d1 d0 src len (pos + 1)"
        , "        else pure pos"
        , "    else pure pos"
        ]
  in hdr <+> case swar of
       SwarNone => ln 2 "pure pos"
       SwarRange lo hi =>
         let loA = splatByte64Const (cast (128 - cast {to = Int} lo))
             hiA = splatByte64Const (cast (127 - cast {to = Int} hi))
         in swarBadBody ("rangeBad64 w " ++ hex64 loA ++ " " ++ hex64 hiA)
                        ("b >= " ++ show lo ++ " && b <= " ++ show hi)
       SwarRangeExcept lo hi e1 me2 =>
         let loA = splatByte64Const (cast (128 - cast {to = Int} lo))
             hiA = splatByte64Const (cast (127 - cast {to = Int} hi))
             sp1 = splatByte64Const e1
             bE = case me2 of
                    Nothing => "prim__or_Bits64 (rangeBad64 w " ++ hex64 loA ++ " " ++ hex64 hiA ++ ") (eqMask64 w " ++ hex64 sp1 ++ ")"
                    Just e2 => "prim__or_Bits64 (rangeBad64 w " ++ hex64 loA ++ " " ++ hex64 hiA ++ ") (prim__or_Bits64 (eqMask64 w " ++ hex64 sp1 ++ ") (eqMask64 w " ++ hex64 (splatByte64Const e2) ++ "))"
             cE = case me2 of
                    Nothing => "b >= " ++ show lo ++ " && b <= " ++ show hi ++ " && b /= " ++ show e1
                    Just e2 => "b >= " ++ show lo ++ " && b <= " ++ show hi ++ " && b /= " ++ show e1 ++ " && b /= " ++ show e2
         in swarBadBody bE cE
       SwarSpace bs =>
         let bCond = byteSetCondExpr "b" bs in
         if memberBS 0x20 bs
           then lns 2
             [ "if pos + 8 <= len"
             , "  then do"
             , "    w <- getBits64 src pos"
             , "    if w == 0x2020202020202020"
             , "      then " ++ fn ++ " dF d2 d1 d0 src len (pos + 8)"
             , "      else do"
             , "        b <- getBits8 src pos"
             , "        if " ++ bCond
             , "          then " ++ fn ++ " dF d2 d1 d0 src len (pos + 1)"
             , "          else pure pos"
             , "  else if pos < len"
             , "    then do"
             , "      b <- getBits8 src pos"
             , "      if " ++ bCond
             , "        then " ++ fn ++ " dF d2 d1 d0 src len (pos + 1)"
             , "        else pure pos"
             , "    else pure pos"
             ]
           else lns 2
             [ "if pos < len"
             , "  then do"
             , "    b <- getBits8 src pos"
             , "    if " ++ bCond
             , "      then " ++ fn ++ " dF d2 d1 d0 src len (pos + 1)"
             , "      else pure pos"
             , "  else pure pos"
             ]
       SwarIdent allowUnder =>
         let bCond = if allowUnder
                       then "(b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95"
                       else "(b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122)"
         in swarBadBody ("identBad64 w " ++ show allowUnder) bCond
       SwarBitSet bs =>
         lns 2
           [ "if pos < len"
           , "  then do"
           , "    b <- getBits8 src pos"
           , "    if " ++ byteSetCondExpr "b" bs
           , "      then " ++ fn ++ " dF d2 d1 d0 src len (pos + 1)"
           , "      else pure pos"
           , "  else pure pos"
           ]

emitSkipWsFn : BakeTarget -> Maybe (Int, ByteSet, SwarSelfLoop) -> CodeBuf
emitSkipWsFn tgt Nothing =
  lns 0
    [ "skipWs : Depth -> " ++ srcParamTy tgt ++ " -> Int -> Int -> " ++ ioWrapTy tgt "Int"
    , "skipWs _ _ _ pos = " ++ retExpr tgt "pos"
    ]
emitSkipWsFn TargetBufferIO (Just (wsSt, wsBS, wsSwar)) =
  let bCond = byteSetCondExpr "b" wsBS in
  if isSwarNone wsSwar
    then lns 0
      [ "skipWsLoop : Depth -> Depth -> Depth -> Depth -> Buffer -> Int -> Int -> IO Int"
      , "skipWsLoop _ DZ _ _ _ _ pos = pure pos"
      , "skipWsLoop dF (DS d2) DZ _ src len pos = skipWsLoop dF d2 dF dF src len pos"
      , "skipWsLoop dF d2 (DS d1) DZ src len pos = skipWsLoop dF d2 d1 dF src len pos"
      , "skipWsLoop dF d2 d1 (DS d0) src len pos ="
      , "  if pos < len"
      , "    then do"
      , "      b <- getBits8 src pos"
      , "      if " ++ bCond ++ " then skipWsLoop dF d2 d1 d0 src len (pos + 1) else pure pos"
      , "    else pure pos"
      , ""
      , "skipWs : Depth -> Buffer -> Int -> Int -> IO Int"
      , "skipWs dF src len pos ="
      , "  if pos >= len then pure pos"
      , "  else do"
      , "    b <- getBits8 src pos"
      , "    if " ++ bCond ++ " then skipWsLoop dF dF dF dF src len (pos + 1) else pure pos"
      ]
    else joinBlocks
      [ emitSwarLoopFn wsSt wsSwar
      , lns 0
          [ "skipWs : Depth -> Buffer -> Int -> Int -> IO Int"
          , "skipWs dF src len pos ="
          , "  if pos >= len then pure pos"
          , "  else do"
          , "    b <- getBits8 src pos"
          , "    if " ++ bCond ++ " then swarS_" ++ show wsSt ++ " dF dF dF dF src len (pos + 1) else pure pos"
          ]
      ]
emitSkipWsFn tgt (Just (_, wsBS, _)) =
  let sTy   = srcParamTy tgt
      bCond = byteSetCondExpr "b" wsBS
      rFn   = pureByteReadFn tgt
  in lns 0
       [ "skipWsLoop : Depth -> Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int"
       , "skipWsLoop _ DZ _ _ _ _ pos = pos"
       , "skipWsLoop dF (DS d2) DZ _ src len pos = skipWsLoop dF d2 dF dF src len pos"
       , "skipWsLoop dF d2 (DS d1) DZ src len pos = skipWsLoop dF d2 d1 dF src len pos"
       , "skipWsLoop dF d2 d1 (DS d0) src len pos ="
       , "  if pos < len"
       , "    then let b = " ++ rFn ++ " src pos"
       , "         in if " ++ bCond ++ " then skipWsLoop dF d2 d1 d0 src len (pos + 1) else pos"
       , "    else pos"
       , ""
       , "skipWs : Depth -> " ++ sTy ++ " -> Int -> Int -> Int"
       , "skipWs dF src len pos ="
       , "  if pos >= len then pos"
       , "  else let b = " ++ rFn ++ " src pos"
       , "       in if " ++ bCond ++ " then skipWsLoop dF dF dF dF src len (pos + 1) else pos"
       ]

emitDfaStateEdges : BakeTarget -> CompiledDfa nTok -> Nat -> String -> String -> String -> String ->
                    List (Int, Int) -> CodeBuf
emitDfaStateEdges tgt dfa ind pVar kExpr eExpr finExpr ed =
  let smallRanges = length ed <= 4 && all (\(cl, _) => length (byteRangesBS (dfaClassSetOf dfa cl)) <= 2) ed in
  if smallRanges
    then emitIfChain ind ed
    else ln ind "case dfaClassOfByte b of"
         <+> joinBufs (map (\(cl, ns) =>
               ln (ind + 2) (show cl ++ " => " ++ edgeTarget ns)) ed)
         <+> ln (ind + 2) ("_ => " ++ finExpr)
  where
    edgeTarget : Int -> String
    edgeTarget ns =
      let ak = dfaAcceptInt dfa ns in
      if ak >= 0 && isNil (stateLiveEdges dfa ns)
        then retExpr tgt ("packTok (" ++ pVar ++ " + 1) " ++ show ak)
        else "dfaS_" ++ show ns ++ " dF d2 d1 d0 src len (" ++ pVar ++ " + 1) " ++ kExpr ++ " " ++ eExpr

    emitIfChain : Nat -> List (Int, Int) -> CodeBuf
    emitIfChain i0 [] = ln i0 finExpr
    emitIfChain i0 ((cl, ns) :: rest) =
      let cond  = byteSetCondExpr "b" (dfaClassSetOf dfa cl)
          callE = edgeTarget ns
      in lns i0 ["if " ++ cond, "  then " ++ callE, "  else"] <+> emitIfChain (i0 + 4) rest

emitDfaStateFn : BakeTarget -> CompiledDfa nTok -> Int -> CodeBuf
emitDfaStateFn tgt dfa s =
  let fn      = "dfaS_" ++ show s
      sTy     = srcParamTy tgt
      rTy     = ioWrapTy tgt "Int"
      accK    = dfaAcceptInt dfa s
      edges   = stateLiveEdges dfa s
      useSwar = (tgt == TargetBufferIO) && not (isSwarNone (dfaSwarOf dfa s))
      hdr     = lns 2
        [ fn ++ " : Depth -> Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> " ++ rTy
        , fn ++ " _ DZ _ _ _ _ _ bestK bestE = " ++ retExpr tgt "if bestK >= 0 then packTok bestE bestK else (-1)"
        , fn ++ " dF (DS d2) DZ _ src len pos bestK bestE = " ++ fn ++ " dF d2 dF dF src len pos bestK bestE"
        , fn ++ " dF d2 (DS d1) DZ src len pos bestK bestE = " ++ fn ++ " dF d2 d1 dF src len pos bestK bestE"
        , fn ++ " dF d2 d1 (DS d0) src len pos bestK bestE ="
        ]
      pVar    = if useSwar then "p1" else "pos"
      kExpr   = if accK >= 0 then show accK else "bestK"
      eExpr   = if accK >= 0 then pVar else "bestE"
      finExpr = if accK >= 0
                  then retExpr tgt ("packTok " ++ pVar ++ " " ++ show accK)
                  else retExpr tgt "if bestK >= 0 then packTok bestE bestK else (-1)"
      ind0    : Nat
      ind0    = if useSwar then 6 else 4
      afterSwar : CodeBuf
      afterSwar = case edges of
        [] => ln ind0 finExpr
        _  =>
          let rdBlk = case tgt of
                TargetBufferIO   => lns (ind0 + 2) ["else do", "  b <- getBits8 src " ++ pVar]
                TargetPureString => ln (ind0 + 2) ("else let b = strByteAt src " ++ pVar ++ " in")
                TargetWasmPacked => ln (ind0 + 2) ("else let b = packedByteAt src " ++ pVar ++ " in")
          in lns ind0 ["if " ++ pVar ++ " >= len", "  then " ++ finExpr]
             <+> rdBlk
             <+> emitDfaStateEdges tgt dfa (ind0 + 4) pVar kExpr eExpr finExpr edges
      body = if useSwar
               then lns 4 ["do", "  p1 <- swarS_" ++ show s ++ " dF dF dF dF src len pos"] <+> afterSwar
               else afterSwar
  in hdr <+> body

emitTableDfaScanner : BakeTarget -> CompiledDfa nTok -> CodeBuf
emitTableDfaScanner tgt dfa =
  let sTy     = srcParamTy tgt
      rTy     = ioWrapTy tgt "Int"
      transSp = mapMaybe (\(i, r) => if r < 0 then Nothing else Just (i, show r)) (indexListInt 0 (toList (transRowOffsets dfa)))
      accKSp  = mapMaybe (\(i, k) => if k < 0 then Nothing else Just (i, show k)) (indexListInt 0 (toList dfa.acceptKind))
      tailBlk = case tgt of
        TargetBufferIO => lns 4
          [ "else do"
          , "  b <- getBits8 src pos"
          , "  let nextOff = dfaTransOff (stOff + cast (dfaClassOfByte b))"
          , "  if nextOff < 0"
          , "    then pure (if bk >= 0 then packTok be bk else (-1))"
          , "    else dfaRunTable dF d2 d1 d0 src len (pos + 1) nextOff bk be"
          ]
        TargetPureString => lns 4
          [ "else let b = strByteAt src pos"
          , "         nextOff = dfaTransOff (stOff + cast (dfaClassOfByte b))"
          , "     in if nextOff < 0 then (if bk >= 0 then packTok be bk else (-1))"
          , "        else dfaRunTable dF d2 d1 d0 src len (pos + 1) nextOff bk be"
          ]
        TargetWasmPacked => lns 4
          [ "else let b = packedByteAt src pos"
          , "         nextOff = dfaTransOff (stOff + cast (dfaClassOfByte b))"
          , "     in if nextOff < 0 then (if bk >= 0 then packTok be bk else (-1))"
          , "        else dfaRunTable dF d2 d1 d0 src len (pos + 1) nextOff bk be"
          ]
  in joinBlocks
       [ emitIntLookupFn "dfaTransOff" "Int" "Int" transSp "(-1)"
       , emitIntLookupFn "dfaAcceptOf" "Int" "Int" accKSp "(-1)"
       , lns 0
           [ "dfaRunTable : Depth -> Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> Int -> " ++ rTy
           , "dfaRunTable _ DZ _ _ _ _ _ _ bestK bestE = " ++ retExpr tgt "if bestK >= 0 then packTok bestE bestK else (-1)"
           , "dfaRunTable dF (DS d2) DZ _ src len pos stOff bestK bestE = dfaRunTable dF d2 dF dF src len pos stOff bestK bestE"
           , "dfaRunTable dF d2 (DS d1) DZ src len pos stOff bestK bestE = dfaRunTable dF d2 d1 dF src len pos stOff bestK bestE"
           , "dfaRunTable dF d2 d1 (DS d0) src len pos stOff bestK bestE ="
           , "  let ak = dfaAcceptOf (div stOff " ++ show dfa.rowStride ++ ")"
           , "      bk = if ak >= 0 then ak else bestK"
           , "      be = if ak >= 0 then pos else bestE"
           , "  in if pos >= len"
           , "    then " ++ retExpr tgt "if bk >= 0 then packTok be bk else (-1)"
           ] <+> tailBlk
       ]

emitScanTokAt : {nTok : Nat} -> BakeTarget -> CompiledDfa nTok -> ByteSet -> Bool -> CodeBuf
emitScanTokAt {nTok} tgt dfa wsBS useDirect =
  let sTy    = srcParamTy tgt
      rTy    = ioWrapTy tgt "Int"
      eofS   = show (cast {to = Int} nTok)
      edges0 = stateLiveEdges dfa dfa.startState
      leadCall : Int -> String
      leadCall t =
        let ak  = dfaAcceptInt dfa t
            aeS = if ak >= 0 then "(pos + 1)" else "(-1)"
        in if useDirect
             then "dfaS_" ++ show t ++ " dF dF dF dF src len (pos + 1) " ++ intLit ak ++ " " ++ aeS
             else "dfaRunTable dF dF dF dF src len (pos + 1) " ++ show (t * dfa.rowStride) ++ " " ++ intLit ak ++ " " ++ aeS
      classifyEdge : (SnocList CodeBuf, SnocList (Int, Int)) -> (Int, Int) -> (SnocList CodeBuf, SnocList (Int, Int))
      classifyEdge (arms, wide) (cl, nextS) =
        let bs = dfaClassSetOf dfa cl in
        if not (isEmptyBS (interBS bs wsBS)) && isEmptyBS (diffBS bs wsBS)
          then (arms, wide)
          else
            let ak    = dfaAcceptInt dfa nextS
                outs  = stateLiveEdges dfa nextS
                bList = byteListBS bs
            in if ak >= 0 && isNil outs && length bList <= 16
                 then (arms <+> foldl (\a, b => a :< ln 4 (show b ++ " => " ++ retExpr tgt ("packTok (pos + 1) " ++ show ak))) [<] bList, wide)
                 else case (bList, traceLinearLit dfa 7 nextS [<]) of
                        ([b0], Just (tailBs, litK)) =>
                          (arms :< (ln 4 (show b0 ++ " =>") <+> emitConstLitMatch tgt 6 (b0 :: tailBs) litK), wide)
                        _ =>
                          if length bList <= 16
                            then let cS = leadCall nextS in
                                 (arms <+> foldl (\a, b => a :< ln 4 (show b ++ " => " ++ cS)) [<] bList, wide)
                            else (arms, wide :< (cl, nextS))
      classRes   = foldl classifyEdge ([<], [<]) edges0
      directBufs = fst classRes
      wideEdges  = snd classRes <>> []
      byteFnHdr  = lns 0
        [ "scanTokByte : Depth -> " ++ sTy ++ " -> Int -> Int -> Bits8 -> " ++ rTy
        , "scanTokByte dF src len pos b ="
        , "  case b of"
        ]
      defBlk = case wideEdges of
        [] => ln 4 ("_ => " ++ retExpr tgt "(-1)")
        _  => ln 4 "_ => case dfaClassOfByte b of"
              <+> joinBufs (map (\(cl, ns) => ln 6 (show cl ++ " => " ++ leadCall ns)) wideEdges)
              <+> ln 6 ("_ => " ++ retExpr tgt "(-1)")
      byteFn = byteFnHdr <+> joinBufs (directBufs <>> []) <+> defBlk
      wsCond = byteSetCondExpr "b" wsBS
      wsCond1 = byteSetCondExpr "b1" wsBS
      hasWs  = not (isEmptyBS wsBS)
      tokAtFn = case tgt of
        TargetBufferIO =>
          if hasWs
            then lns 0
              [ "scanTokAt : Depth -> Buffer -> Int -> Int -> IO Int"
              , "scanTokAt dF src len pos ="
              , "  if pos >= len"
              , "    then pure (packTok pos " ++ eofS ++ ")"
              , "    else do"
              , "      b <- getBits8 src pos"
              , "      scanTokByte dF src len pos b"
              , ""
              , "scanSkipAndTok : Depth -> Buffer -> Int -> Int -> IO Int"
              , "scanSkipAndTok dF src len pos ="
              , "  if pos >= len"
              , "    then pure (packTok pos " ++ eofS ++ ")"
              , "    else do"
              , "      b <- getBits8 src pos"
              , "      if " ++ wsCond
              , "        then if pos + 1 >= len"
              , "          then pure (packTok (pos + 1) " ++ eofS ++ ")"
              , "          else do"
              , "            b1 <- getBits8 src (pos + 1)"
              , "            if " ++ wsCond1
              , "              then do"
              , "                p2 <- skipWs dF src len (pos + 2)"
              , "                scanTokAt dF src len p2"
              , "              else scanTokByte dF src len (pos + 1) b1"
              , "        else scanTokByte dF src len pos b"
              , ""
              , "scanSkipAndTokCtx : Depth -> Buffer -> Int -> Buffer -> Int -> IO Int"
              , "scanSkipAndTokCtx dF src len ctx pos ="
              , "  if pos >= len"
              , "    then do"
              , "      setInt64 ctx 0 (cast pos)"
              , "      pure (packTok pos " ++ eofS ++ ")"
              , "    else do"
              , "      b <- getBits8 src pos"
              , "      if " ++ wsCond
              , "        then if pos + 1 >= len"
              , "          then do"
              , "            setInt64 ctx 0 (cast (pos + 1))"
              , "            pure (packTok (pos + 1) " ++ eofS ++ ")"
              , "          else do"
              , "            b1 <- getBits8 src (pos + 1)"
              , "            if " ++ wsCond1
              , "              then do"
              , "                p2 <- skipWs dF src len (pos + 2)"
              , "                setInt64 ctx 0 (cast p2)"
              , "                scanTokAt dF src len p2"
              , "              else do"
              , "                setInt64 ctx 0 (cast (pos + 1))"
              , "                scanTokByte dF src len (pos + 1) b1"
              , "        else do"
              , "          setInt64 ctx 0 (cast pos)"
              , "          scanTokByte dF src len pos b"
              ]
            else lns 0
              [ "scanTokAt : Depth -> Buffer -> Int -> Int -> IO Int"
              , "scanTokAt dF src len pos ="
              , "  if pos >= len"
              , "    then pure (packTok pos " ++ eofS ++ ")"
              , "    else do"
              , "      b <- getBits8 src pos"
              , "      scanTokByte dF src len pos b"
              , ""
              , "scanSkipAndTok : Depth -> Buffer -> Int -> Int -> IO Int"
              , "scanSkipAndTok = scanTokAt"
              , ""
              , "scanSkipAndTokCtx : Depth -> Buffer -> Int -> Buffer -> Int -> IO Int"
              , "scanSkipAndTokCtx dF src len ctx pos = do"
              , "  setInt64 ctx 0 (cast pos)"
              , "  scanTokAt dF src len pos"
              ]
        TargetPureString => lns 0
          [ "scanTokAt : Depth -> String -> Int -> Int -> Int"
          , "scanTokAt dF src len pos ="
          , "  if pos >= len then packTok pos " ++ eofS
          , "  else scanTokByte dF src len pos (strByteAt src pos)"
          ]
        TargetWasmPacked => lns 0
          [ "scanTokAt : Depth -> Packed -> Int -> Int -> Int"
          , "scanTokAt dF src len pos ="
          , "  if pos >= len then packTok pos " ++ eofS
          , "  else scanTokByte dF src len pos (packedByteAt src pos)"
          ]
  in joinBlocks [byteFn, tokAtFn]

emitScanNextFns : {nTok : Nat} -> BakeTarget -> Bool -> CodeBuf
emitScanNextFns {nTok} TargetBufferIO False =
  lns 0
    [ "scanNext : Depth -> Buffer -> Int -> Int -> IO Int"
    , "scanNext dF src len pos = scanSkipAndTok dF src len pos"
    , ""
    , "scanNextCtx : Depth -> Buffer -> Int -> Buffer -> Int -> IO Int"
    , "scanNextCtx dF src len ctx pos = scanSkipAndTokCtx dF src len ctx pos"
    ]
emitScanNextFns {nTok} TargetBufferIO True =
  let nTokS = show (cast {to = Int} nTok) in
  lns 0
    [ "scanNextLoop : Depth -> Depth -> Depth -> Buffer -> Int -> Int -> IO Int"
    , "scanNextLoop _ DZ _ _ _ _ = pure (-1)"
    , "scanNextLoop dF (DS dH) DZ src len pos = scanNextLoop dF dH dF src len pos"
    , "scanNextLoop dF dH (DS dL) src len pos = do"
    , "  pk <- scanSkipAndTok dF src len pos"
    , "  if pk < 0"
    , "    then pure (-1)"
    , "    else let k = tokKindOf pk"
    , "         in if k < " ++ nTokS ++ " && tokKindIsSkip k"
    , "              then scanNextLoop dF dH dL src len (tokEndOf pk)"
    , "              else pure pk"
    , ""
    , "scanNext : Depth -> Buffer -> Int -> Int -> IO Int"
    , "scanNext dF src len pos = scanNextLoop dF dF dF src len pos"
    , ""
    , "scanNextCtxLoop : Depth -> Depth -> Depth -> Buffer -> Int -> Buffer -> Int -> IO Int"
    , "scanNextCtxLoop _ DZ _ _ _ _ _ = pure (-1)"
    , "scanNextCtxLoop dF (DS dH) DZ src len ctx pos = scanNextCtxLoop dF dH dF src len ctx pos"
    , "scanNextCtxLoop dF dH (DS dL) src len ctx pos = do"
    , "  p0 <- skipWs dF src len pos"
    , "  pk <- scanTokAt dF src len p0"
    , "  if pk < 0"
    , "    then pure (-1)"
    , "    else let k = tokKindOf pk"
    , "         in if k < " ++ nTokS ++ " && tokKindIsSkip k"
    , "              then scanNextCtxLoop dF dH dL src len ctx (tokEndOf pk)"
    , "              else do"
    , "                setInt64 ctx 0 (cast p0)"
    , "                pure pk"
    , ""
    , "scanNextCtx : Depth -> Buffer -> Int -> Buffer -> Int -> IO Int"
    , "scanNextCtx dF src len ctx pos = scanNextCtxLoop dF dF dF src len ctx pos"
    ]
emitScanNextFns {nTok} tgt False =
  let sTy = srcParamTy tgt in
  lns 0
    [ "scanNext : Depth -> " ++ sTy ++ " -> Int -> Int -> Int"
    , "scanNext dF src len pos = scanTokAt dF src len (skipWs dF src len pos)"
    , ""
    , "scanNextSpan : Depth -> " ++ sTy ++ " -> Int -> Int -> (Int, Int, Int)"
    , "scanNextSpan dF src len pos ="
    , "  let p0 = skipWs dF src len pos"
    , "      pk = scanTokAt dF src len p0"
    , "  in if pk < 0 then (-1, p0, p0) else (tokKindOf pk, p0, tokEndOf pk)"
    ]
emitScanNextFns {nTok} tgt True =
  let sTy   = srcParamTy tgt
      nTokS = show (cast {to = Int} nTok)
  in lns 0
       [ "scanNextSpanLoop : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> (Int, Int, Int)"
       , "scanNextSpanLoop _ DZ _ _ _ p = (-1, p, p)"
       , "scanNextSpanLoop dF (DS dH) DZ src len pos = scanNextSpanLoop dF dH dF src len pos"
       , "scanNextSpanLoop dF dH (DS dL) src len pos ="
       , "  let p0 = skipWs dF src len pos"
       , "      pk = scanTokAt dF src len p0"
       , "  in if pk < 0 then (-1, p0, p0)"
       , "     else let k = tokKindOf pk; e = tokEndOf pk"
       , "          in if k < " ++ nTokS ++ " && tokKindIsSkip k"
       , "               then scanNextSpanLoop dF dH dL src len e"
       , "               else (k, p0, e)"
       , ""
       , "scanNextSpan : Depth -> " ++ sTy ++ " -> Int -> Int -> (Int, Int, Int)"
       , "scanNextSpan dF src len pos = scanNextSpanLoop dF dF dF src len pos"
       , ""
       , "scanNext : Depth -> " ++ sTy ++ " -> Int -> Int -> Int"
       , "scanNext dF src len pos ="
       , "  let (k, _, e) = scanNextSpan dF src len pos"
       , "  in if k < 0 then (-1) else packTok e k"
       ]

emitFusedScanner : {nTok : Nat} -> BakeTarget -> CompiledDfa nTok -> CodeBuf
emitFusedScanner {nTok} tgt dfa =
  let clsList   = toList dfa.classOfByte
      defCls    = mostFreqByte clsList
      clsSparse = mapMaybe (\(i, c) => if c == defCls then Nothing else Just (i, show c)) (indexListInt 0 clsList)
      mFastWs   = findFastWsState dfa
      mWsId     = map (\(w, _, _) => w) mFastWs
      wsBS      = case mFastWs of { Nothing => emptyBS; Just (_, bs, _) => bs }
      otherSkip = hasOtherSkipState dfa mWsId
      useDirect = dfa.nStates <= 128
      swarSts   = if useDirect && tgt == TargetBufferIO
                    then mapMaybe (\sf =>
                           let si = finToInt sf
                               isWs = case mWsId of { Nothing => False; Just w => si == w }
                               sw = index sf dfa.swarLoops
                           in if isWs || isSwarNone sw then Nothing else Just (si, sw))
                         (allFinsList dfa.nStates)
                    else []
      dfaBlk    = if useDirect
                    then ln 0 "mutual" <+> joinBlocks (map (\sf => emitDfaStateFn tgt dfa (finToInt sf)) (allFinsList dfa.nStates))
                    else emitTableDfaScanner tgt dfa
      skipToks  = mapMaybe (\sf => let k = index sf dfa.acceptKind in if k >= 0 && index sf dfa.acceptIsSkip then Just (cast {to = Int} k, the Int 1) else Nothing) (allFinsList dfa.nStates)
      skipFnBlk = if otherSkip
                    then emitIntLookupFn "tokKindIsSkip" "Int" "Bool" (map (\(k, _) => (k, "True")) (dedupIntPairs skipToks)) "False"
                    else emptyCode
  in joinBlocks
       [ emitIntLookupFn "dfaClassOfByte" "Bits8" "Bits8" clsSparse (show defCls)
       , emitSkipWsFn tgt mFastWs
       , joinBlocks (map (\(si, sw) => emitSwarLoopFn si sw) swarSts)
       , dfaBlk
       , emitScanTokAt tgt dfa wsBS useDirect
       , skipFnBlk
       , emitScanNextFns {nTok} tgt otherSkip
       ]

------------------------------------------------------------------------------
-- Action Helpers (`ActionHdt1` & `ActionCustom`)
------------------------------------------------------------------------------

emitHdt1Preamble : BakeTarget -> Maybe (String, String, Sha256Digest) -> CodeBuf
emitHdt1Preamble TargetBufferIO mLark =
  let sha = case mLark of { Nothing => zeroSha256; Just (_, _, dig) => dig } in
  lns 0
    [ "hdt1ShaW0 : Bits64"
    , "hdt1ShaW0 = " ++ hex64 sha.w0
    , "hdt1ShaW1 : Bits64"
    , "hdt1ShaW1 = " ++ hex64 sha.w1
    , "hdt1ShaW2 : Bits64"
    , "hdt1ShaW2 = " ++ hex64 sha.w2
    , "hdt1ShaW3 : Bits64"
    , "hdt1ShaW3 = " ++ hex64 sha.w3
    , ""
    , "emitHdt1 : Buffer -> IORef Buffer -> Bits32 -> Bits32 -> Bits32 -> Bits32 -> IO ()"
    , "emitHdt1 ctx evRef tagId aux s e = do"
    , "  cnt <- getInt64 ctx 16"
    , "  cap <- getInt64 ctx 24"
    , "  buf0 <- readIORef evRef"
    , "  buf <- if cnt >= cap"
    , "           then do"
    , "             let newCap = if cap < 64 then 64 else cap + cap"
    , "             Just nb <- newBuffer (prim__shl_Int (cast newCap) 4)"
    , "               | Nothing => pure buf0"
    , "             when (cnt > 0) (copyData buf0 0 (prim__shl_Int (cast cnt) 4) nb 0)"
    , "             writeIORef evRef nb"
    , "             setInt64 ctx 24 newCap"
    , "             pure nb"
    , "           else pure buf0"
    , "  cap1 <- getInt64 ctx 24"
    , "  when (cnt < cap1) $ do"
    , "    let off = prim__shl_Int (cast cnt) 4"
    , "    setBits32 buf off tagId"
    , "    setBits32 buf (off + 4) aux"
    , "    setBits32 buf (off + 8) s"
    , "    setBits32 buf (off + 12) e"
    , "    setInt64 ctx 16 (cnt + 1)"
    , ""
    , "finalizeHdt1 : Buffer -> IORef Buffer -> Buffer -> Int -> IO (Maybe (Buffer, Int))"
    , "finalizeHdt1 ctx evRef srcBuf srcLen = do"
    , "  cnt64 <- getInt64 ctx 16"
    , "  let cnt : Int = cast cnt64"
    , "  let safeSrc = if srcLen < 0 then 0 else srcLen"
    , "  let evBytes = prim__shl_Int cnt 4"
    , "  let totalBytes = 48 + evBytes + safeSrc"
    , "  Just outBuf <- newBuffer totalBytes"
    , "    | Nothing => pure Nothing"
    , "  setBits32 outBuf 0 0x31544448"
    , "  setBits32 outBuf 4 1"
    , "  setBits64 outBuf 8 hdt1ShaW0"
    , "  setBits64 outBuf 16 hdt1ShaW1"
    , "  setBits64 outBuf 24 hdt1ShaW2"
    , "  setBits64 outBuf 32 hdt1ShaW3"
    , "  setBits32 outBuf 40 (cast cnt)"
    , "  setBits32 outBuf 44 (cast safeSrc)"
    , "  evBuf <- readIORef evRef"
    , "  when (evBytes > 0) (copyData evBuf 0 evBytes outBuf 48)"
    , "  when (safeSrc > 0) (copyData srcBuf 0 safeSrc outBuf (48 + evBytes))"
    , "  pure (Just (outBuf, totalBytes))"
    ]
emitHdt1Preamble TargetPureString _ = emptyCode
emitHdt1Preamble TargetWasmPacked _ = emptyCode

emitCustomHelpers : BakeTarget -> CustomActionSpec -> CodeBuf
emitCustomHelpers tgt spec =
  let baseBlk = case tgt of
        TargetBufferIO => lns 0
          [ "readInt64BufGo : Depth -> Buffer -> Int -> Int -> Int64 -> Bool -> IO Int64"
          , "readInt64BufGo DZ _ _ _ acc neg = pure (if neg then negate acc else acc)"
          , "readInt64BufGo (DS d) buf pos end acc neg ="
          , "  if pos < end"
          , "    then do"
          , "      b <- getBits8 buf pos"
          , "      if b >= 48 && b <= 57"
          , "        then readInt64BufGo d buf (pos + 1) end (acc * 10 + cast (b - 48)) neg"
          , "        else pure (if neg then negate acc else acc)"
          , "    else pure (if neg then negate acc else acc)"
          , ""
          , "readInt64Buf : Buffer -> Int -> Int -> IO Int64"
          , "readInt64Buf buf s e ="
          , "  if s >= e then pure 0"
          , "  else do"
          , "    b0 <- getBits8 buf s"
          , "    let d = makeDepth64 1"
          , "    if b0 == 45"
          , "      then readInt64BufGo d buf (s + 1) e 0 True"
          , "      else if b0 == 43"
          , "        then readInt64BufGo d buf (s + 1) e 0 False"
          , "        else readInt64BufGo d buf s e 0 False"
          , ""
          , "readStrBuf : Buffer -> Int -> Int -> IO String"
          , "readStrBuf buf s e = if e <= s then pure \"\" else getString buf s (e - s)"
          ]
        TargetPureString => lns 0
          [ "readInt64StrGo : Depth -> String -> Int -> Int -> Int64 -> Bool -> Int64"
          , "readInt64StrGo DZ _ _ _ acc neg = if neg then negate acc else acc"
          , "readInt64StrGo (DS d) src pos end acc neg ="
          , "  if pos < end"
          , "    then let b = strByteAt src pos"
          , "         in if b >= 48 && b <= 57 then readInt64StrGo d src (pos + 1) end (acc * 10 + cast (b - 48)) neg"
          , "            else if neg then negate acc else acc"
          , "    else if neg then negate acc else acc"
          , ""
          , "readInt64Str : String -> Int -> Int -> Int64"
          , "readInt64Str src s e ="
          , "  if s >= e then 0"
          , "  else let b0 = strByteAt src s; d = makeDepth64 1"
          , "       in if b0 == 45 then readInt64StrGo d src (s + 1) e 0 True"
          , "          else if b0 == 43 then readInt64StrGo d src (s + 1) e 0 False"
          , "          else readInt64StrGo d src s e 0 False"
          , ""
          , "readStrSlice : String -> Int -> Int -> String"
          , "readStrSlice src s e = if e <= s then \"\" else strSubstr s (e - s) src"
          ]
        TargetWasmPacked => lns 0
          [ "readInt64PackedGo : Depth -> Packed -> Int -> Int -> Int64 -> Bool -> Int64"
          , "readInt64PackedGo DZ _ _ _ acc neg = if neg then negate acc else acc"
          , "readInt64PackedGo (DS d) src pos end acc neg ="
          , "  if pos < end"
          , "    then let b = packedByteAt src pos"
          , "         in if b >= 48 && b <= 57 then readInt64PackedGo d src (pos + 1) end (acc * 10 + cast (b - 48)) neg"
          , "            else if neg then negate acc else acc"
          , "    else if neg then negate acc else acc"
          , ""
          , "readInt64Packed : Packed -> Int -> Int -> Int64"
          , "readInt64Packed src s e ="
          , "  if s >= e then 0"
          , "  else let b0 = packedByteAt src s; d = makeDepth64 1"
          , "       in if b0 == 45 then readInt64PackedGo d src (s + 1) e 0 True"
          , "          else if b0 == 43 then readInt64PackedGo d src (s + 1) e 0 False"
          , "          else readInt64PackedGo d src s e 0 False"
          ]
      extra = if trim spec.extraDecls == "" then emptyCode else ln 0 spec.extraDecls
  in joinBlocks [baseBlk, extra]

customStateTyOf : FlatGrammar nTok -> CustomActionSpec -> FlatRuleState nTok gN -> String
customStateTyOf flat spec st =
  if st.origRule < flat.origRuleCount
    then let t = trim (spec.stateTy st.origRule) in if t == "" then "()" else t
    else "()"

applyBranchActionExpr : FlatGrammar nTok -> CustomActionSpec -> Nat -> Nat -> List String -> String
applyBranchActionExpr flat spec origRule origBranch argVars =
  if origRule >= flat.origRuleCount then "()"
  else let fn = trim (spec.branchAction origRule origBranch) in
       if fn == "" then "()"
       else case argVars of
              [] => "(" ++ fn ++ ")"
              xs => "(" ++ fn ++ ") " ++ fastConcat (intersperse " " xs)

reduceTag32 : Nat -> Bits32
reduceTag32 r = prim__or_Bits32 0x80000000 (cast r)

------------------------------------------------------------------------------
-- Mode B: Tier-0A Fused Pull-Lex Direct Parser Codegen (Top-Level Small Helpers)
------------------------------------------------------------------------------

-- Data-only continuation describing how a sequence finishes (ZERO closures!).
data FusedEnd
  = FEndReturn
  | FEndTailCall String
  | FEndLedCall String Int
  | FEndHdt1Reduce Nat Nat String (Maybe String) -- origR, origB, startByteVar, Just ledCallPrefix | Nothing
  | FEndCustomReduce Nat Nat (Maybe String)      -- origR, origB, Just ledCallPrefix | Nothing

isFusedSimpleReturn : FusedEnd -> Bool
isFusedSimpleReturn FEndReturn                 = True
isFusedSimpleReturn (FEndTailCall _)           = False
isFusedSimpleReturn (FEndLedCall _ _)          = False
isFusedSimpleReturn (FEndHdt1Reduce _ _ _ _)   = False
isFusedSimpleReturn (FEndCustomReduce _ _ _)   = False

emitFusedRecFinish : BakeTarget -> Nat -> String -> String -> FusedEnd -> CodeBuf
emitFusedRecFinish tgt ind kV eV FEndReturn =
  ln ind (retExpr tgt ("packTok " ++ eV ++ " " ++ kV))
emitFusedRecFinish _ ind kV eV (FEndTailCall pfx) =
  ln ind (pfx ++ " " ++ kV ++ " " ++ eV)
emitFusedRecFinish _ ind kV eV (FEndLedCall pfx oBr) =
  ln ind (pfx ++ " " ++ kV ++ " " ++ eV ++ " " ++ show oBr)
emitFusedRecFinish tgt ind kV eV (FEndHdt1Reduce _ _ _ _) =
  ln ind (retExpr tgt ("packTok " ++ eV ++ " " ++ kV))
emitFusedRecFinish tgt ind kV eV (FEndCustomReduce _ _ _) =
  ln ind (retExpr tgt ("packTok " ++ eV ++ " " ++ kV))

-- Helper: sort & deduplicate small Int lists and emit compact range condition `(x >= lo && x <= hi)`.
insertSortedInt : Int -> List Int -> List Int
insertSortedInt x [] = [x]
insertSortedInt x (y :: ys) =
  if x < y then x :: y :: ys
  else if x == y then y :: ys
  else y :: insertSortedInt x ys

groupIntRuns : List Int -> List (Int, Int)
groupIntRuns [] = []
groupIntRuns (x :: xs) = go x x xs [<]
  where
    go : Int -> Int -> List Int -> SnocList (Int, Int) -> List (Int, Int)
    go lo hi [] acc = (acc :< (lo, hi)) <>> []
    go lo hi (y :: ys) acc =
      if y == hi + 1 then go lo y ys acc else go y y ys (acc :< (lo, hi))

intSetCondExpr : String -> List Int -> String
intSetCondExpr v xs =
  let sorted = foldl (flip insertSortedInt) [] xs
      runs   = groupIntRuns sorted
      fmt : (Int, Int) -> String
      fmt (lo, hi) =
        if lo == hi then v ++ " == " ++ show lo
        else "(" ++ v ++ " >= " ++ show lo ++ " && " ++ v ++ " <= " ++ show hi ++ ")"
  in case runs of
       [] => "False"
       rs => "(" ++ fastConcat (intersperse " || " (map fmt rs)) ++ ")"

-- Resolve trivial non-Pratt single-call alias states (e.g. `parseS_3 -> parseS_5`).
resolveAliasTarget : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                     AnalysisResult nTok g.nStates -> Nat -> StateId g.nStates -> StateId g.nStates
resolveAliasTarget _ _ Z sid = sid
resolveAliasTarget g an (S fuel) sid =
  let sf = finOf sid in
  if index sf an.isPrattState then sid
  else case (index sf g.states).branches of
         [br] => case br.rhs of
                   [SymCall u] => if u == sid then sid else resolveAliasTarget g an fuel u
                   _           => sid
         _ => sid

-- Single-token leaf branches of a non-Pratt state (safe to inline directly before `SymCall`).
leafToksOfState : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                  AnalysisResult nTok g.nStates -> StateId g.nStates -> List Int
leafToksOfState g an sid =
  let sf = finOf sid in
  if index sf an.isPrattState then []
  else
    let stRec  = index sf g.states
        paired = zipBranches stRec.branches (index sf an.branchPredict)
        pick : (FlatBranch nTok g.nStates, BitMask nTok) -> Maybe Int
        pick (br, pm) = case br.rhs of
          [SymTok tid] =>
            case toFins pm of
              [f] => if f == finOf tid then Just (intOf tid) else Nothing
              _   => Nothing
          _ => Nothing
    in mapMaybe pick paired

-- Pratt single-token `nud` leaf fast-path info: `Just (nudTok, origBr, ledToks)` when a Pratt
-- state has a single-token `nud` branch (e.g. `EInt`) and a non-empty `led` dispatch set.
prattLeafFastInfo : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                    AnalysisResult nTok g.nStates -> StateId g.nStates -> Maybe (Int, Int, List Int)
prattLeafFastInfo g an sid =
  let sf = finOf sid in
  if not (index sf an.isPrattState) then Nothing
  else
    let stRec  = index sf g.states
        paired = zipBranches stRec.branches (index sf an.branchPredict)
        pickNud : (FlatBranch nTok g.nStates, BitMask nTok) -> Maybe (Int, Int)
        pickNud (br, pm) = case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of
          Just _ => Nothing
          Nothing => case br.rhs of
            [SymTok tid] =>
              case toFins pm of
                [f] => if f == finOf tid then Just (intOf tid, cast br.origBranch) else Nothing
                _   => Nothing
            _ => Nothing
        ledMask = foldl (\m, (br, _) =>
                    case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of
                      Just (_, suf) => union m (bakeLedFirst an.nullableState an.firstState suf)
                      Nothing       => m) emptyMask paired
        ledKs   = map finToInt (toFins ledMask)
    in case (mapMaybe pickNud paired, ledKs) of
         ([(k0, oBr)], (_ :: _)) => Just (k0, oBr, ledKs)
         _                       => Nothing

-- Emit a linear sequence of `FlatSym`s for Tier-0A Fused `ActionRecognize` (all 3 targets).
emitFusedRecSeq : {nTok : Nat} -> BakeTarget -> (g : FlatGrammar nTok) ->
                  AnalysisResult nTok g.nStates ->
                  Bool -> Maybe Int -> Nat -> Nat -> String -> String ->
                  List (FlatSym nTok g.nStates) -> FusedEnd -> CodeBuf
emitFusedRecSeq tgt _ _ _ _ ind _ kV eV [] endSpec = emitFusedRecFinish tgt ind kV eV endSpec
emitFusedRecSeq tgt g an allowInl kf ind step kV eV (sym :: rest) endSpec =
  let pkV = "pk" ++ show step
      kN  = "k" ++ show step
      eN  = "e" ++ show step
      isIO = tgt == TargetBufferIO
      tailRet = isNil rest && isFusedSimpleReturn endSpec
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             consumeBlk : Nat -> CodeBuf
             consumeBlk i0 =
               if isIO then
                 if tailRet
                   then ln i0 ("scanNext dF src len " ++ eV)
                   else lns i0
                          [ pkV ++ " <- scanNext dF src len " ++ eV
                          , "if " ++ pkV ++ " < 0"
                          , "  then pure (-1)"
                          , "  else do"
                          , "    let " ++ kN ++ " = tokKindOf " ++ pkV
                          , "    let " ++ eN ++ " = tokEndOf " ++ pkV
                          ] <+> emitFusedRecSeq tgt g an allowInl Nothing (i0 + 4) (S step) kN eN rest endSpec
               else
                 if tailRet
                   then ln i0 ("scanNext dF src len " ++ eV)
                   else lns i0
                          [ "let " ++ pkV ++ " = scanNext dF src len " ++ eV
                          , "in if " ++ pkV ++ " < 0 then (-1)"
                          , "   else let " ++ kN ++ " = tokKindOf " ++ pkV
                          , "            " ++ eN ++ " = tokEndOf " ++ pkV ++ " in"
                          ] <+> emitFusedRecSeq tgt g an allowInl Nothing (i0 + 4) (S step) kN eN rest endSpec
         in if skipC then consumeBlk ind
            else if isIO
              then lns ind ["if " ++ kV ++ " == " ++ show wantK, "  then do"]
                   <+> consumeBlk (ind + 4)
                   <+> ln (ind + 2) "else pure (-1)"
              else lns ind ["if " ++ kV ++ " == " ++ show wantK, "  then"]
                   <+> consumeBlk (ind + 4)
                   <+> ln (ind + 2) "else (-1)"
       SymCall rawTarget =>
         let target   = resolveAliasTarget g an 8 rawTarget
             tFin     = finOf target
             tRec     = index tFin g.states
             tIdx     = finToInt tFin
             isTPratt = index tFin an.isPrattState
             callE    = if not isTPratt && stateHasSelfTail tRec
                          then "parseLoop_" ++ show tIdx ++ " dF nh nl dF dF src len " ++ kV ++ " " ++ eV
                          else "parseS_" ++ show tIdx ++ " dF nh nl src len " ++ kV ++ " " ++ eV
             leaves   = leafToksOfState g an target
             mPrattL  = prattLeafFastInfo g an target
             emitAfterBind : Nat -> Bool -> String -> CodeBuf
             emitAfterBind i0 nextInl bindRhs =
               lns i0
                 [ pkV ++ " <- " ++ bindRhs
                 , "if " ++ pkV ++ " < 0"
                 , "  then pure (-1)"
                 , "  else do"
                 , "    let " ++ kN ++ " = tokKindOf " ++ pkV
                 , "    let " ++ eN ++ " = tokEndOf " ++ pkV
                 ] <+> emitFusedRecSeq tgt g an nextInl Nothing (i0 + 4) (S step) kN eN rest endSpec
         in if tailRet
              then ln ind callE
              else if isIO then
                if allowInl && length rest <= 2 then
                  case (leaves, mPrattL) of
                    ((_ :: _), _) =>
                      lns ind ["if " ++ intSetCondExpr kV leaves, "  then do"]
                      <+> emitAfterBind (ind + 4) False ("scanNext dF src len " ++ eV)
                      <+> ln (ind + 2) "else do"
                      <+> emitAfterBind (ind + 4) False callE
                    ([], Just (nudK, oBr, ledKs)) =>
                      let tmpV = "pt" ++ show step in
                      lns ind
                        [ "if " ++ kV ++ " == " ++ show nudK
                        , "  then do"
                        , "    " ++ tmpV ++ " <- scanNext dF src len " ++ eV
                        , "    if " ++ tmpV ++ " < 0"
                        , "      then pure (-1)"
                        , "      else do"
                        , "        let " ++ kN ++ " = tokKindOf " ++ tmpV
                        , "        let " ++ eN ++ " = tokEndOf " ++ tmpV
                        , "        if " ++ intSetCondExpr kN ledKs
                        , "          then do"
                        ]
                      <+> emitAfterBind (ind + 12) False
                            ("parsePrattLed_" ++ show tIdx ++ " dF nh nl dF dF src len " ++ kN ++ " " ++ eN ++ " " ++ show oBr)
                      <+> ln (ind + 10) "else do"
                      <+> emitFusedRecSeq tgt g an False Nothing (ind + 12) (S step) kN eN rest endSpec
                      <+> ln (ind + 2) "else do"
                      <+> emitAfterBind (ind + 4) False callE
                    ([], Nothing) => emitAfterBind ind allowInl callE
                else emitAfterBind ind allowInl callE
              else
                let rhsE = case leaves of
                      (_ :: _) => "if " ++ intSetCondExpr kV leaves ++ " then scanNext dF src len " ++ eV ++ " else " ++ callE
                      []       => callE
                in lns ind
                     [ "let " ++ pkV ++ " = " ++ rhsE
                     , "in if " ++ pkV ++ " < 0 then (-1)"
                     , "   else let " ++ kN ++ " = tokKindOf " ++ pkV
                     , "            " ++ eN ++ " = tokEndOf " ++ pkV ++ " in"
                     ] <+> emitFusedRecSeq tgt g an allowInl Nothing (ind + 4) (S step) kN eN rest endSpec
       SymGuard pos mask =>
         let cond = emitGuardCondExpr pos kV mask in
         if isIO
           then lns ind ["if " ++ cond, "  then do"]
                <+> emitFusedRecSeq tgt g an allowInl kf (ind + 4) (S step) kV eV rest endSpec
                <+> ln (ind + 2) "else pure (-1)"
           else lns ind ["if " ++ cond, "  then"]
                <+> emitFusedRecSeq tgt g an allowInl kf (ind + 4) (S step) kV eV rest endSpec
                <+> ln (ind + 2) "else (-1)"
       SymControl _ => emitFusedRecSeq tgt g an allowInl kf ind step kV eV rest endSpec

-- Emit a linear sequence of `FlatSym`s for Tier-0A Fused `ActionHdt1` (`TargetBufferIO`).
emitFusedHdt1SeqIO : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                     Maybe Int -> Nat -> Nat -> String -> String ->
                     List (FlatSym nTok g.nStates) -> FusedEnd -> CodeBuf
emitFusedHdt1SeqIO _ _ ind _ kV eV [] endSpec = case endSpec of
  FEndHdt1Reduce origR origB sbV mLed =>
    let tailL = case mLed of
                  Nothing    => "pure (packTok " ++ eV ++ " " ++ kV ++ ")"
                  Just ledPx => ledPx ++ " " ++ kV ++ " " ++ eV ++ " " ++ sbV ++ " " ++ show (cast {to = Int} origB)
    in lns ind
         [ "eb64 <- getInt64 ctx 8"
         , "let sb32 : Bits32 = cast " ++ sbV
         , "let eb32 : Bits32 = if eb64 < " ++ sbV ++ " then sb32 else cast eb64"
         , "emitHdt1 ctx evRef " ++ hex32 (reduceTag32 origR) ++ " " ++ show (cast {to = Int} origB) ++ " sb32 eb32"
         , tailL
         ]
  FEndReturn               => ln ind ("pure (packTok " ++ eV ++ " " ++ kV ++ ")")
  FEndTailCall _           => ln ind ("pure (packTok " ++ eV ++ " " ++ kV ++ ")")
  FEndLedCall _ _          => ln ind ("pure (packTok " ++ eV ++ " " ++ kV ++ ")")
  FEndCustomReduce _ _ _   => ln ind ("pure (packTok " ++ eV ++ " " ++ kV ++ ")")
emitFusedHdt1SeqIO g kf ind step kV eV (sym :: rest) endSpec =
  let pkV = "pk" ++ show step
      kN  = "k" ++ show step
      eN  = "e" ++ show step
      sV  = "ts" ++ show step
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             consumeBlk : Nat -> CodeBuf
             consumeBlk i0 =
               lns i0
                 [ sV ++ " <- getInt64 ctx 0"
                 , "emitHdt1 ctx evRef " ++ show wantK ++ " 0 (cast " ++ sV ++ ") (cast " ++ eV ++ ")"
                 , "setInt64 ctx 8 (cast " ++ eV ++ ")"
                 , pkV ++ " <- scanNextCtx dF src len ctx " ++ eV
                 , "if " ++ pkV ++ " < 0"
                 , "  then pure (-1)"
                 , "  else do"
                 , "    let " ++ kN ++ " = tokKindOf " ++ pkV
                 , "    let " ++ eN ++ " = tokEndOf " ++ pkV
                 ] <+> emitFusedHdt1SeqIO g Nothing (i0 + 4) (S step) kN eN rest endSpec
         in if skipC then consumeBlk ind
            else lns ind ["if " ++ kV ++ " == " ++ show wantK, "  then do"]
                 <+> consumeBlk (ind + 4)
                 <+> ln (ind + 2) "else pure (-1)"
       SymCall target =>
         let callE = "parseS_" ++ show (intOf target) ++ " dF nh nl src len ctx evRef " ++ kV ++ " " ++ eV in
         lns ind
           [ pkV ++ " <- " ++ callE
           , "if " ++ pkV ++ " < 0"
           , "  then pure (-1)"
           , "  else do"
           , "    let " ++ kN ++ " = tokKindOf " ++ pkV
           , "    let " ++ eN ++ " = tokEndOf " ++ pkV
           ] <+> emitFusedHdt1SeqIO g Nothing (ind + 4) (S step) kN eN rest endSpec
       SymGuard pos mask =>
         lns ind ["if " ++ emitGuardCondExpr pos kV mask, "  then do"]
         <+> emitFusedHdt1SeqIO g kf (ind + 4) (S step) kV eV rest endSpec
         <+> ln (ind + 2) "else pure (-1)"
       SymControl _ => emitFusedHdt1SeqIO g kf ind step kV eV rest endSpec

-- Emit a linear sequence of `FlatSym`s for Tier-0A Fused `ActionHdt1` (Pure targets).
emitFusedHdt1SeqPure : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                       Maybe Int -> Nat -> Nat ->
                       String -> String -> String -> String -> String ->
                       List (FlatSym nTok g.nStates) -> FusedEnd -> CodeBuf
emitFusedHdt1SeqPure _ _ ind _ kV sV eV leV evV [] endSpec = case endSpec of
  FEndHdt1Reduce origR origB sbV mLed =>
    let evTuple = "(" ++ hex32 (reduceTag32 origR) ++ ", " ++ show (cast {to = Int} origB) ++ ", cast " ++ sbV ++ ", cast (if " ++ leV ++ " < " ++ sbV ++ " then " ++ sbV ++ " else " ++ leV ++ "))"
        nextEv  = "(" ++ evV ++ " :< " ++ evTuple ++ ")"
    in case mLed of
         Nothing    => ln ind ("Just (" ++ kV ++ ", " ++ sV ++ ", " ++ eV ++ ", " ++ leV ++ ", " ++ nextEv ++ ")")
         Just ledPx => ln ind (ledPx ++ " " ++ kV ++ " " ++ sV ++ " " ++ eV ++ " " ++ leV ++ " " ++ sbV ++ " " ++ show (cast {to = Int} origB) ++ " " ++ nextEv)
  FEndReturn             => ln ind ("Just (" ++ kV ++ ", " ++ sV ++ ", " ++ eV ++ ", " ++ leV ++ ", " ++ evV ++ ")")
  FEndTailCall _         => ln ind ("Just (" ++ kV ++ ", " ++ sV ++ ", " ++ eV ++ ", " ++ leV ++ ", " ++ evV ++ ")")
  FEndLedCall _ _        => ln ind ("Just (" ++ kV ++ ", " ++ sV ++ ", " ++ eV ++ ", " ++ leV ++ ", " ++ evV ++ ")")
  FEndCustomReduce _ _ _ => ln ind ("Just (" ++ kV ++ ", " ++ sV ++ ", " ++ eV ++ ", " ++ leV ++ ", " ++ evV ++ ")")
emitFusedHdt1SeqPure g kf ind step kV sV eV leV evV (sym :: rest) endSpec =
  let kN  = "k" ++ show step
      sN  = "s" ++ show step
      eN  = "e" ++ show step
      leN = "le" ++ show step
      evN = "ev" ++ show step
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             consumeBlk : Nat -> CodeBuf
             consumeBlk i0 =
               lns i0
                 [ "let " ++ evN ++ " = " ++ evV ++ " :< (" ++ show wantK ++ ", 0, cast " ++ sV ++ ", cast " ++ eV ++ ")"
                 , "    (" ++ kN ++ ", " ++ sN ++ ", " ++ eN ++ ") = scanNextSpan dF src len " ++ eV
                 , "in if " ++ kN ++ " < 0 then Nothing else"
                 ] <+> emitFusedHdt1SeqPure g Nothing (i0 + 2) (S step) kN sN eN eV evN rest endSpec
         in if skipC then consumeBlk ind
            else lns ind ["if " ++ kV ++ " == " ++ show wantK, "  then"]
                 <+> consumeBlk (ind + 4)
                 <+> ln (ind + 2) "else Nothing"
       SymCall target =>
         let callE = "parseS_" ++ show (intOf target) ++ " dF nh nl src len " ++ kV ++ " " ++ sV ++ " " ++ eV ++ " " ++ leV ++ " " ++ evV in
         lns ind
           [ "case " ++ callE ++ " of"
           , "  Nothing => Nothing"
           , "  Just (" ++ kN ++ ", " ++ sN ++ ", " ++ eN ++ ", " ++ leN ++ ", " ++ evN ++ ") =>"
           ] <+> emitFusedHdt1SeqPure g Nothing (ind + 4) (S step) kN sN eN leN evN rest endSpec
       SymGuard pos mask =>
         lns ind ["if " ++ emitGuardCondExpr pos kV mask ++ " then"]
         <+> emitFusedHdt1SeqPure g kf (ind + 2) (S step) kV sV eV leV evV rest endSpec
         <+> ln ind "else Nothing"
       SymControl _ => emitFusedHdt1SeqPure g kf ind step kV sV eV leV evV rest endSpec

isUnitCustomState : {nTok : Nat} -> (g : FlatGrammar nTok) -> AnalysisResult nTok g.nStates ->
                    CustomActionSpec -> Fin g.nStates -> Bool
isUnitCustomState g an spec stFin =
  not (index stFin an.isPrattState) && customStateTyOf g spec (index stFin g.states) == "()"

-- Emit a linear sequence of `FlatSym`s for Tier-0A Fused `ActionCustom` (`TargetBufferIO`).
emitFusedCustomSeqIO : {nTok : Nat} -> (g : FlatGrammar nTok) -> AnalysisResult nTok g.nStates ->
                       CustomActionSpec -> Bool ->
                       Maybe Int -> Nat -> Nat -> String -> String ->
                       SnocList String -> List (FlatSym nTok g.nStates) -> FusedEnd -> CodeBuf
emitFusedCustomSeqIO g _ spec isUnit _ ind _ kV eV args [] endSpec =
  if isUnit
    then case endSpec of
           FEndCustomReduce _ _ Nothing => ln ind ("pure (packTok " ++ eV ++ " " ++ kV ++ ")")
           FEndReturn                   => ln ind ("pure (packTok " ++ eV ++ " " ++ kV ++ ")")
           FEndTailCall pfx             => ln ind (pfx ++ " " ++ kV ++ " " ++ eV)
           FEndCustomReduce _ _ (Just _) => ln ind "pure (-1)"
           FEndLedCall _ _              => ln ind "pure (-1)"
           FEndHdt1Reduce _ _ _ _       => ln ind "pure (-1)"
    else case endSpec of
           FEndCustomReduce origR origB mLed =>
             let valE = applyBranchActionExpr g spec origR origB (args <>> []) in
             case mLed of
               Nothing    => lns ind ["setInt64 ctx 8 (cast (packTok " ++ eV ++ " " ++ kV ++ "))", "pure (Just (" ++ valE ++ "))"]
               Just ledPx => ln ind (ledPx ++ " " ++ kV ++ " " ++ eV ++ " " ++ show (cast {to = Int} origB) ++ " (" ++ valE ++ ")")
           FEndReturn               => ln ind "pure Nothing"
           FEndTailCall _           => ln ind "pure Nothing"
           FEndLedCall _ _          => ln ind "pure Nothing"
           FEndHdt1Reduce _ _ _ _   => ln ind "pure Nothing"
emitFusedCustomSeqIO g an spec isUnit kf ind step kV eV args (sym :: rest) endSpec =
  let pkV      = "pk" ++ show step
      kN       = "k" ++ show step
      eN       = "e" ++ show step
      vN       = "v" ++ show step
      failExpr = if isUnit then "pure (-1)" else "pure Nothing"
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             tRaw  = trim (spec.tokExpr (natOf tid))
             consumeBlk : Nat -> CodeBuf
             consumeBlk i0 =
               let tokLines : List String
                   tokLines =
                     if tRaw == "" then []
                     else
                       [ "tokS64 <- getInt64 ctx 0"
                       , "let tokS : Int = cast tokS64"
                       , "let tokE : Int = " ++ eV
                       , "let buf : Buffer = src"
                       , vN ++ " <- (" ++ tRaw ++ ")"
                       ]
                   argItem = if tRaw == "" then "()" else vN
               in lns i0
                    (tokLines ++
                      [ pkV ++ " <- scanNextCtx dF src len ctx " ++ eV
                      , "if " ++ pkV ++ " < 0"
                      , "  then " ++ failExpr
                      , "  else do"
                      , "    let " ++ kN ++ " = tokKindOf " ++ pkV
                      , "    let " ++ eN ++ " = tokEndOf " ++ pkV
                      ]) <+> emitFusedCustomSeqIO g an spec isUnit Nothing (i0 + 4) (S step) kN eN (args :< argItem) rest endSpec
         in if skipC then consumeBlk ind
            else lns ind ["if " ++ kV ++ " == " ++ show wantK, "  then do"]
                 <+> consumeBlk (ind + 4)
                 <+> ln (ind + 2) ("else " ++ failExpr)
       SymCall target =>
         let callE   = "parseS_" ++ show (intOf target) ++ " dF nh nl src len ctx " ++ kV ++ " " ++ eV
             tIsUnit = isUnitCustomState g an spec (finOf target)
             isTailUnit = case (isUnit, tIsUnit, rest, endSpec) of
               (True, True, [], FEndCustomReduce _ _ Nothing) => True
               (True, True, [], FEndReturn)                   => True
               _                                              => False
         in if isTailUnit
              then ln ind callE
              else if tIsUnit
                then lns ind
                       [ pkV ++ " <- " ++ callE
                       , "if " ++ pkV ++ " < 0"
                       , "  then " ++ failExpr
                       , "  else do"
                       , "    let " ++ kN ++ " = tokKindOf " ++ pkV
                       , "    let " ++ eN ++ " = tokEndOf " ++ pkV
                       ] <+> emitFusedCustomSeqIO g an spec isUnit Nothing (ind + 4) (S step) kN eN (args :< "()") rest endSpec
                else lns ind
                       [ "Just " ++ vN ++ " <- " ++ callE
                       , "  | Nothing => " ++ failExpr
                       , pkV ++ " <- getInt64 ctx 8"
                       , "let " ++ kN ++ " = tokKindOf (cast " ++ pkV ++ ")"
                       , "let " ++ eN ++ " = tokEndOf (cast " ++ pkV ++ ")"
                       ] <+> emitFusedCustomSeqIO g an spec isUnit Nothing ind (S step) kN eN (args :< vN) rest endSpec
       SymGuard pos mask =>
         lns ind ["if " ++ emitGuardCondExpr pos kV mask, "  then do"]
         <+> emitFusedCustomSeqIO g an spec isUnit kf (ind + 4) (S step) kV eV args rest endSpec
         <+> ln (ind + 2) ("else " ++ failExpr)
       SymControl _ => emitFusedCustomSeqIO g an spec isUnit kf ind step kV eV args rest endSpec

-- Emit a linear sequence of `FlatSym`s for Tier-0A Fused `ActionCustom` (Pure targets).
emitFusedCustomSeqPure : {nTok : Nat} -> (g : FlatGrammar nTok) -> CustomActionSpec ->
                         Maybe Int -> Nat -> Nat -> String -> String -> String ->
                         SnocList String -> List (FlatSym nTok g.nStates) -> FusedEnd -> CodeBuf
emitFusedCustomSeqPure g spec _ ind _ kV sV eV args [] endSpec = case endSpec of
  FEndCustomReduce origR origB mLed =>
    let valE = applyBranchActionExpr g spec origR origB (args <>> []) in
    case mLed of
      Nothing    => ln ind ("Just (" ++ kV ++ ", " ++ sV ++ ", " ++ eV ++ ", " ++ valE ++ ")")
      Just ledPx => ln ind (ledPx ++ " " ++ kV ++ " " ++ sV ++ " " ++ eV ++ " " ++ show (cast {to = Int} origB) ++ " (" ++ valE ++ ")")
  FEndReturn               => ln ind "Nothing"
  FEndTailCall _           => ln ind "Nothing"
  FEndLedCall _ _          => ln ind "Nothing"
  FEndHdt1Reduce _ _ _ _   => ln ind "Nothing"
emitFusedCustomSeqPure g spec kf ind step kV sV eV args (sym :: rest) endSpec =
  let kN = "k" ++ show step
      sN = "s" ++ show step
      eN = "e" ++ show step
      vN = "v" ++ show step
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             tRaw  = trim (spec.tokExpr (natOf tid))
             tExpr = if tRaw == "" then "()" else tRaw
             consumeBlk : Nat -> CodeBuf
             consumeBlk i0 =
               lns i0
                 [ "let tokS = " ++ sV
                 , "    tokE = " ++ eV
                 , "    " ++ vN ++ " = (" ++ tExpr ++ ")"
                 , "    (" ++ kN ++ ", " ++ sN ++ ", " ++ eN ++ ") = scanNextSpan dF src len " ++ eV
                 , "in if " ++ kN ++ " < 0 then Nothing else"
                 ] <+> emitFusedCustomSeqPure g spec Nothing (i0 + 2) (S step) kN sN eN (args :< vN) rest endSpec
         in if skipC then consumeBlk ind
            else lns ind ["if " ++ kV ++ " == " ++ show wantK, "  then"]
                 <+> consumeBlk (ind + 4)
                 <+> ln (ind + 2) "else Nothing"
       SymCall target =>
         let callE = "parseS_" ++ show (intOf target) ++ " dF nh nl src len " ++ kV ++ " " ++ sV ++ " " ++ eV in
         lns ind
           [ "case " ++ callE ++ " of"
           , "  Nothing => Nothing"
           , "  Just (" ++ kN ++ ", " ++ sN ++ ", " ++ eN ++ ", " ++ vN ++ ") =>"
           ] <+> emitFusedCustomSeqPure g spec Nothing (ind + 4) (S step) kN sN eN (args :< vN) rest endSpec
       SymGuard pos mask =>
         lns ind ["if " ++ emitGuardCondExpr pos kV mask ++ " then"]
         <+> emitFusedCustomSeqPure g spec kf (ind + 2) (S step) kV sV eV args rest endSpec
         <+> ln ind "else Nothing"
       SymControl _ => emitFusedCustomSeqPure g spec kf ind step kV sV eV args rest endSpec

-- Top-level Tier-0A Fused `ActionRecognize` state emitter.
emitFusedRecState : {nTok : Nat} -> BakeTarget -> (g : FlatGrammar nTok) ->
                    AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitFusedRecState {nTok} tgt g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      sTy    = srcParamTy tgt
      rTy    = ioWrapTy tgt "Int"
      eofKey : Int = cast nTok
      isIO   = tgt == TargetBufferIO
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
      wrapDo : Nat -> CodeBuf -> CodeBuf
      wrapDo i0 body = if isIO then ln i0 "do" <+> body else body
      bInd   : Nat
      bInd   = if isIO then 2 else 0
  in if index stFin an.isPrattState then
       let ledFn = "parsePrattLed_" ++ show stIdx
           nuds  = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds  = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           mkNudArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNudArm (br, pm) =
             let ks = branchDispatchKeys eofKey br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = FEndLedCall (ledFn ++ " dF nh nl dF dF src len") (cast br.origBranch)
                 body = wrapDo 0 (emitFusedRecSeq tgt g an True kf bInd 0 "curTok" "tokE" core endS)
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
           mkLedArm : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLedArm (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = FEndLedCall (ledFn ++ " dF nh nl lh ll src len") (cast br.origBranch)
                 runBlk : Nat -> CodeBuf
                 runBlk i0 = wrapDo i0 (emitFusedRecSeq tgt g an True kf (if isIO then i0 + 2 else i0) 0 "curTok" "tokE" core endS)
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => runBlk 0
                          Just cond => lns 0 ["if " ++ cond, "  then"] <+> runBlk 4 <+> ln 2 ("else " ++ retExpr tgt "packTok tokE curTok")
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
           nudFn = lns 2
             [ fnName ++ " : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> " ++ rTy
             , fnName ++ " _ DZ _ _ _ _ _ = " ++ retExpr tgt "(-1)"
             , fnName ++ " dF (DS nh) DZ src len curTok tokE = " ++ fnName ++ " dF nh dF src len curTok tokE"
             , fnName ++ " dF nh (DS nl) src len curTok tokE ="
             ] <+> emitKeyDispatch False 4 "curTok" rTy (retExpr tgt "(-1)") (map mkNudArm nuds)
           ledFnBlk = lns 2
             [ ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> " ++ rTy
             , ledFn ++ " _ _ _ DZ _ _ _ curTok tokE _ = " ++ retExpr tgt "packTok tokE curTok"
             , ledFn ++ " dF nh nl (DS lh) DZ src len curTok tokE lastBr = " ++ ledFn ++ " dF nh nl lh dF src len curTok tokE lastBr"
             , ledFn ++ " dF nh nl lh (DS ll) src len curTok tokE lastBr ="
             ] <+> emitKeyDispatch False 4 "curTok" rTy (retExpr tgt "packTok tokE curTok") (map mkLedArm leds)
       in joinBlocks [nudFn, ledFnBlk]
     else if stateHasSelfTail stRec then
       let loopFn = "parseLoop_" ++ show stIdx
           mkLpArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkLpArm (br, pm) =
             let ks = branchDispatchKeys eofKey br pm
                 kf = singleKey ks
                 body = case splitSelfTailCall stRec.stateId br.rhs of
                          Just pref => wrapDo 0 (emitFusedRecSeq tgt g an True kf bInd 0 "curTok" "tokE" pref (FEndTailCall (loopFn ++ " dF nh nl lh ll src len")))
                          Nothing   => wrapDo 0 (emitFusedRecSeq tgt g an True kf bInd 0 "curTok" "tokE" br.rhs FEndReturn)
             in MkDispatchArm ks ("lp_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
       in joinBlocks
            [ lns 2
                [ fnName ++ " : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> " ++ rTy
                , fnName ++ " _ DZ _ _ _ _ _ = " ++ retExpr tgt "(-1)"
                , fnName ++ " dF (DS nh) DZ src len curTok tokE = " ++ fnName ++ " dF nh dF src len curTok tokE"
                , fnName ++ " dF nh (DS nl) src len curTok tokE = " ++ loopFn ++ " dF nh nl dF dF src len curTok tokE"
                ]
            , lns 2
                [ loopFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> " ++ rTy
                , loopFn ++ " _ _ _ DZ _ _ _ _ _ = " ++ retExpr tgt "(-1)"
                , loopFn ++ " dF nh nl (DS lh) DZ src len curTok tokE = " ++ loopFn ++ " dF nh nl lh dF src len curTok tokE"
                , loopFn ++ " dF nh nl lh (DS ll) src len curTok tokE ="
                ] <+> emitKeyDispatch False 4 "curTok" rTy (retExpr tgt "(-1)") (map mkLpArm paired)
            ]
     else
       let hdr = lns 2
             [ fnName ++ " : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> " ++ rTy
             , fnName ++ " _ DZ _ _ _ _ _ = " ++ retExpr tgt "(-1)"
             , fnName ++ " dF (DS nh) DZ src len curTok tokE = " ++ fnName ++ " dF nh dF src len curTok tokE"
             , fnName ++ " dF nh (DS nl) src len curTok tokE ="
             ]
       in case paired of
            [(br, _)] => hdr <+> wrapDo 4 (emitFusedRecSeq tgt g an True Nothing (if isIO then 6 else 4) 0 "curTok" "tokE" br.rhs FEndReturn)
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys eofKey br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (wrapDo 0 (emitFusedRecSeq tgt g an True kf bInd 0 "curTok" "tokE" br.rhs FEndReturn))
              in hdr <+> emitKeyDispatch False 4 "curTok" rTy (retExpr tgt "(-1)") (map mkArm paired)

-- Top-level Tier-0A Fused `ActionHdt1` state emitter (`TargetBufferIO`).
emitFusedHdt1StateIO : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                       AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitFusedHdt1StateIO {nTok} g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      eofKey : Int = cast nTok
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
  in if index stFin an.isPrattState then
       let ledFn = "parsePrattLed_" ++ show stIdx
           nuds  = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds  = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           mkNud : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNud (br, pm) =
             let ks = branchDispatchKeys eofKey br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = FEndHdt1Reduce br.origRule br.origBranch "sb0" (Just (ledFn ++ " dF nh nl dF dF src len ctx evRef"))
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                  (ln 0 "do" <+> emitFusedHdt1SeqIO g kf 2 0 "curTok" "tokE" core endS)
           mkLed : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLed (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = FEndHdt1Reduce br.origRule br.origBranch "sb0" (Just (ledFn ++ " dF nh nl lh ll src len ctx evRef"))
                 runBlk : Nat -> CodeBuf
                 runBlk i0 = ln i0 "do" <+> emitFusedHdt1SeqIO g kf (i0 + 2) 0 "curTok" "tokE" core endS
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => runBlk 0
                          Just cond => lns 0 ["if " ++ cond, "  then"] <+> runBlk 4 <+> ln 2 "else pure (packTok tokE curTok)"
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
       in joinBlocks
            [ lns 2
                [ fnName ++ " : Depth -> Depth -> Depth -> Buffer -> Int -> Buffer -> IORef Buffer -> Int -> Int -> IO Int"
                , fnName ++ " _ DZ _ _ _ _ _ _ _ = pure (-1)"
                , fnName ++ " dF (DS nh) DZ src len ctx evRef curTok tokE = " ++ fnName ++ " dF nh dF src len ctx evRef curTok tokE"
                , fnName ++ " dF nh (DS nl) src len ctx evRef curTok tokE = do"
                , "  sb0 <- getInt64 ctx 0"
                ] <+> emitKeyDispatch True 4 "curTok" "IO Int" "pure (-1)" (map mkNud nuds)
            , lns 2
                [ ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> Buffer -> Int -> Buffer -> IORef Buffer -> Int -> Int -> Int64 -> Int -> IO Int"
                , ledFn ++ " _ _ _ DZ _ _ _ _ _ curTok tokE _ _ = pure (packTok tokE curTok)"
                , ledFn ++ " dF nh nl (DS lh) DZ src len ctx evRef curTok tokE sb0 lastBr = " ++ ledFn ++ " dF nh nl lh dF src len ctx evRef curTok tokE sb0 lastBr"
                , ledFn ++ " dF nh nl lh (DS ll) src len ctx evRef curTok tokE sb0 lastBr ="
                ] <+> emitKeyDispatch False 4 "curTok" "IO Int" "pure (packTok tokE curTok)" (map mkLed leds)
            ]
     else
       let hdr = lns 2
             [ fnName ++ " : Depth -> Depth -> Depth -> Buffer -> Int -> Buffer -> IORef Buffer -> Int -> Int -> IO Int"
             , fnName ++ " _ DZ _ _ _ _ _ _ _ = pure (-1)"
             , fnName ++ " dF (DS nh) DZ src len ctx evRef curTok tokE = " ++ fnName ++ " dF nh dF src len ctx evRef curTok tokE"
             , fnName ++ " dF nh (DS nl) src len ctx evRef curTok tokE = do"
             , "  sb0 <- getInt64 ctx 0"
             ]
       in case paired of
            [(br, _)] => hdr <+> emitFusedHdt1SeqIO g Nothing 4 0 "curTok" "tokE" br.rhs (FEndHdt1Reduce br.origRule br.origBranch "sb0" Nothing)
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys eofKey br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (ln 0 "do" <+> emitFusedHdt1SeqIO g kf 2 0 "curTok" "tokE" br.rhs (FEndHdt1Reduce br.origRule br.origBranch "sb0" Nothing))
              in hdr <+> emitKeyDispatch True 4 "curTok" "IO Int" "pure (-1)" (map mkArm paired)

-- Top-level Tier-0A Fused `ActionHdt1` state emitter (Pure targets).
emitFusedHdt1StatePure : {nTok : Nat} -> BakeTarget -> (g : FlatGrammar nTok) ->
                         AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitFusedHdt1StatePure {nTok} tgt g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      sTy    = srcParamTy tgt
      eofKey : Int = cast nTok
      retTy  = "Maybe (Int, Int, Int, Int, SnocList (Bits32, Bits32, Bits32, Bits32))"
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
  in if index stFin an.isPrattState then
       let ledFn = "parsePrattLed_" ++ show stIdx
           nuds  = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds  = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           mkNud : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNud (br, pm) =
             let ks = branchDispatchKeys eofKey br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = FEndHdt1Reduce br.origRule br.origBranch "tokS" (Just (ledFn ++ " dF nh nl dF dF src len"))
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                  (emitFusedHdt1SeqPure g kf 0 0 "curTok" "tokS" "tokE" "lastE" "evs" core endS)
           mkLed : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLed (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = FEndHdt1Reduce br.origRule br.origBranch "sb0" (Just (ledFn ++ " dF nh nl lh ll src len"))
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => emitFusedHdt1SeqPure g kf 0 0 "curTok" "tokS" "tokE" "lastE" "evs" core endS
                          Just cond => lns 0 ["if " ++ cond ++ " then"]
                                       <+> emitFusedHdt1SeqPure g kf 2 0 "curTok" "tokS" "tokE" "lastE" "evs" core endS
                                       <+> ln 0 "else Just (curTok, tokS, tokE, lastE, evs)"
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
       in joinBlocks
            [ lns 2
                [ fnName ++ " : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> Int -> SnocList (Bits32, Bits32, Bits32, Bits32) -> " ++ retTy
                , fnName ++ " _ DZ _ _ _ _ _ _ _ _ = Nothing"
                , fnName ++ " dF (DS nh) DZ src len curTok tokS tokE lastE evs = " ++ fnName ++ " dF nh dF src len curTok tokS tokE lastE evs"
                , fnName ++ " dF nh (DS nl) src len curTok tokS tokE lastE evs ="
                ] <+> emitKeyDispatch False 4 "curTok" retTy "Nothing" (map mkNud nuds)
            , lns 2
                [ ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> SnocList (Bits32, Bits32, Bits32, Bits32) -> " ++ retTy
                , ledFn ++ " _ _ _ DZ _ _ _ curTok tokS tokE lastE _ _ evs = Just (curTok, tokS, tokE, lastE, evs)"
                , ledFn ++ " dF nh nl (DS lh) DZ src len curTok tokS tokE lastE sb0 lastBr evs = " ++ ledFn ++ " dF nh nl lh dF src len curTok tokS tokE lastE sb0 lastBr evs"
                , ledFn ++ " dF nh nl lh (DS ll) src len curTok tokS tokE lastE sb0 lastBr evs ="
                ] <+> emitKeyDispatch False 4 "curTok" retTy "Just (curTok, tokS, tokE, lastE, evs)" (map mkLed leds)
            ]
     else
       let hdr = lns 2
             [ fnName ++ " : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> Int -> SnocList (Bits32, Bits32, Bits32, Bits32) -> " ++ retTy
             , fnName ++ " _ DZ _ _ _ _ _ _ _ _ = Nothing"
             , fnName ++ " dF (DS nh) DZ src len curTok tokS tokE lastE evs = " ++ fnName ++ " dF nh dF src len curTok tokS tokE lastE evs"
             , fnName ++ " dF nh (DS nl) src len curTok tokS tokE lastE evs ="
             ]
       in case paired of
            [(br, _)] => hdr <+> emitFusedHdt1SeqPure g Nothing 4 0 "curTok" "tokS" "tokE" "lastE" "evs" br.rhs (FEndHdt1Reduce br.origRule br.origBranch "tokS" Nothing)
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys eofKey br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (emitFusedHdt1SeqPure g kf 0 0 "curTok" "tokS" "tokE" "lastE" "evs" br.rhs (FEndHdt1Reduce br.origRule br.origBranch "tokS" Nothing))
              in hdr <+> emitKeyDispatch False 4 "curTok" retTy "Nothing" (map mkArm paired)

-- Top-level Tier-0A Fused `ActionCustom` state emitter (`TargetBufferIO`).
emitFusedCustomStateIO : {nTok : Nat} -> CustomActionSpec -> (g : FlatGrammar nTok) ->
                         AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitFusedCustomStateIO {nTok} spec g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      eofKey : Int = cast nTok
      valTy  = customStateTyOf g spec stRec
      isUnit = isUnitCustomState g an spec stFin
      retTy  = if isUnit then "IO Int" else "IO (Maybe (" ++ valTy ++ "))"
      failE  = if isUnit then "pure (-1)" else "pure Nothing"
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
  in if index stFin an.isPrattState then
       let ledFn = "parsePrattLed_" ++ show stIdx
           nuds  = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds  = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           mkNud : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNud (br, pm) =
             let ks = branchDispatchKeys eofKey br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = FEndCustomReduce br.origRule br.origBranch (Just (ledFn ++ " dF nh nl dF dF src len ctx"))
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                  (ln 0 "do" <+> emitFusedCustomSeqIO g an spec False kf 2 0 "curTok" "tokE" [<] core endS)
           mkLed : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLed (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = FEndCustomReduce br.origRule br.origBranch (Just (ledFn ++ " dF nh nl lh ll src len ctx"))
                 runBlk : Nat -> CodeBuf
                 runBlk i0 = ln i0 "do" <+> emitFusedCustomSeqIO g an spec False kf (i0 + 2) 0 "curTok" "tokE" ([<] :< "lhsVal") core endS
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => runBlk 0
                          Just cond => lns 0 ["if " ++ cond, "  then"] <+> runBlk 4
                                       <+> lns 2 ["else do", "  setInt64 ctx 8 (cast (packTok tokE curTok))", "  pure (Just lhsVal)"]
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
           retLhs = "do { setInt64 ctx 8 (cast (packTok tokE curTok)); pure (Just lhsVal) }"
       in joinBlocks
            [ lns 2
                [ fnName ++ " : Depth -> Depth -> Depth -> Buffer -> Int -> Buffer -> Int -> Int -> " ++ retTy
                , fnName ++ " _ DZ _ _ _ _ _ _ = pure Nothing"
                , fnName ++ " dF (DS nh) DZ src len ctx curTok tokE = " ++ fnName ++ " dF nh dF src len ctx curTok tokE"
                , fnName ++ " dF nh (DS nl) src len ctx curTok tokE ="
                ] <+> emitKeyDispatch False 4 "curTok" retTy "pure Nothing" (map mkNud nuds)
            , lns 2
                [ ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> Buffer -> Int -> Buffer -> Int -> Int -> Int -> (" ++ valTy ++ ") -> " ++ retTy
                , ledFn ++ " _ _ _ DZ _ _ _ ctx curTok tokE _ lhsVal = " ++ retLhs
                , ledFn ++ " dF nh nl (DS lh) DZ src len ctx curTok tokE lastBr lhsVal = " ++ ledFn ++ " dF nh nl lh dF src len ctx curTok tokE lastBr lhsVal"
                , ledFn ++ " dF nh nl lh (DS ll) src len ctx curTok tokE lastBr lhsVal ="
                ] <+> emitKeyDispatch False 4 "curTok" retTy retLhs (map mkLed leds)
            ]
     else
       let hdr = lns 2
             [ fnName ++ " : Depth -> Depth -> Depth -> Buffer -> Int -> Buffer -> Int -> Int -> " ++ retTy
             , fnName ++ " _ DZ _ _ _ _ _ _ = " ++ failE
             , fnName ++ " dF (DS nh) DZ src len ctx curTok tokE = " ++ fnName ++ " dF nh dF src len ctx curTok tokE"
             , fnName ++ " dF nh (DS nl) src len ctx curTok tokE ="
             ]
       in case paired of
            [(br, _)] => hdr <+> ln 4 "do" <+> emitFusedCustomSeqIO g an spec isUnit Nothing 6 0 "curTok" "tokE" [<] br.rhs (FEndCustomReduce br.origRule br.origBranch Nothing)
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys eofKey br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (ln 0 "do" <+> emitFusedCustomSeqIO g an spec isUnit kf 2 0 "curTok" "tokE" [<] br.rhs (FEndCustomReduce br.origRule br.origBranch Nothing))
              in hdr <+> emitKeyDispatch False 4 "curTok" retTy failE (map mkArm paired)

-- Top-level Tier-0A Fused `ActionCustom` state emitter (Pure targets).
emitFusedCustomStatePure : {nTok : Nat} -> BakeTarget -> CustomActionSpec -> (g : FlatGrammar nTok) ->
                           AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitFusedCustomStatePure {nTok} tgt spec g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      sTy    = srcParamTy tgt
      eofKey : Int = cast nTok
      valTy  = customStateTyOf g spec stRec
      retTy  = "Maybe (Int, Int, Int, " ++ valTy ++ ")"
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
  in if index stFin an.isPrattState then
       let ledFn = "parsePrattLed_" ++ show stIdx
           nuds  = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds  = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           mkNud : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNud (br, pm) =
             let ks = branchDispatchKeys eofKey br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = FEndCustomReduce br.origRule br.origBranch (Just (ledFn ++ " dF nh nl dF dF src len"))
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                  (emitFusedCustomSeqPure g spec kf 0 0 "curTok" "tokS" "tokE" [<] core endS)
           mkLed : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLed (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = FEndCustomReduce br.origRule br.origBranch (Just (ledFn ++ " dF nh nl lh ll src len"))
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => emitFusedCustomSeqPure g spec kf 0 0 "curTok" "tokS" "tokE" ([<] :< "lhsVal") core endS
                          Just cond => lns 0 ["if " ++ cond ++ " then"]
                                       <+> emitFusedCustomSeqPure g spec kf 2 0 "curTok" "tokS" "tokE" ([<] :< "lhsVal") core endS
                                       <+> ln 0 "else Just (curTok, tokS, tokE, lhsVal)"
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
       in joinBlocks
            [ lns 2
                [ fnName ++ " : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> " ++ retTy
                , fnName ++ " _ DZ _ _ _ _ _ _ = Nothing"
                , fnName ++ " dF (DS nh) DZ src len curTok tokS tokE = " ++ fnName ++ " dF nh dF src len curTok tokS tokE"
                , fnName ++ " dF nh (DS nl) src len curTok tokS tokE ="
                ] <+> emitKeyDispatch False 4 "curTok" retTy "Nothing" (map mkNud nuds)
            , lns 2
                [ ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> Int -> (" ++ valTy ++ ") -> " ++ retTy
                , ledFn ++ " _ _ _ DZ _ _ _ curTok tokS tokE _ lhsVal = Just (curTok, tokS, tokE, lhsVal)"
                , ledFn ++ " dF nh nl (DS lh) DZ src len curTok tokS tokE lastBr lhsVal = " ++ ledFn ++ " dF nh nl lh dF src len curTok tokS tokE lastBr lhsVal"
                , ledFn ++ " dF nh nl lh (DS ll) src len curTok tokS tokE lastBr lhsVal ="
                ] <+> emitKeyDispatch False 4 "curTok" retTy "Just (curTok, tokS, tokE, lhsVal)" (map mkLed leds)
            ]
     else
       let hdr = lns 2
             [ fnName ++ " : Depth -> Depth -> Depth -> " ++ sTy ++ " -> Int -> Int -> Int -> Int -> " ++ retTy
             , fnName ++ " _ DZ _ _ _ _ _ _ = Nothing"
             , fnName ++ " dF (DS nh) DZ src len curTok tokS tokE = " ++ fnName ++ " dF nh dF src len curTok tokS tokE"
             , fnName ++ " dF nh (DS nl) src len curTok tokS tokE ="
             ]
       in case paired of
            [(br, _)] => hdr <+> emitFusedCustomSeqPure g spec Nothing 4 0 "curTok" "tokS" "tokE" [<] br.rhs (FEndCustomReduce br.origRule br.origBranch Nothing)
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys eofKey br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (emitFusedCustomSeqPure g spec kf 0 0 "curTok" "tokS" "tokE" [<] br.rhs (FEndCustomReduce br.origRule br.origBranch Nothing))
              in hdr <+> emitKeyDispatch False 4 "curTok" retTy "Nothing" (map mkArm paired)

emitFusedParserState : {nTok : Nat} -> BakeTarget -> BakeAction -> (g : FlatGrammar nTok) ->
                       AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitFusedParserState tgt action g an stFin =
  case action of
    ActionRecognize => emitFusedRecState tgt g an stFin
    ActionHdt1 => case tgt of
      TargetBufferIO   => emitFusedHdt1StateIO g an stFin
      TargetPureString => emitFusedHdt1StatePure tgt g an stFin
      TargetWasmPacked => emitFusedHdt1StatePure tgt g an stFin
    ActionCustom spec => case tgt of
      TargetBufferIO   => emitFusedCustomStateIO spec g an stFin
      TargetPureString => emitFusedCustomStatePure tgt spec g an stFin
      TargetWasmPacked => emitFusedCustomStatePure tgt spec g an stFin

emitFusedEntrypoints : {nTok : Nat} -> BakeTarget -> BakeAction -> (g : FlatGrammar nTok) ->
                       AnalysisResult nTok g.nStates -> CodeBuf
emitFusedEntrypoints {nTok} tgt action g an =
  let entryFn = "parseS_" ++ show (intOf g.entryState)
      eofS    = show (cast {to = Int} nTok)
  in case action of
       ActionRecognize => case tgt of
         TargetBufferIO => lns 0
           [ "recognizeRangeWithDepthIO : Depth -> Buffer -> Int -> Int -> IO Int"
           , "recognizeRangeWithDepthIO d src startPos endPos = do"
           , "  pk0 <- scanNext d src endPos startPos"
           , "  if pk0 < 0"
           , "    then pure (-1)"
           , "    else do"
           , "      pk1 <- " ++ entryFn ++ " d d d src endPos (tokKindOf pk0) (tokEndOf pk0)"
           , "      pure (if pk1 >= 0 && tokKindOf pk1 == " ++ eofS ++ " then tokEndOf pk1 else (-1))"
           , ""
           , "export"
           , "recognizeRangeWithDepth : HasIO io => Depth -> Buffer -> Int -> Int -> io Int"
           , "recognizeRangeWithDepth d src startPos endPos = liftIO (recognizeRangeWithDepthIO d src startPos endPos)"
           , ""
           , "export"
           , "recognize : HasIO io => Buffer -> Int -> io Int"
           , "recognize src len = liftIO (recognizeRangeWithDepthIO (makeDepth64 1) src 0 len)"
           , ""
           , "export"
           , "recognizeRange : HasIO io => Buffer -> Int -> Int -> io Int"
           , "recognizeRange src startPos endPos = liftIO (recognizeRangeWithDepthIO (makeDepth64 1) src startPos endPos)"
           ]
         TargetPureString => lns 0
           [ "public export"
           , "recognize : String -> Int"
           , "recognize src ="
           , "  let d = makeDepth64 1; len = strLength src; pk0 = scanNext d src len 0"
           , "  in if pk0 < 0 then (-1)"
           , "     else let pk1 = " ++ entryFn ++ " d d d src len (tokKindOf pk0) (tokEndOf pk0)"
           , "          in if pk1 >= 0 && tokKindOf pk1 == " ++ eofS ++ " then tokEndOf pk1 else (-1)"
           ]
         TargetWasmPacked => lns 0
           [ "public export"
           , "recognize : Packed -> Int"
           , "recognize src ="
           , "  let d = makeDepth64 1; len = remaining (cursor src); pk0 = scanNext d src len 0"
           , "  in if pk0 < 0 then (-1)"
           , "     else let pk1 = " ++ entryFn ++ " d d d src len (tokKindOf pk0) (tokEndOf pk0)"
           , "          in if pk1 >= 0 && tokKindOf pk1 == " ++ eofS ++ " then tokEndOf pk1 else (-1)"
           ]
       ActionHdt1 => case tgt of
         TargetBufferIO => lns 0
           [ "parseHdt1IO : Buffer -> Int -> IO (Maybe (Buffer, Int))"
           , "parseHdt1IO src len = do"
           , "  let d = makeDepth64 1"
           , "  let initCap = max 256 (len + 64)"
           , "  Just ctx <- newBuffer 64 | Nothing => pure Nothing"
           , "  Just evBuf0 <- newBuffer (prim__shl_Int initCap 4) | Nothing => pure Nothing"
           , "  setInt64 ctx 0 0"
           , "  setInt64 ctx 8 0"
           , "  setInt64 ctx 16 0"
           , "  setInt64 ctx 24 (cast initCap)"
           , "  evRef <- newIORef evBuf0"
           , "  pk0 <- scanNextCtx d src len ctx 0"
           , "  if pk0 < 0"
           , "    then pure Nothing"
           , "    else do"
           , "      pk1 <- " ++ entryFn ++ " d d d src len ctx evRef (tokKindOf pk0) (tokEndOf pk0)"
           , "      if pk1 >= 0 && tokKindOf pk1 == " ++ eofS
           , "        then finalizeHdt1 ctx evRef src len"
           , "        else pure Nothing"
           , ""
           , "export"
           , "parseHdt1 : HasIO io => Buffer -> Int -> io (Maybe (Buffer, Int))"
           , "parseHdt1 src len = liftIO (parseHdt1IO src len)"
           ]
         TargetPureString => lns 0
           [ "public export"
           , "parseHdt1Events : String -> Maybe (List (Bits32, Bits32, Bits32, Bits32))"
           , "parseHdt1Events src ="
           , "  let d = makeDepth64 1; len = strLength src; (k0, s0, e0) = scanNextSpan d src len 0"
           , "  in if k0 < 0 then Nothing"
           , "     else case " ++ entryFn ++ " d d d src len k0 s0 e0 0 [<] of"
           , "            Nothing => Nothing"
           , "            Just (k1, _, _, _, evs) => if k1 == " ++ eofS ++ " then Just (evs <>> []) else Nothing"
           ]
         TargetWasmPacked => lns 0
           [ "public export"
           , "parseHdt1Events : Packed -> Maybe (List (Bits32, Bits32, Bits32, Bits32))"
           , "parseHdt1Events src ="
           , "  let d = makeDepth64 1; len = remaining (cursor src); (k0, s0, e0) = scanNextSpan d src len 0"
           , "  in if k0 < 0 then Nothing"
           , "     else case " ++ entryFn ++ " d d d src len k0 s0 e0 0 [<] of"
           , "            Nothing => Nothing"
           , "            Just (k1, _, _, _, evs) => if k1 == " ++ eofS ++ " then Just (evs <>> []) else Nothing"
           ]
       ActionCustom spec =>
         let rT = trim spec.resultTy
             outTy = if rT == "" then "()" else rT
             entryIsUnit = isUnitCustomState g an spec (finOf g.entryState)
         in case tgt of
              TargetBufferIO =>
                if entryIsUnit then lns 0
                  [ "parseRangeOkWithCtxIO : Depth -> Buffer -> Buffer -> Int -> Int -> IO Bool"
                  , "parseRangeOkWithCtxIO d ctx src startPos endPos = do"
                  , "  setInt64 ctx 0 0"
                  , "  pk0 <- scanNextCtx d src endPos ctx startPos"
                  , "  if pk0 < 0"
                  , "    then pure False"
                  , "    else do"
                  , "      pk1 <- " ++ entryFn ++ " d d d src endPos ctx (tokKindOf pk0) (tokEndOf pk0)"
                  , "      pure (pk1 >= 0 && tokKindOf pk1 == " ++ eofS ++ ")"
                  , ""
                  , "export"
                  , "parseRangeOkWithCtx : HasIO io => Depth -> Buffer -> Buffer -> Int -> Int -> io Bool"
                  , "parseRangeOkWithCtx d ctx src startPos endPos = liftIO (parseRangeOkWithCtxIO d ctx src startPos endPos)"
                  , ""
                  , "parseRangeWithCtxIO : Depth -> Buffer -> Buffer -> Int -> Int -> IO (Maybe (" ++ outTy ++ "))"
                  , "parseRangeWithCtxIO d ctx src startPos endPos = do"
                  , "  ok <- parseRangeOkWithCtxIO d ctx src startPos endPos"
                  , "  pure (if ok then Just () else Nothing)"
                  , ""
                  , "export"
                  , "parseRangeWithCtx : HasIO io => Depth -> Buffer -> Buffer -> Int -> Int -> io (Maybe (" ++ outTy ++ "))"
                  , "parseRangeWithCtx d ctx src startPos endPos = liftIO (parseRangeWithCtxIO d ctx src startPos endPos)"
                  , ""
                  , "parseRangeIO : Buffer -> Int -> Int -> IO (Maybe (" ++ outTy ++ "))"
                  , "parseRangeIO src startPos endPos = do"
                  , "  Just ctx <- newBuffer 32 | Nothing => pure Nothing"
                  , "  parseRangeWithCtxIO (makeDepth64 1) ctx src startPos endPos"
                  , ""
                  , "export"
                  , "parse : HasIO io => Buffer -> Int -> io (Maybe (" ++ outTy ++ "))"
                  , "parse src len = liftIO (parseRangeIO src 0 len)"
                  , ""
                  , "export"
                  , "parseRange : HasIO io => Buffer -> Int -> Int -> io (Maybe (" ++ outTy ++ "))"
                  , "parseRange src startPos endPos = liftIO (parseRangeIO src startPos endPos)"
                  ]
                else lns 0
                  [ "parseRangeWithCtxIO : Depth -> Buffer -> Buffer -> Int -> Int -> IO (Maybe (" ++ outTy ++ "))"
                  , "parseRangeWithCtxIO d ctx src startPos endPos = do"
                  , "  setInt64 ctx 0 0"
                  , "  setInt64 ctx 8 0"
                  , "  pk0 <- scanNextCtx d src endPos ctx startPos"
                  , "  if pk0 < 0"
                  , "    then pure Nothing"
                  , "    else do"
                  , "      Just val <- " ++ entryFn ++ " d d d src endPos ctx (tokKindOf pk0) (tokEndOf pk0)"
                  , "        | Nothing => pure Nothing"
                  , "      pk1 <- getInt64 ctx 8"
                  , "      pure (if tokKindOf (cast pk1) == " ++ eofS ++ " then Just val else Nothing)"
                  , ""
                  , "export"
                  , "parseRangeWithCtx : HasIO io => Depth -> Buffer -> Buffer -> Int -> Int -> io (Maybe (" ++ outTy ++ "))"
                  , "parseRangeWithCtx d ctx src startPos endPos = liftIO (parseRangeWithCtxIO d ctx src startPos endPos)"
                  , ""
                  , "parseRangeIO : Buffer -> Int -> Int -> IO (Maybe (" ++ outTy ++ "))"
                  , "parseRangeIO src startPos endPos = do"
                  , "  Just ctx <- newBuffer 32 | Nothing => pure Nothing"
                  , "  parseRangeWithCtxIO (makeDepth64 1) ctx src startPos endPos"
                  , ""
                  , "export"
                  , "parse : HasIO io => Buffer -> Int -> io (Maybe (" ++ outTy ++ "))"
                  , "parse src len = liftIO (parseRangeIO src 0 len)"
                  , ""
                  , "export"
                  , "parseRange : HasIO io => Buffer -> Int -> Int -> io (Maybe (" ++ outTy ++ "))"
                  , "parseRange src startPos endPos = liftIO (parseRangeIO src startPos endPos)"
                  ]
              TargetPureString => lns 0
                [ "public export"
                , "parse : String -> Maybe (" ++ outTy ++ ")"
                , "parse src ="
                , "  let d = makeDepth64 1; len = strLength src; (k0, s0, e0) = scanNextSpan d src len 0"
                , "  in if k0 < 0 then Nothing"
                , "     else case " ++ entryFn ++ " d d d src len k0 s0 e0 of"
                , "            Nothing => Nothing"
                , "            Just (k1, _, _, val) => if k1 == " ++ eofS ++ " then Just val else Nothing"
                ]
              TargetWasmPacked => lns 0
                [ "public export"
                , "parse : Packed -> Maybe (" ++ outTy ++ ")"
                , "parse src ="
                , "  let d = makeDepth64 1; len = remaining (cursor src); (k0, s0, e0) = scanNextSpan d src len 0"
                , "  in if k0 < 0 then Nothing"
                , "     else case " ++ entryFn ++ " d d d src len k0 s0 e0 of"
                , "            Nothing => Nothing"
                , "            Just (k1, _, _, val) => if k1 == " ++ eofS ++ " then Just val else Nothing"
                ]

fusedTargetImports : BakeTarget -> BakeAction -> List String
fusedTargetImports TargetBufferIO ActionHdt1      = ["Data.Bits", "Data.Buffer", "Data.IORef"]
fusedTargetImports TargetBufferIO ActionRecognize = ["Data.Bits", "Data.Buffer"]
fusedTargetImports TargetBufferIO (ActionCustom s) = ["Data.Bits", "Data.Buffer"] ++ s.imports
fusedTargetImports TargetPureString ActionHdt1      = ["Data.Bits", "Data.String", "Data.SnocList"]
fusedTargetImports TargetPureString ActionRecognize = ["Data.Bits", "Data.String"]
fusedTargetImports TargetPureString (ActionCustom s) = ["Data.Bits", "Data.String"] ++ s.imports
fusedTargetImports TargetWasmPacked ActionHdt1      = ["Data.Bits", "Linear.Packed", "Data.SnocList"]
fusedTargetImports TargetWasmPacked ActionRecognize = ["Data.Bits", "Linear.Packed"]
fusedTargetImports TargetWasmPacked (ActionCustom s) = ["Data.Bits", "Linear.Packed"] ++ s.imports

bakeTier0AFusedImpl : {nTok : Nat} -> BakeOptions -> (g : FlatGrammar nTok) ->
                      AnalysisResult nTok g.nStates -> CompiledDfa nTok -> String
bakeTier0AFusedImpl {nTok} opts g an dfa =
  let tgt = opts.target
      act = opts.action
      hdr = lns 0
        ([ "-- SPDX-License-Identifier: 0BSD"
         , "-- Copyright (c) 2026 Bjorn Pagen"
         , "-- Auto-generated by Typecomb.Compile.Bake (ModeTier0AFused)"
         , "module " ++ opts.moduleName
         , ""
         ] ++ map ("import " ++) (fusedTargetImports tgt act) ++
         [ ""
         , "%default total"
         , ""
         , "public export tokEof : Int"
         , "tokEof = " ++ show (cast {to = Int} nTok)
         , ""
         , "packTok : Int -> Int -> Int"
         , "packTok endPos kind = prim__or_Int (prim__shl_Int endPos 16) (prim__and_Int kind 0xffff)"
         , ""
         , "tokKindOf : Int -> Int"
         , "tokKindOf pk = prim__and_Int pk 0xffff"
         , ""
         , "tokEndOf : Int -> Int"
         , "tokEndOf pk = prim__shr_Int pk 16"
         ])
      larkBlk = case opts.emitLarkConst of { Nothing => emptyCode; Just _ => emitLarkConstants opts.emitLarkConst }
      actBlk  = case act of
        ActionRecognize   => emptyCode
        ActionHdt1        => emitHdt1Preamble tgt opts.emitLarkConst
        ActionCustom spec => emitCustomHelpers tgt spec
      parserBlk = ln 0 "mutual" <+> joinBlocks (map (emitFusedParserState tgt act g an) (allFinsList g.nStates))
  in renderCode (joinBlocks
       [ hdr
       , larkBlk
       , emitDepthPreamble
       , emitSwarPreamble tgt
       , emitTargetByteHelpers tgt
       , actBlk
       , emitFusedScanner tgt dfa
       , parserBlk
       , emitFusedEntrypoints tgt act g an
       ])

------------------------------------------------------------------------------
-- Mode C: Tier-0B Staged Tape-Driven Direct Parser (Top-Level Small Helpers)
------------------------------------------------------------------------------

emitTapeLayoutHelpers : BakeTarget -> Bool -> CodeBuf
emitTapeLayoutHelpers _ False = emptyCode
emitTapeLayoutHelpers TargetBufferIO True =
  lns 0
    [ "unpackCol64 : Bits64 -> Int"
    , "unpackCol64 lc = cast (the Int32 (cast (prim__and_Bits64 lc 0xffffffff)))"
    , ""
    , "evalLayoutOp : Buffer -> Buffer -> Int -> Int -> Int -> IO Int"
    , "evalLayoutOp tags startLC pos indentCol opCode = do"
    , "  tag <- getBits8 tags pos"
    , "  let atEof = tag == 255"
    , "  curCol <- if atEof"
    , "              then pure 0"
    , "              else do"
    , "                lc <- getBits64 startLC (prim__shl_Int pos 3)"
    , "                pure (unpackCol64 lc)"
    , "  case opCode of"
    , "    0 => pure (if atEof || indentCol < 0 || curCol >= indentCol then curCol else (-2))"
    , "    1 => pure (if atEof || indentCol < 0 || curCol > indentCol then curCol else (-2))"
    , "    2 => pure (if not atEof && (indentCol < 0 || curCol >= indentCol) then curCol else (-2))"
    , "    3 => pure (if not atEof && (indentCol < 0 || curCol > indentCol) then curCol else (-2))"
    , "    4 => pure (if atEof || indentCol < 0 || curCol < indentCol then indentCol else (-2))"
    , "    5 => pure (if not atEof && (indentCol < 0 || curCol == indentCol) then indentCol else (-2))"
    , "    _ => pure (if not atEof && (indentCol < 0 || curCol > indentCol) then indentCol else (-2))"
    ]
emitTapeLayoutHelpers TargetWasmPacked True =
  lns 0
    [ "packedU32At : Packed -> Int -> Bits32"
    , "packedU32At p off = case seek off (cursor p) of"
    , "  Left _ => 0"
    , "  Right c => case little32 c of"
    , "    Left _       => 0"
    , "    Right (w, _) => w"
    , ""
    , "evalLayoutOp : Packed -> Packed -> Int -> Int -> Int -> Int"
    , "evalLayoutOp tags startLC pos indentCol opCode ="
    , "  let tag = packedByteAt tags pos"
    , "      atEof = tag == 255"
    , "      curCol : Int = if atEof then 0 else cast (the Int32 (cast (packedU32At startLC (prim__shl_Int pos 3))))"
    , "  in case opCode of"
    , "       0 => if atEof || indentCol < 0 || curCol >= indentCol then curCol else (-2)"
    , "       1 => if atEof || indentCol < 0 || curCol > indentCol then curCol else (-2)"
    , "       2 => if not atEof && (indentCol < 0 || curCol >= indentCol) then curCol else (-2)"
    , "       3 => if not atEof && (indentCol < 0 || curCol > indentCol) then curCol else (-2)"
    , "       4 => if atEof || indentCol < 0 || curCol < indentCol then indentCol else (-2)"
    , "       5 => if not atEof && (indentCol < 0 || curCol == indentCol) then indentCol else (-2)"
    , "       _ => if not atEof && (indentCol < 0 || curCol > indentCol) then indentCol else (-2)"
    ]
emitTapeLayoutHelpers TargetPureString True =
  lns 0
    [ "evalLayoutOp : String -> (Int -> Int) -> Int -> Int -> Int -> Int"
    , "evalLayoutOp tags colAt pos indentCol opCode ="
    , "  let tag = strByteAt tags pos"
    , "      atEof = tag == 255"
    , "      curCol = if atEof then 0 else colAt pos"
    , "  in case opCode of"
    , "       0 => if atEof || indentCol < 0 || curCol >= indentCol then curCol else (-2)"
    , "       1 => if atEof || indentCol < 0 || curCol > indentCol then curCol else (-2)"
    , "       2 => if not atEof && (indentCol < 0 || curCol >= indentCol) then curCol else (-2)"
    , "       3 => if not atEof && (indentCol < 0 || curCol > indentCol) then curCol else (-2)"
    , "       4 => if atEof || indentCol < 0 || curCol < indentCol then indentCol else (-2)"
    , "       5 => if not atEof && (indentCol < 0 || curCol == indentCol) then indentCol else (-2)"
    , "       _ => if not atEof && (indentCol < 0 || curCol > indentCol) then indentCol else (-2)"
    ]

data TapeEnd
  = TEndReturn
  | TEndLoopCall String
  | TEndLedCall String Int
  | TEndHdt1Reduce Nat Nat String (Maybe (String, String, Int)) -- origR, origB, startPosV, Just (ledPfx, startPosPass, origB)
  | TEndCustomReduce Nat Nat (Maybe (String, Int))

isTapeSimpleReturn : TapeEnd -> Bool
isTapeSimpleReturn TEndReturn                 = True
isTapeSimpleReturn (TEndLoopCall _)           = False
isTapeSimpleReturn (TEndLedCall _ _)          = False
isTapeSimpleReturn (TEndHdt1Reduce _ _ _ _)   = False
isTapeSimpleReturn (TEndCustomReduce _ _ _)   = False

emitTapeRecFinish : BakeTarget -> Bool -> Nat -> String -> String -> TapeEnd -> CodeBuf
emitTapeRecFinish tgt _ ind posV _ TEndReturn = ln ind (retExpr tgt posV)
emitTapeRecFinish _ usesLay ind posV colV (TEndLoopCall pfx) =
  ln ind (pfx ++ " " ++ posV ++ (if usesLay then " " ++ colV else ""))
emitTapeRecFinish _ usesLay ind posV colV (TEndLedCall pfx oBr) =
  ln ind (pfx ++ " " ++ posV ++ (if usesLay then " " ++ colV else "") ++ " " ++ show oBr)
emitTapeRecFinish tgt _ ind posV _ (TEndHdt1Reduce _ _ _ _) = ln ind (retExpr tgt posV)
emitTapeRecFinish tgt _ ind posV _ (TEndCustomReduce _ _ _) = ln ind (retExpr tgt posV)

emitTapeRecSeq : {nTok : Nat} -> BakeTarget -> (g : FlatGrammar nTok) ->
                 Maybe Int -> Nat -> Nat -> String -> String ->
                 List (FlatSym nTok g.nStates) -> TapeEnd -> CodeBuf
emitTapeRecSeq tgt g _ ind _ posV colV [] endS = emitTapeRecFinish tgt g.usesLayout ind posV colV endS
emitTapeRecSeq tgt g kf ind step posV colV (sym :: rest) endS =
  let pN = "p" ++ show step
      tN = "tg" ++ show step
      cN = "lc" ++ show step
      isIO = tgt == TargetBufferIO
      layArgs = if g.usesLayout then " startLC" else ""
      layCall = if g.usesLayout then " " ++ colV else ""
      tailRet = isNil rest && isTapeSimpleReturn endS
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             nextP = "(" ++ posV ++ " + 1)"
         in if skipC then emitTapeRecSeq tgt g Nothing ind (S step) nextP colV rest endS
            else if isIO
              then lns ind [tN ++ " <- getBits8 tags " ++ posV, "if " ++ tN ++ " == " ++ show wantK, "  then do"]
                   <+> emitTapeRecSeq tgt g Nothing (ind + 4) (S step) nextP colV rest endS
                   <+> ln (ind + 2) "else pure (-1)"
              else lns ind ["if " ++ pureByteReadFn tgt ++ " tags " ++ posV ++ " == " ++ show wantK ++ " then"]
                   <+> emitTapeRecSeq tgt g Nothing (ind + 2) (S step) nextP colV rest endS
                   <+> ln ind "else (-1)"
       SymCall target =>
         let callE = "parseS_" ++ show (intOf target) ++ " dF nh nl tags" ++ layArgs ++ " " ++ posV ++ layCall in
         if tailRet
           then ln ind callE
           else if isIO
             then lns ind [pN ++ " <- " ++ callE, "if " ++ pN ++ " < 0", "  then pure (-1)", "  else do"]
                  <+> emitTapeRecSeq tgt g Nothing (ind + 4) (S step) pN colV rest endS
             else lns ind ["let " ++ pN ++ " = " ++ callE, "in if " ++ pN ++ " < 0 then (-1) else"]
                  <+> emitTapeRecSeq tgt g Nothing (ind + 2) (S step) pN colV rest endS
       SymGuard pos mask =>
         let cond = emitGuardCondExpr pos ("(cast {to = Int} " ++ tN ++ ")") mask in
         if isIO
           then lns ind [tN ++ " <- getBits8 tags " ++ posV, "if " ++ cond, "  then do"]
                <+> emitTapeRecSeq tgt g kf (ind + 4) (S step) posV colV rest endS
                <+> ln (ind + 2) "else pure (-1)"
           else lns ind ["let " ++ tN ++ " = " ++ pureByteReadFn tgt ++ " tags " ++ posV, "in if " ++ cond ++ " then"]
                <+> emitTapeRecSeq tgt g kf (ind + 2) (S step) posV colV rest endS
                <+> ln ind "else (-1)"
       SymControl cop => case cop of
         Layout lop =>
           if g.usesLayout then
             let opC = show (cast {to = Int} (layoutOpCode lop)) in
             if isIO
               then lns ind [cN ++ " <- evalLayoutOp tags startLC " ++ posV ++ " " ++ colV ++ " " ++ opC, "if " ++ cN ++ " == (-2)", "  then pure (-1)", "  else do"]
                    <+> emitTapeRecSeq tgt g kf (ind + 4) (S step) posV cN rest endS
               else lns ind ["let " ++ cN ++ " = evalLayoutOp tags startLC " ++ posV ++ " " ++ colV ++ " " ++ opC, "in if " ++ cN ++ " == (-2) then (-1) else"]
                    <+> emitTapeRecSeq tgt g kf (ind + 2) (S step) posV cN rest endS
           else emitTapeRecSeq tgt g kf ind step posV colV rest endS
         Commit       => emitTapeRecSeq tgt g kf ind step posV colV rest endS
         WithFlag _ _ => emitTapeRecSeq tgt g kf ind step posV colV rest endS
         Label _      => emitTapeRecSeq tgt g kf ind step posV colV rest endS
         Hide         => emitTapeRecSeq tgt g kf ind step posV colV rest endS
         EmitSide _   => emitTapeRecSeq tgt g kf ind step posV colV rest endS

emitTapeHdt1SeqIO : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                    Maybe Int -> Nat -> Nat -> String -> String ->
                    List (FlatSym nTok g.nStates) -> TapeEnd -> CodeBuf
emitTapeHdt1SeqIO g _ ind _ posV colV [] endS = case endS of
  TEndHdt1Reduce origR origB startPV mLed =>
    let layPass = if g.usesLayout then " " ++ colV else ""
        tailL = case mLed of
                  Nothing                 => "pure " ++ posV
                  Just (ledPfx, spV, oBr) => ledPfx ++ " " ++ posV ++ layPass ++ " " ++ spV ++ " " ++ show oBr
    in lns ind
         [ "sb32 <- getBits32 byteOff (prim__shl_Int " ++ startPV ++ " 2)"
         , "eb32 <- if " ++ posV ++ " > " ++ startPV
         , "          then do"
         , "            let lastSh = prim__shl_Int (" ++ posV ++ " - 1) 2"
         , "            lo <- getBits32 byteOff lastSh"
         , "            ll <- getBits32 byteLen lastSh"
         , "            pure (lo + ll)"
         , "          else pure sb32"
         , "emitHdt1 ctx evRef " ++ hex32 (reduceTag32 origR) ++ " " ++ show (cast {to = Int} origB) ++ " sb32 eb32"
         , tailL
         ]
  TEndReturn             => ln ind ("pure " ++ posV)
  TEndLoopCall _         => ln ind ("pure " ++ posV)
  TEndLedCall _ _        => ln ind ("pure " ++ posV)
  TEndCustomReduce _ _ _ => ln ind ("pure " ++ posV)
emitTapeHdt1SeqIO g kf ind step posV colV (sym :: rest) endS =
  let pN = "p" ++ show step
      tN = "tg" ++ show step
      cN = "lc" ++ show step
      aV = "ax" ++ show step
      sV = "bo" ++ show step
      lV = "bl" ++ show step
      layArgs = if g.usesLayout then " startLC" else ""
      layCall = if g.usesLayout then " " ++ colV else ""
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             emitTok : Nat -> CodeBuf
             emitTok i0 =
               lns i0
                 [ "let sh2_" ++ show step ++ " = prim__shl_Int " ++ posV ++ " 2"
                 , aV ++ " <- getBits32 aux sh2_" ++ show step
                 , sV ++ " <- getBits32 byteOff sh2_" ++ show step
                 , lV ++ " <- getBits32 byteLen sh2_" ++ show step
                 , "emitHdt1 ctx evRef " ++ show wantK ++ " " ++ aV ++ " " ++ sV ++ " (" ++ sV ++ " + " ++ lV ++ ")"
                 ] <+> emitTapeHdt1SeqIO g Nothing i0 (S step) ("(" ++ posV ++ " + 1)") colV rest endS
         in if skipC then emitTok ind
            else lns ind [tN ++ " <- getBits8 tags " ++ posV, "if " ++ tN ++ " == " ++ show wantK, "  then do"]
                 <+> emitTok (ind + 4)
                 <+> ln (ind + 2) "else pure (-1)"
       SymCall target =>
         let callE = "parseS_" ++ show (intOf target) ++ " dF nh nl tags aux byteOff byteLen" ++ layArgs ++ " ctx evRef " ++ posV ++ layCall in
         lns ind [pN ++ " <- " ++ callE, "if " ++ pN ++ " < 0", "  then pure (-1)", "  else do"]
         <+> emitTapeHdt1SeqIO g Nothing (ind + 4) (S step) pN colV rest endS
       SymGuard pos mask =>
         lns ind [tN ++ " <- getBits8 tags " ++ posV, "if " ++ emitGuardCondExpr pos ("(cast {to = Int} " ++ tN ++ ")") mask, "  then do"]
         <+> emitTapeHdt1SeqIO g kf (ind + 4) (S step) posV colV rest endS
         <+> ln (ind + 2) "else pure (-1)"
       SymControl cop => case cop of
         Layout lop =>
           if g.usesLayout then
             lns ind [cN ++ " <- evalLayoutOp tags startLC " ++ posV ++ " " ++ colV ++ " " ++ show (cast {to = Int} (layoutOpCode lop)), "if " ++ cN ++ " == (-2)", "  then pure (-1)", "  else do"]
             <+> emitTapeHdt1SeqIO g kf (ind + 4) (S step) posV cN rest endS
           else emitTapeHdt1SeqIO g kf ind step posV colV rest endS
         Commit       => emitTapeHdt1SeqIO g kf ind step posV colV rest endS
         WithFlag _ _ => emitTapeHdt1SeqIO g kf ind step posV colV rest endS
         Label _      => emitTapeHdt1SeqIO g kf ind step posV colV rest endS
         Hide         => emitTapeHdt1SeqIO g kf ind step posV colV rest endS
         EmitSide _   => emitTapeHdt1SeqIO g kf ind step posV colV rest endS

emitTapeCustomSeqIO : {nTok : Nat} -> (g : FlatGrammar nTok) -> CustomActionSpec ->
                      Maybe Int -> Nat -> Nat -> String -> String ->
                      SnocList String -> List (FlatSym nTok g.nStates) -> TapeEnd -> CodeBuf
emitTapeCustomSeqIO g spec _ ind _ posV colV args [] endS = case endS of
  TEndCustomReduce origR origB mLed =>
    let valE = applyBranchActionExpr g spec origR origB (args <>> [])
        layPass = if g.usesLayout then " " ++ colV else ""
    in case mLed of
         Nothing            => lns ind ["setInt64 ctx 0 (cast " ++ posV ++ ")", "pure (Just (" ++ valE ++ "))"]
         Just (ledPfx, oBr) => ln ind (ledPfx ++ " " ++ posV ++ layPass ++ " " ++ show oBr ++ " (" ++ valE ++ ")")
  TEndReturn             => ln ind "pure Nothing"
  TEndLoopCall _         => ln ind "pure Nothing"
  TEndLedCall _ _        => ln ind "pure Nothing"
  TEndHdt1Reduce _ _ _ _ => ln ind "pure Nothing"
emitTapeCustomSeqIO g spec kf ind step posV colV args (sym :: rest) endS =
  let pN = "p" ++ show step
      tN = "tg" ++ show step
      cN = "lc" ++ show step
      vN = "v" ++ show step
      layArgs = if g.usesLayout then " startLC" else ""
      layCall = if g.usesLayout then " " ++ colV else ""
  in case sym of
       SymTok tid =>
         let wantK = intOf tid
             skipC = case kf of { Just k0 => k0 == wantK; Nothing => False }
             tRaw  = trim (spec.tokExpr (natOf tid))
             tExpr = if tRaw == "" then "pure ()" else tRaw
             emitC : Nat -> CodeBuf
             emitC i0 =
               lns i0
                 [ "let sh2_" ++ show step ++ " = prim__shl_Int " ++ posV ++ " 2"
                 , "bo32_" ++ show step ++ " <- getBits32 byteOff sh2_" ++ show step
                 , "bl32_" ++ show step ++ " <- getBits32 byteLen sh2_" ++ show step
                 , "let tokS : Int = cast bo32_" ++ show step
                 , "let tokE : Int = tokS + cast bl32_" ++ show step
                 , "let buf : Buffer = srcBuf"
                 , vN ++ " <- (" ++ tExpr ++ ")"
                 ] <+> emitTapeCustomSeqIO g spec Nothing i0 (S step) ("(" ++ posV ++ " + 1)") colV (args :< vN) rest endS
         in if skipC then emitC ind
            else lns ind [tN ++ " <- getBits8 tags " ++ posV, "if " ++ tN ++ " == " ++ show wantK, "  then do"]
                 <+> emitC (ind + 4)
                 <+> ln (ind + 2) "else pure Nothing"
       SymCall target =>
         let callE = "parseS_" ++ show (intOf target) ++ " dF nh nl tags byteOff byteLen" ++ layArgs ++ " srcBuf ctx " ++ posV ++ layCall in
         lns ind
           [ "Just " ++ vN ++ " <- " ++ callE
           , "  | Nothing => pure Nothing"
           , "p64_" ++ show step ++ " <- getInt64 ctx 0"
           , "let " ++ pN ++ " : Int = cast p64_" ++ show step
           ] <+> emitTapeCustomSeqIO g spec Nothing ind (S step) pN colV (args :< vN) rest endS
       SymGuard pos mask =>
         lns ind [tN ++ " <- getBits8 tags " ++ posV, "if " ++ emitGuardCondExpr pos ("(cast {to = Int} " ++ tN ++ ")") mask, "  then do"]
         <+> emitTapeCustomSeqIO g spec kf (ind + 4) (S step) posV colV args rest endS
         <+> ln (ind + 2) "else pure Nothing"
       SymControl cop => case cop of
         Layout lop =>
           if g.usesLayout then
             lns ind [cN ++ " <- evalLayoutOp tags startLC " ++ posV ++ " " ++ colV ++ " " ++ show (cast {to = Int} (layoutOpCode lop)), "if " ++ cN ++ " == (-2)", "  then pure Nothing", "  else do"]
             <+> emitTapeCustomSeqIO g spec kf (ind + 4) (S step) posV cN args rest endS
           else emitTapeCustomSeqIO g spec kf ind step posV colV args rest endS
         Commit       => emitTapeCustomSeqIO g spec kf ind step posV colV args rest endS
         WithFlag _ _ => emitTapeCustomSeqIO g spec kf ind step posV colV args rest endS
         Label _      => emitTapeCustomSeqIO g spec kf ind step posV colV args rest endS
         Hide         => emitTapeCustomSeqIO g spec kf ind step posV colV args rest endS
         EmitSide _   => emitTapeCustomSeqIO g spec kf ind step posV colV args rest endS

tapeTagRead : BakeTarget -> Nat -> String -> CodeBuf
tapeTagRead TargetBufferIO   ind posV = ln ind ("tag <- getBits8 tags " ++ posV)
tapeTagRead TargetPureString _   _    = emptyCode
tapeTagRead TargetWasmPacked _   _    = emptyCode

tapeTagExpr : BakeTarget -> String -> String
tapeTagExpr TargetBufferIO   _    = "tag"
tapeTagExpr TargetPureString posV = "strByteAt tags " ++ posV
tapeTagExpr TargetWasmPacked posV = "packedByteAt tags " ++ posV

tapeLayTy : BakeTarget -> Bool -> String
tapeLayTy _ False = ""
tapeLayTy TargetBufferIO   True = "Buffer -> "
tapeLayTy TargetWasmPacked True = "Packed -> "
tapeLayTy TargetPureString True = "(Int -> Int) -> "

emitTapeRecState : {nTok : Nat} -> BakeTarget -> (g : FlatGrammar nTok) ->
                   AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitTapeRecState tgt g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      tTy    = srcParamTy tgt
      rTy    = ioWrapTy tgt "Int"
      isIO   = tgt == TargetBufferIO
      doS    = if isIO then " do" else ""
      layTy  = tapeLayTy tgt g.usesLayout
      layATy = if g.usesLayout then "Int -> " else ""
      layP   = if g.usesLayout then " startLC" else ""
      layC   = if g.usesLayout then " indentCol" else ""
      layU   = if g.usesLayout then " _" else ""
      sig    = fnName ++ " : Depth -> Depth -> Depth -> " ++ tTy ++ " -> " ++ layTy ++ "Int -> " ++ layATy ++ rTy
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
      wrapDo : Nat -> CodeBuf -> CodeBuf
      wrapDo i0 b = if isIO then ln i0 "do" <+> b else b
      bInd : Nat
      bInd = if isIO then 2 else 0
      tagE = tapeTagExpr tgt "pos"
  in if index stFin an.isPrattState then
       let ledFn = "parsePrattLed_" ++ show stIdx
           nuds  = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds  = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           mkNud : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNud (br, pm) =
             let ks = branchDispatchKeys 255 br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = TEndLedCall (ledFn ++ " dF nh nl dF dF tags" ++ layP) (cast br.origBranch)
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                  (wrapDo 0 (emitTapeRecSeq tgt g kf bInd 0 "pos" "indentCol" core endS))
           mkLed : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLed (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = TEndLedCall (ledFn ++ " dF nh nl lh ll tags" ++ layP) (cast br.origBranch)
                 runBlk : Nat -> CodeBuf
                 runBlk i0 = wrapDo i0 (emitTapeRecSeq tgt g kf (if isIO then i0 + 2 else i0) 0 "pos" "indentCol" core endS)
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => runBlk 0
                          Just cond => lns 0 ["if " ++ cond, "  then"] <+> runBlk 4 <+> ln 2 ("else " ++ retExpr tgt "pos")
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
           ledSig = ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> " ++ tTy ++ " -> " ++ layTy ++ "Int -> " ++ layATy ++ "Int -> " ++ rTy
       in joinBlocks
            [ lns 2
                [ sig
                , fnName ++ " _ DZ _ _" ++ layU ++ " _" ++ layU ++ " = " ++ retExpr tgt "(-1)"
                , fnName ++ " dF (DS nh) DZ tags" ++ layP ++ " pos" ++ layC ++ " = " ++ fnName ++ " dF nh dF tags" ++ layP ++ " pos" ++ layC
                , fnName ++ " dF nh (DS nl) tags" ++ layP ++ " pos" ++ layC ++ " =" ++ doS
                ] <+> tapeTagRead tgt 4 "pos" <+> emitKeyDispatch isIO 4 tagE rTy (retExpr tgt "(-1)") (map mkNud nuds)
            , lns 2
                [ ledSig
                , ledFn ++ " _ _ _ DZ _ _" ++ layU ++ " pos" ++ layU ++ " _ = " ++ retExpr tgt "pos"
                , ledFn ++ " dF nh nl (DS lh) DZ tags" ++ layP ++ " pos" ++ layC ++ " lastBr = " ++ ledFn ++ " dF nh nl lh dF tags" ++ layP ++ " pos" ++ layC ++ " lastBr"
                , ledFn ++ " dF nh nl lh (DS ll) tags" ++ layP ++ " pos" ++ layC ++ " lastBr =" ++ doS
                ] <+> tapeTagRead tgt 4 "pos" <+> emitKeyDispatch isIO 4 tagE rTy (retExpr tgt "pos") (map mkLed leds)
            ]
     else if stateHasSelfTail stRec then
       let loopFn = "parseLoop_" ++ show stIdx
           lpSig  = loopFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> " ++ tTy ++ " -> " ++ layTy ++ "Int -> " ++ layATy ++ rTy
           mkLp : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkLp (br, pm) =
             let ks = branchDispatchKeys 255 br pm
                 kf = singleKey ks
                 body = case splitSelfTailCall stRec.stateId br.rhs of
                          Just pref => wrapDo 0 (emitTapeRecSeq tgt g kf bInd 0 "pos" "indentCol" pref (TEndLoopCall (loopFn ++ " dF nh nl lh ll tags" ++ layP)))
                          Nothing   => wrapDo 0 (emitTapeRecSeq tgt g kf bInd 0 "pos" "indentCol" br.rhs TEndReturn)
             in MkDispatchArm ks ("lp_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
       in joinBlocks
            [ lns 2
                [ sig
                , fnName ++ " _ DZ _ _" ++ layU ++ " _" ++ layU ++ " = " ++ retExpr tgt "(-1)"
                , fnName ++ " dF (DS nh) DZ tags" ++ layP ++ " pos" ++ layC ++ " = " ++ fnName ++ " dF nh dF tags" ++ layP ++ " pos" ++ layC
                , fnName ++ " dF nh (DS nl) tags" ++ layP ++ " pos" ++ layC ++ " = " ++ loopFn ++ " dF nh nl dF dF tags" ++ layP ++ " pos" ++ layC
                ]
            , lns 2
                [ lpSig
                , loopFn ++ " _ _ _ DZ _ _" ++ layU ++ " _" ++ layU ++ " = " ++ retExpr tgt "(-1)"
                , loopFn ++ " dF nh nl (DS lh) DZ tags" ++ layP ++ " pos" ++ layC ++ " = " ++ loopFn ++ " dF nh nl lh dF tags" ++ layP ++ " pos" ++ layC
                , loopFn ++ " dF nh nl lh (DS ll) tags" ++ layP ++ " pos" ++ layC ++ " =" ++ doS
                ] <+> tapeTagRead tgt 4 "pos" <+> emitKeyDispatch isIO 4 tagE rTy (retExpr tgt "(-1)") (map mkLp paired)
            ]
     else
       let hdr = lns 2
             [ sig
             , fnName ++ " _ DZ _ _" ++ layU ++ " _" ++ layU ++ " = " ++ retExpr tgt "(-1)"
             , fnName ++ " dF (DS nh) DZ tags" ++ layP ++ " pos" ++ layC ++ " = " ++ fnName ++ " dF nh dF tags" ++ layP ++ " pos" ++ layC
             , fnName ++ " dF nh (DS nl) tags" ++ layP ++ " pos" ++ layC ++ " =" ++ doS
             ]
       in case paired of
            [(br, _)] => hdr <+> emitTapeRecSeq tgt g Nothing 4 0 "pos" "indentCol" br.rhs TEndReturn
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys 255 br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (wrapDo 0 (emitTapeRecSeq tgt g kf bInd 0 "pos" "indentCol" br.rhs TEndReturn))
              in hdr <+> tapeTagRead tgt 4 "pos" <+> emitKeyDispatch isIO 4 tagE rTy (retExpr tgt "(-1)") (map mkArm paired)

emitTapeHdt1StateIO : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                      AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitTapeHdt1StateIO g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      layTy  = tapeLayTy TargetBufferIO g.usesLayout
      layATy = if g.usesLayout then "Int -> " else ""
      layP   = if g.usesLayout then " startLC" else ""
      layC   = if g.usesLayout then " indentCol" else ""
      layU   = if g.usesLayout then " _" else ""
      sig    = fnName ++ " : Depth -> Depth -> Depth -> Buffer -> Buffer -> Buffer -> Buffer -> " ++ layTy ++ "Buffer -> IORef Buffer -> Int -> " ++ layATy ++ "IO Int"
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
  in if index stFin an.isPrattState then
       let ledFn = "parsePrattLed_" ++ show stIdx
           nuds  = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds  = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           mkNud : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNud (br, pm) =
             let ks = branchDispatchKeys 255 br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = TEndHdt1Reduce br.origRule br.origBranch "pos"
                          (Just (ledFn ++ " dF nh nl dF dF tags aux byteOff byteLen" ++ layP ++ " ctx evRef", "pos", cast br.origBranch))
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                  (ln 0 "do" <+> emitTapeHdt1SeqIO g kf 2 0 "pos" "indentCol" core endS)
           mkLed : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLed (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = TEndHdt1Reduce br.origRule br.origBranch "startP"
                          (Just (ledFn ++ " dF nh nl lh ll tags aux byteOff byteLen" ++ layP ++ " ctx evRef", "startP", cast br.origBranch))
                 runBlk : Nat -> CodeBuf
                 runBlk i0 = ln i0 "do" <+> emitTapeHdt1SeqIO g kf (i0 + 2) 0 "pos" "indentCol" core endS
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => runBlk 0
                          Just cond => lns 0 ["if " ++ cond, "  then"] <+> runBlk 4 <+> ln 2 "else pure pos"
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
           ledSig = ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> Buffer -> Buffer -> Buffer -> Buffer -> " ++ layTy ++ "Buffer -> IORef Buffer -> Int -> " ++ layATy ++ "Int -> Int -> IO Int"
       in joinBlocks
            [ lns 2
                [ sig
                , fnName ++ " _ DZ _ _ _ _ _" ++ layU ++ " _ _ _" ++ layU ++ " = pure (-1)"
                , fnName ++ " dF (DS nh) DZ tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC ++ " = " ++ fnName ++ " dF nh dF tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC
                , fnName ++ " dF nh (DS nl) tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC ++ " = do"
                , "  tag <- getBits8 tags pos"
                ] <+> emitKeyDispatch True 4 "tag" "IO Int" "pure (-1)" (map mkNud nuds)
            , lns 2
                [ ledSig
                , ledFn ++ " _ _ _ DZ _ _ _ _ _" ++ layU ++ " _ _ pos" ++ layU ++ " _ _ = pure pos"
                , ledFn ++ " dF nh nl (DS lh) DZ tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC ++ " startP lastBr = " ++ ledFn ++ " dF nh nl lh dF tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC ++ " startP lastBr"
                , ledFn ++ " dF nh nl lh (DS ll) tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC ++ " startP lastBr = do"
                , "  tag <- getBits8 tags pos"
                ] <+> emitKeyDispatch True 4 "tag" "IO Int" "pure pos" (map mkLed leds)
            ]
     else
       let hdr = lns 2
             [ sig
             , fnName ++ " _ DZ _ _ _ _ _" ++ layU ++ " _ _ _" ++ layU ++ " = pure (-1)"
             , fnName ++ " dF (DS nh) DZ tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC ++ " = " ++ fnName ++ " dF nh dF tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC
             , fnName ++ " dF nh (DS nl) tags aux byteOff byteLen" ++ layP ++ " ctx evRef pos" ++ layC ++ " = do"
             ]
       in case paired of
            [(br, _)] => hdr <+> emitTapeHdt1SeqIO g Nothing 4 0 "pos" "indentCol" br.rhs (TEndHdt1Reduce br.origRule br.origBranch "pos" Nothing)
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys 255 br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (ln 0 "do" <+> emitTapeHdt1SeqIO g kf 2 0 "pos" "indentCol" br.rhs (TEndHdt1Reduce br.origRule br.origBranch "pos" Nothing))
              in hdr <+> tapeTagRead TargetBufferIO 4 "pos" <+> emitKeyDispatch True 4 "tag" "IO Int" "pure (-1)" (map mkArm paired)

emitTapeCustomStateIO : {nTok : Nat} -> CustomActionSpec -> (g : FlatGrammar nTok) ->
                        AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitTapeCustomStateIO spec g an stFin =
  let stRec  = index stFin g.states
      stIdx  = finToInt stFin
      fnName = "parseS_" ++ show stIdx
      valTy  = customStateTyOf g spec stRec
      retTy  = "IO (Maybe (" ++ valTy ++ "))"
      layTy  = tapeLayTy TargetBufferIO g.usesLayout
      layATy = if g.usesLayout then "Int -> " else ""
      layP   = if g.usesLayout then " startLC" else ""
      layC   = if g.usesLayout then " indentCol" else ""
      layU   = if g.usesLayout then " _" else ""
      sig    = fnName ++ " : Depth -> Depth -> Depth -> Buffer -> Buffer -> Buffer -> " ++ layTy ++ "Buffer -> Buffer -> Int -> " ++ layATy ++ retTy
      paired = zipBranches stRec.branches (index stFin an.branchPredict)
  in if index stFin an.isPrattState then
       let ledFn  = "parsePrattLed_" ++ show stIdx
           nuds   = mapMaybe (\(br, pm) => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Nothing => Just (br, pm); Just _ => Nothing }) paired
           leds   = mapMaybe (\(br, _)  => case bakeSplitLeadingSelf g.states stRec.origRule br.rhs of { Just (lSt, suf) => Just (br, lSt, suf, bakeLedFirst an.nullableState an.firstState suf); Nothing => Nothing }) paired
           retLhs = "do { setInt64 ctx 0 (cast pos); pure (Just lhsVal) }"
           mkNud : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
           mkNud (br, pm) =
             let ks = branchDispatchKeys 255 br pm
                 kf = singleKey ks
                 (core, _) = splitTrailSyms br.rhs
                 endS = TEndCustomReduce br.origRule br.origBranch (Just (ledFn ++ " dF nh nl dF dF tags byteOff byteLen" ++ layP ++ " srcBuf ctx", cast br.origBranch))
             in MkDispatchArm ks ("nud_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                  (ln 0 "do" <+> emitTapeCustomSeqIO g spec kf 2 0 "pos" "indentCol" [<] core endS)
           mkLed : (FlatBranch nTok g.nStates, StateId g.nStates, List (FlatSym nTok g.nStates), BitMask nTok) -> DispatchArm
           mkLed (br, lSt, suf, lm) =
             let ks = map finToInt (toFins lm)
                 kf = singleKey ks
                 (core, _) = splitTrailSyms suf
                 endS = TEndCustomReduce br.origRule br.origBranch (Just (ledFn ++ " dF nh nl lh ll tags byteOff byteLen" ++ layP ++ " srcBuf ctx", cast br.origBranch))
                 runBlk : Nat -> CodeBuf
                 runBlk i0 = ln i0 "do" <+> emitTapeCustomSeqIO g spec kf (i0 + 2) 0 "pos" "indentCol" ([<] :< "lhsVal") core endS
                 body = case prattAdmitCond g stRec lSt "lastBr" of
                          Nothing   => runBlk 0
                          Just cond => lns 0 ["if " ++ cond, "  then"] <+> runBlk 4
                                       <+> lns 2 ["else do", "  setInt64 ctx 0 (cast pos)", "  pure (Just lhsVal)"]
             in MkDispatchArm ks ("led_" ++ show stIdx ++ "_" ++ show br.branchIdx) body
           ledSig = ledFn ++ " : Depth -> Depth -> Depth -> Depth -> Depth -> Buffer -> Buffer -> Buffer -> " ++ layTy ++ "Buffer -> Buffer -> Int -> " ++ layATy ++ "Int -> (" ++ valTy ++ ") -> " ++ retTy
       in joinBlocks
            [ lns 2
                [ sig
                , fnName ++ " _ DZ _ _ _ _" ++ layU ++ " _ _ _" ++ layU ++ " = pure Nothing"
                , fnName ++ " dF (DS nh) DZ tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC ++ " = " ++ fnName ++ " dF nh dF tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC
                , fnName ++ " dF nh (DS nl) tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC ++ " = do"
                , "  tag <- getBits8 tags pos"
                ] <+> emitKeyDispatch True 4 "tag" retTy "pure Nothing" (map mkNud nuds)
            , lns 2
                [ ledSig
                , ledFn ++ " _ _ _ DZ _ _ _ _" ++ layU ++ " _ ctx pos" ++ layU ++ " _ lhsVal = " ++ retLhs
                , ledFn ++ " dF nh nl (DS lh) DZ tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC ++ " lastBr lhsVal = " ++ ledFn ++ " dF nh nl lh dF tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC ++ " lastBr lhsVal"
                , ledFn ++ " dF nh nl lh (DS ll) tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC ++ " lastBr lhsVal = do"
                , "  tag <- getBits8 tags pos"
                ] <+> emitKeyDispatch True 4 "tag" retTy retLhs (map mkLed leds)
            ]
     else
       let hdr = lns 2
             [ sig
             , fnName ++ " _ DZ _ _ _ _" ++ layU ++ " _ _ _" ++ layU ++ " = pure Nothing"
             , fnName ++ " dF (DS nh) DZ tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC ++ " = " ++ fnName ++ " dF nh dF tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC
             , fnName ++ " dF nh (DS nl) tags byteOff byteLen" ++ layP ++ " srcBuf ctx pos" ++ layC ++ " = do"
             ]
       in case paired of
            [(br, _)] => hdr <+> emitTapeCustomSeqIO g spec Nothing 4 0 "pos" "indentCol" [<] br.rhs (TEndCustomReduce br.origRule br.origBranch Nothing)
            _ =>
              let mkArm : (FlatBranch nTok g.nStates, BitMask nTok) -> DispatchArm
                  mkArm (br, pm) =
                    let ks = branchDispatchKeys 255 br pm
                        kf = singleKey ks
                    in MkDispatchArm ks ("br_" ++ show stIdx ++ "_" ++ show br.branchIdx)
                         (ln 0 "do" <+> emitTapeCustomSeqIO g spec kf 2 0 "pos" "indentCol" [<] br.rhs (TEndCustomReduce br.origRule br.origBranch Nothing))
              in hdr <+> tapeTagRead TargetBufferIO 4 "pos" <+> emitKeyDispatch True 4 "tag" retTy "pure Nothing" (map mkArm paired)

emitTapeParserState : {nTok : Nat} -> BakeTarget -> BakeAction -> (g : FlatGrammar nTok) ->
                      AnalysisResult nTok g.nStates -> Fin g.nStates -> CodeBuf
emitTapeParserState tgt action g an stFin =
  case tgt of
    TargetBufferIO => case action of
      ActionRecognize   => emitTapeRecState tgt g an stFin
      ActionHdt1        => emitTapeHdt1StateIO g an stFin
      ActionCustom spec => emitTapeCustomStateIO spec g an stFin
    TargetPureString => emitTapeRecState tgt g an stFin
    TargetWasmPacked => emitTapeRecState tgt g an stFin

emitTapeEntrypoints : {nTok : Nat} -> BakeTarget -> BakeAction -> (g : FlatGrammar nTok) -> CodeBuf
emitTapeEntrypoints tgt action g =
  let entryFn = "parseS_" ++ show (intOf g.entryState)
      layPass = if g.usesLayout then " startLC" else ""
      layInit = if g.usesLayout then " (-1)" else ""
  in case tgt of
       TargetBufferIO => case action of
         ActionHdt1 => lns 0
           [ "parseTapeHdt1IO : Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Int -> Buffer -> Int -> IO (Maybe (Buffer, Int))"
           , "parseTapeHdt1IO tags aux byteOff byteLen startLC tokCount srcBuf srcLen = do"
           , "  let d = makeDepth64 1"
           , "  let initCap = max 256 (tokCount + tokCount + 64)"
           , "  Just ctx <- newBuffer 64 | Nothing => pure Nothing"
           , "  Just evBuf0 <- newBuffer (prim__shl_Int initCap 4) | Nothing => pure Nothing"
           , "  setInt64 ctx 16 0"
           , "  setInt64 ctx 24 (cast initCap)"
           , "  evRef <- newIORef evBuf0"
           , "  endPos <- " ++ entryFn ++ " d d d tags aux byteOff byteLen" ++ layPass ++ " ctx evRef 0" ++ layInit
           , "  if endPos >= 0"
           , "    then do"
           , "      endTag <- getBits8 tags endPos"
           , "      if endTag == 255 then finalizeHdt1 ctx evRef srcBuf srcLen else pure Nothing"
           , "    else pure Nothing"
           , ""
           , "export"
           , "parseTapeHdt1 : HasIO io => Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Int -> Buffer -> Int -> io (Maybe (Buffer, Int))"
           , "parseTapeHdt1 tags aux byteOff byteLen startLC tokCount srcBuf srcLen ="
           , "  liftIO (parseTapeHdt1IO tags aux byteOff byteLen startLC tokCount srcBuf srcLen)"
           ]
         ActionCustom spec =>
           let rT = trim spec.resultTy
               outTy = if rT == "" then "()" else rT
           in lns 0
                [ "parseTapeIO : Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Int -> IO (Maybe (" ++ outTy ++ "))"
                , "parseTapeIO tags byteOff byteLen startLC srcBuf tokCount = do"
                , "  let d = makeDepth64 1"
                , "  Just ctx <- newBuffer 32 | Nothing => pure Nothing"
                , "  setInt64 ctx 0 0"
                , "  Just val <- " ++ entryFn ++ " d d d tags byteOff byteLen" ++ layPass ++ " srcBuf ctx 0" ++ layInit
                , "    | Nothing => pure Nothing"
                , "  endP64 <- getInt64 ctx 0"
                , "  endTag <- getBits8 tags (cast endP64)"
                , "  pure (if endTag == 255 then Just val else Nothing)"
                , ""
                , "export"
                , "parseTape : HasIO io => Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Int -> io (Maybe (" ++ outTy ++ "))"
                , "parseTape tags byteOff byteLen startLC srcBuf tokCount ="
                , "  liftIO (parseTapeIO tags byteOff byteLen startLC srcBuf tokCount)"
                ]
         ActionRecognize => lns 0
           [ "recognizeTapeIO : Buffer -> Buffer -> Int -> IO Int"
           , "recognizeTapeIO tags startLC tokCount = do"
           , "  let d = makeDepth64 1"
           , "  endPos <- " ++ entryFn ++ " d d d tags" ++ layPass ++ " 0" ++ layInit
           , "  if endPos >= 0"
           , "    then do"
           , "      endTag <- getBits8 tags endPos"
           , "      pure (if endTag == 255 then endPos else (-1))"
           , "    else pure (-1)"
           , ""
           , "export"
           , "recognizeTape : HasIO io => Buffer -> Buffer -> Int -> io Int"
           , "recognizeTape tags startLC tokCount = liftIO (recognizeTapeIO tags startLC tokCount)"
           , ""
           , "recognizeTapePrefixIO : Buffer -> Buffer -> Int -> IO Int"
           , "recognizeTapePrefixIO tags startLC startPos = do"
           , "  let d = makeDepth64 1"
           , "  " ++ entryFn ++ " d d d tags" ++ layPass ++ " startPos" ++ layInit
           , ""
           , "export"
           , "recognizeTapePrefix : HasIO io => Buffer -> Buffer -> Int -> io Int"
           , "recognizeTapePrefix tags startLC startPos = liftIO (recognizeTapePrefixIO tags startLC startPos)"
           ]
       TargetWasmPacked => lns 0
         [ "public export"
         , "recognizeTape : Packed -> Packed -> Int"
         , "recognizeTape tags startLC ="
         , "  let d = makeDepth64 1"
         , "      endPos = " ++ entryFn ++ " d d d tags" ++ layPass ++ " 0" ++ layInit
         , "  in if endPos >= 0 && packedByteAt tags endPos == 255 then endPos else (-1)"
         ]
       TargetPureString => lns 0
         [ "public export"
         , "recognizeTape : String -> (Int -> Int) -> Int"
         , "recognizeTape tags startLC ="
         , "  let d = makeDepth64 1"
         , "      endPos = " ++ entryFn ++ " d d d tags" ++ layPass ++ " 0" ++ layInit
         , "  in if endPos >= 0 && strByteAt tags endPos == 255 then endPos else (-1)"
         ]

tapeTargetImports : BakeTarget -> BakeAction -> List String
tapeTargetImports TargetBufferIO ActionHdt1       = ["Data.Bits", "Data.Buffer", "Data.IORef"]
tapeTargetImports TargetBufferIO ActionRecognize  = ["Data.Bits", "Data.Buffer"]
tapeTargetImports TargetBufferIO (ActionCustom s) = ["Data.Bits", "Data.Buffer"] ++ s.imports
tapeTargetImports TargetPureString ActionHdt1       = ["Data.Bits", "Data.String"]
tapeTargetImports TargetPureString ActionRecognize  = ["Data.Bits", "Data.String"]
tapeTargetImports TargetPureString (ActionCustom _) = ["Data.Bits", "Data.String"]
tapeTargetImports TargetWasmPacked ActionHdt1       = ["Data.Bits", "Linear.Packed"]
tapeTargetImports TargetWasmPacked ActionRecognize  = ["Data.Bits", "Linear.Packed"]
tapeTargetImports TargetWasmPacked (ActionCustom _) = ["Data.Bits", "Linear.Packed"]

bakeTier0BTapeImpl : {nTok : Nat} -> BakeOptions -> (g : FlatGrammar nTok) ->
                     AnalysisResult nTok g.nStates -> String
bakeTier0BTapeImpl {nTok} opts g an =
  let tgt = opts.target
      act = opts.action
      hdr = lns 0
        ([ "-- SPDX-License-Identifier: 0BSD"
         , "-- Copyright (c) 2026 Bjorn Pagen"
         , "-- Auto-generated by Typecomb.Compile.Bake (ModeTier0BTape)"
         , "module " ++ opts.moduleName
         , ""
         ] ++ map ("import " ++) (tapeTargetImports tgt act) ++
         [ ""
         , "%default total"
         , ""
         , "public export tokEndSentinel : Bits8"
         , "tokEndSentinel = 255"
         , ""
         , "public export nTok : Int"
         , "nTok = " ++ show (cast {to = Int} nTok)
         ])
      larkBlk = case opts.emitLarkConst of { Nothing => emptyCode; Just _ => emitLarkConstants opts.emitLarkConst }
      actBlk  = case act of
        ActionRecognize   => emptyCode
        ActionHdt1        => emitHdt1Preamble tgt opts.emitLarkConst
        ActionCustom spec => emitCustomHelpers tgt spec
      parserBlk = ln 0 "mutual" <+> joinBlocks (map (emitTapeParserState tgt act g an) (allFinsList g.nStates))
  in renderCode (joinBlocks
       [ hdr
       , larkBlk
       , emitDepthPreamble
       , emitTargetByteHelpers tgt
       , emitTapeLayoutHelpers tgt g.usesLayout
       , actBlk
       , parserBlk
       , emitTapeEntrypoints tgt act g
       ])

------------------------------------------------------------------------------
-- Top-Level Unified Entry Point (`bakeModule`)
------------------------------------------------------------------------------

||| Bake a verified grammar and compiled lexer DFA into a standalone,
||| `%default total`, zero-`AllocCaf` Idris 2 module according to `BakeOptions`.
export
bakeModule : {nTok : Nat} -> BakeOptions -> VerifiedGrammar nTok -> CompiledDfa nTok ->
             Either BakeErr String
bakeModule opts vg dfa =
  if not (isValidModuleName opts.moduleName)
    then Left ErrInvalidModuleName
    else if dfa.nStates == 0 || dfa.startState < 0
      then Left ErrEmptyDfa
      else case opts.mode of
             ModeStaticTables =>
               let includeBuf = case opts.target of
                     TargetBufferIO   => True
                     TargetPureString => False
                     TargetWasmPacked => False
               in Right (bakeStaticTablesImpl includeBuf opts.moduleName vg dfa opts.emitLarkConst)
             ModeTier0AFused =>
               withVerifiedGrammar vg $ \flat, _, an, mDet =>
                 case mDet of
                   Nothing => Left ErrNotDeterministicForTier0
                   Just _  => Right (bakeTier0AFusedImpl opts flat an dfa)
             ModeTier0BTape =>
               withVerifiedGrammar vg $ \flat, _, an, mDet =>
                 case mDet of
                   Nothing => Left ErrNotDeterministicForTier0
                   Just _  => Right (bakeTier0BTapeImpl opts flat an)
