-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Freestanding Wasm64 + SIMD128 `idris2ts` Kernel for `typecomb`.
|||
||| 100% pure, `%default total`, zero `IO`, zero `AllocCaf`, zero Wasm imports.
||| Exposes 5 closed `idris2ts` boundary operations over the `TGS1` binary
||| grammar spec protocol and self-contained `"HDT1"` derivation tapes:
|||   - `checkSpec`        : decode + compile lexer & syntax + tier/state info
|||   - `emitLarkFromSpec` : certified `openai-lark` / `hadal-lark` + SHA-256 + TapeMap
|||   - `lexTokens`        : pure maximal-munch + lazy Reps DFA lexing
|||   - `parseToHdt1`      : pure lex + GLL/Leo/SPPF parse -> bit-exact `"HDT1"` bytes
|||   - `verifyHdt1Bytes`  : strict fail-closed `"HDT1"` magic/len/SHA-256/span verifier
module Typecomb.Wasm.Kernel

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.Vect
import Linear.Packed
import Typecomb.Compile.Analyze
import Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn
import Typecomb.Hadal.Tape
import Typecomb.Lark.Emit
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx

%default total

------------------------------------------------------------------------------
-- Public `idris2ts` Wire Types (Closed First-Order Records & Sums Only)
------------------------------------------------------------------------------

public export
record CompileInfo where
  constructor MkCompileInfo
  tier            : Bits8   -- 0=Tier0A_Fused, 1=Tier0B_Direct, 2=Tier1_Gll
  isDeterministic : Bool
  nStates         : Bits32
  dfaStates       : Bits32
  dfaClasses      : Bits32
  hasNonAccCycle  : Bool

public export
record LarkBundle where
  constructor MkLarkBundle
  grammarText : String
  sha256Hex   : String
  lexEquiv    : Bool
  syntaxEquiv : Bool
  tapeBiject  : Bool
  ruleNames   : List String
  ruleOrigIds : List Bits32
  branchRules : List Bits32
  branchIdxs  : List Bits32
  branchOrigR : List Bits32
  branchOrigB : List Bits32
  tokNames    : List String
  tokOrigIds  : List Bits32

public export
data KernelErr
  = ErrBadWire String
  | ErrGrammar String
  | ErrLex Bits32 Bits32 Bits32 Bits8
  | ErrParse Bits32 String (List Bits32)
  | ErrAmbiguous Bits32 Bits32 Bits32
  | ErrLark String
  | ErrTape String

------------------------------------------------------------------------------
-- Pure Binary-Split Loop & Persistent AVL IntMap (Zero Nat Hot Loops)
------------------------------------------------------------------------------

whilePure : (bits : Nat) -> st -> (st -> Either res st) -> Either res st
whilePure Z st step = step st
whilePure (S b) st step =
  case whilePure b st step of
    Left done => Left done
    Right st1 => whilePure b st1 step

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
-- Pure Cursor Decoders for `TGS1` Wire Protocol
------------------------------------------------------------------------------

wireErr : ReadError -> KernelErr
wireErr ShortInput  = ErrBadWire "truncated input"
wireErr BadEncoding = ErrBadWire "invalid UTF-8"

readU8 : Cursor -> Either KernelErr (Bits8, Cursor)
readU8 c = case byte c of
  Left e  => Left (wireErr e)
  Right r => Right r

readU32 : Cursor -> Either KernelErr (Bits32, Cursor)
readU32 c = case little32 c of
  Left e  => Left (wireErr e)
  Right r => Right r

packU64 : Bits32 -> Bits32 -> Bits64
packU64 lo hi = cast lo .|. prim__shl_Bits64 (cast hi) 32

readU64 : Cursor -> Either KernelErr (Bits64, Cursor)
readU64 c = do
  (lo, c1) <- readU32 c
  (hi, c2) <- readU32 c1
  Right (packU64 lo hi, c2)

readText : Cursor -> Either KernelErr (String, Cursor)
readText c = do
  (len, c1) <- readU32 c
  case utf8 len c1 of
    Left e  => Left (wireErr e)
    Right r => Right r

readExactVect : (n : Nat) -> (Cursor -> Either KernelErr (a, Cursor)) ->
                Cursor -> Either KernelErr (Vect n a, Cursor)
readExactVect Z _ c = Right ([], c)
readExactVect (S k) dec c = do
  (x, c1) <- dec c
  (xs, c2) <- readExactVect k dec c1
  Right (x :: xs, c2)

readExactList : Nat -> (Cursor -> Either KernelErr (a, Cursor)) ->
                SnocList a -> Cursor -> Either KernelErr (List a, Cursor)
readExactList Z _ acc c = Right (acc <>> [], c)
readExactList (S k) dec acc c = do
  (x, c1) <- dec c
  readExactList k dec (acc :< x) c1

readRx : Nat -> Cursor -> Either KernelErr (Rx, Cursor)
readRx Z _ = Left (ErrBadWire "EncRx depth exceeded")
readRx (S fuel) c = do
  (tag, c1) <- readU8 c
  case tag of
    0 => Right (RxEmpty, c1)
    1 => Right (RxEps, c1)
    2 => do
      (w0, c2) <- readU64 c1
      (w1, c3) <- readU64 c2
      (w2, c4) <- readU64 c3
      (w3, c5) <- readU64 c4
      Right (mkBytes (MkByteSet w0 w1 w2 w3), c5)
    3 => do
      (a, c2) <- readRx fuel c1
      (b, c3) <- readRx fuel c2
      Right (mkSeq a b, c3)
    4 => do
      (a, c2) <- readRx fuel c1
      (b, c3) <- readRx fuel c2
      Right (mkAlt a b, c3)
    5 => do
      (a, c2) <- readRx fuel c1
      Right (mkStar a, c2)
    6 => do
      (a, c2) <- readRx fuel c1
      (b, c3) <- readRx fuel c2
      Right (mkAnd a b, c3)
    7 => do
      (a, c2) <- readRx fuel c1
      Right (mkNot a, c2)
    8 => do
      (lo, c2) <- readU32 c1
      (hi, c3) <- readU32 c2
      Right (unicodeRange (cast lo) (cast hi), c3)
    _ => Left (ErrBadWire ("unknown EncRx tag " ++ show tag))

record DecTok where
  constructor MkDecTok
  name    : String
  role    : TokRole
  overlap : Bool
  rx      : Rx

decodeRole : Bits8 -> Either KernelErr TokRole
decodeRole 0 = Right Parse
decodeRole 1 = Right Skip
decodeRole b = Left (ErrBadWire ("invalid token role " ++ show b))

decodeFlag01 : String -> Bits8 -> Either KernelErr Bool
decodeFlag01 _ 0 = Right False
decodeFlag01 _ 1 = Right True
decodeFlag01 label b = Left (ErrBadWire ("invalid " ++ label ++ " flag " ++ show b))

readDecTok : Cursor -> Either KernelErr (DecTok, Cursor)
readDecTok c = do
  (nm, c1) <- readText c
  (roleB, c2) <- readU8 c1
  role <- decodeRole roleB
  (ovB, c3) <- readU8 c2
  ov <- decodeFlag01 "token overlap" ovB
  (rx, c4) <- readRx (cast (remaining c3)) c3
  Right (MkDecTok nm role ov rx, c4)

decodeLayoutOp : Bits32 -> Either KernelErr LayoutOp
decodeLayoutOp code =
  if code == 0 then Right Block
  else if code == 1 then Right BlockAfter
  else if code == 2 then Right NonEmptyBlock
  else if code == 3 then Right NonEmptyBlockAfter
  else if code == 4 then Right CheckAtEnd
  else if code == 5 then Right CheckContinue
  else if code == 6 then Right MustContinue
  else Left (ErrBadWire ("invalid LayoutOp code " ++ show code))

decodeControlOp : Bits8 -> Bits32 -> Bits8 -> Either KernelErr ControlOp
decodeControlOp tag arg0 arg1 =
  if tag == 0 then Right Commit
  else if tag == 1 then Layout <$> decodeLayoutOp arg0
  else if tag == 2 then Right (WithFlag (cast arg0) (arg1 /= 0))
  else if tag == 3 then Right (Label (cast arg0))
  else if tag == 4 then Right Hide
  else if tag == 5 then Right (EmitSide (cast arg0))
  else Left (ErrBadWire ("invalid ControlOp tag " ++ show tag))

collectWordToks : (nTok : Nat) -> (base : Nat) -> (word : Bits64) -> (left : Nat) ->
                  SnocList (TokId nTok) -> SnocList (TokId nTok)
collectWordToks _ _ _ Z acc = acc
collectWordToks nTok base w (S left) acc =
  if w == 0 then acc
  else
    let acc1 = if (w .&. 1) /= 0
                 then case natToFin base nTok of
                        Just f  => acc :< MkTokId f
                        Nothing => acc
                 else acc
    in collectWordToks nTok (S base) (prim__shr_Bits64 w 1) left acc1

readGuardWords : (nTok : Nat) -> (nWords : Nat) -> (base : Nat) ->
                 SnocList (TokId nTok) -> Cursor ->
                 Either KernelErr (List (TokId nTok), Cursor)
readGuardWords _ Z _ acc c = Right (acc <>> [], c)
readGuardWords nTok (S k) base acc c = do
  (w, c1) <- readU64 c
  let acc1 = collectWordToks nTok base w 64 acc
  readGuardWords nTok k (base + 64) acc1 c1

tokListToAst : List (TokId nTok) -> SynAst nTok nRule
tokListToAst [] = AstFail
tokListToAst [t] = AstTok t
tokListToAst (t :: ts) = AstAlt (AstTok t) (tokListToAst ts)

readSynAst : (nTok, nRule : Nat) -> Nat -> Cursor -> Either KernelErr (SynAst nTok nRule, Cursor)
readSynAst _ _ Z _ = Left (ErrBadWire "EncSynAst depth exceeded")
readSynAst nTok nRule (S fuel) c = do
  (tag, c1) <- readU8 c
  case tag of
    0 => Right (AstFail, c1)
    1 => Right (AstPure, c1)
    2 => do
      (tIdx, c2) <- readU32 c1
      case natToFin (cast tIdx) nTok of
        Just f  => Right (AstTok (MkTokId f), c2)
        Nothing => Left (ErrBadWire ("token index out of bounds: " ++ show tIdx))
    3 => do
      (a, c2) <- readSynAst nTok nRule fuel c1
      (b, c3) <- readSynAst nTok nRule fuel c2
      Right (AstSeq a b, c3)
    4 => do
      (a, c2) <- readSynAst nTok nRule fuel c1
      (b, c3) <- readSynAst nTok nRule fuel c2
      Right (AstAlt a b, c3)
    5 => do
      (u, c2) <- readSynAst nTok nRule fuel c1
      (f, c3) <- readSynAst nTok nRule fuel c2
      Right (AstSelect u f, c3)
    6 => do
      (rIdx, c2) <- readU32 c1
      (forbidLo, c3) <- readU32 c2
      (forbidHi, c4) <- readU32 c3
      case natToFin (cast rIdx) nRule of
        Just f  => Right (AstRef (MkRuleId f) (packU64 forbidLo forbidHi), c4)
        Nothing => Left (ErrBadWire ("rule index out of bounds: " ++ show rIdx))
    7 => do
      (posB, c2) <- readU8 c1
      pos <- decodeFlag01 "AstGuard positive" posB
      (nWords, c3) <- readU32 c2
      if cast nWords > div (remaining c3) 8
        then Left (ErrBadWire "AstGuard word count exceeds remaining bytes")
        else do
          (toks, c4) <- readGuardWords nTok (cast nWords) 0 [<] c3
          (body, c5) <- readSynAst nTok nRule fuel c4
          Right (AstGuard pos (tokListToAst toks) body, c5)
    8 => do
      (body, c2) <- readSynAst nTok nRule fuel c1
      Right (AstFoldMany body, c2)
    9 => do
      (inner, c2) <- readSynAst nTok nRule fuel c1
      Right (AstSpanned inner, c2)
    10 => do
      (ctrlTag, c2) <- readU8 c1
      (arg0, c3) <- readU32 c2
      (arg1, c4) <- readU8 c3
      op <- decodeControlOp ctrlTag arg0 arg1
      (inner, c5) <- readSynAst nTok nRule fuel c4
      Right (AstControl op inner, c5)
    _ => Left (ErrBadWire ("unknown EncSynAst tag " ++ show tag))

readAssoc : Cursor -> Either KernelErr (Assoc, Cursor)
readAssoc c = do
  (b, c1) <- readU8 c
  case b of
    0 => Right (LeftAssoc, c1)
    1 => Right (RightAssoc, c1)
    2 => Right (NonAssoc, c1)
    _ => Left (ErrBadWire ("invalid Assoc tag " ++ show b))

readPrecEdge : (nG : Nat) -> Cursor -> Either KernelErr (PrecEdge (Fin nG), Cursor)
readPrecEdge nG c = do
  (tU32, c1) <- readU32 c
  (lU32, c2) <- readU32 c1
  case (natToFin (cast tU32) nG, natToFin (cast lU32) nG) of
    (Just tf, Just lf) => Right (MkPrecEdge tf lf, c2)
    _ => Left (ErrBadWire "precedence edge group out of bounds")

readPrecSpec : (nG : Nat) -> Bits8 -> Cursor -> Either KernelErr (PrecSpec (Fin nG), Cursor)
readPrecSpec _ 0 c = Right (Closed, c)
readPrecSpec nG 1 c = do
  (gU32, c1) <- readU32 c
  case natToFin (cast gU32) nG of
    Just gf => Right (InGroup gf, c1)
    Nothing => Left (ErrBadWire ("precedence group out of bounds: " ++ show gU32))
readPrecSpec nG 2 c = do
  (lU32, c1) <- readU32 c
  (rU32, c2) <- readU32 c1
  case (natToFin (cast lU32) nG, natToFin (cast rU32) nG) of
    (Just lf, Just rf) => Right (Asymmetric lf rf, c2)
    _ => Left (ErrBadWire "asymmetric precedence group out of bounds")
readPrecSpec _ tag _ = Left (ErrBadWire ("invalid PrecSpec tag " ++ show tag))

readPrecBranch : (nTok, nRule, nG : Nat) -> Cursor ->
                 Either KernelErr (CorePrecBranch nTok nRule nG, Cursor)
readPrecBranch nTok nRule nG c = do
  (origBr, c1) <- readU32 c
  (precTag, c2) <- readU8 c1
  (pspec, c3) <- readPrecSpec nG precTag c2
  (body, c4) <- readSynAst nTok nRule (cast (remaining c3)) c3
  Right (MkCorePrecBranch (cast origBr) pspec body, c4)

decodeIncomp : Bool -> Bits8 -> Either KernelErr IncomparablePolicy
decodeIncomp incompIsAmbig 0 = Right (if incompIsAmbig then AmbiguousIncomparable else RejectIncomparable)
decodeIncomp _ 1 = Right AmbiguousIncomparable
decodeIncomp _ b = Left (ErrBadWire ("invalid IncomparablePolicy tag " ++ show b))

joinStrWith : String -> List String -> String
joinStrWith _ [] = ""
joinStrWith _ [x] = x
joinStrWith sep (x :: xs) = x ++ sep ++ joinStrWith sep xs

readRuleDef : (nTok, nRule : Nat) -> (incompIsAmbig : Bool) -> Cursor ->
              Either KernelErr ((String, CoreRuleBody nTok nRule), Cursor)
readRuleDef nTok nRule incompIsAmbig c = do
  (nm, c1) <- readText c
  (bodyTag, c2) <- readU8 c1
  case bodyTag of
    0 => do
      (ast, c3) <- readSynAst nTok nRule (cast (remaining c2)) c2
      Right ((nm, CorePlain ast), c3)
    1 => do
      (nGU32, c3) <- readU32 c2
      let nG : Nat = cast nGU32
      (incompB, c4) <- readU8 c3
      effIncomp <- decodeIncomp incompIsAmbig incompB
      (assocs, c5) <-
        if cast nGU32 > remaining c4
          then Left (ErrBadWire "precedence group count exceeds remaining bytes")
          else readExactVect nG readAssoc c4
      (nEdgesU32, c6) <- readU32 c5
      (edges, c7) <-
        if cast nEdgesU32 > div (remaining c6) 8
          then Left (ErrBadWire "precedence edge count exceeds remaining bytes")
          else readExactList (cast nEdgesU32) (readPrecEdge nG) [<] c6
      dag <- case buildPrecDag {g = Fin nG} edges (\i => index i assocs) of
               Left cyc => Left (ErrGrammar ("precedence DAG cycle: " ++ joinStrWith " -> " (map (show . finToNat) cyc)))
               Right d  => Right (corePrecDagFromAcyclic {g = Fin nG} d effIncomp)
      (nBrU32, c8) <- readU32 c7
      (brs, c9) <-
        if cast nBrU32 > remaining c8
          then Left (ErrBadWire "precedence branch count exceeds remaining bytes")
          else readExactList (cast nBrU32) (readPrecBranch nTok nRule nG) [<] c8
      Right ((nm, CorePrec nG dag brs), c9)
    _ => Left (ErrBadWire ("unknown rule body tag " ++ show bodyTag))

record DecodedSpec where
  constructor MkDecodedSpec
  nTok            : Nat
  nRules          : Nat
  incompIsAmbig   : Bool
  strictShadowing : Bool
  toks            : Vect nTok DecTok
  ruleNames       : Vect nRules String
  core            : CoreGrammar nTok

decodeSpec : Packed -> Either KernelErr DecodedSpec
decodeSpec packed = do
  let c0 = cursor packed
  (m0, c1) <- readU8 c0
  (m1, c2) <- readU8 c1
  (m2, c3) <- readU8 c2
  (m3, c4) <- readU8 c3
  if m0 /= 0x54 || m1 /= 0x47 || m2 /= 0x53 || m3 /= 0x31
    then Left (ErrBadWire "bad TGS1 magic")
    else do
      (flags, c5) <- readU32 c4
      let incompIsAmbig   = (flags .&. 1) /= 0
      let strictShadowing = (flags .&. 2) /= 0
      (nTokU32, c6) <- readU32 c5
      let nTok : Nat = cast nTokU32
      if cast nTokU32 > remaining c6
        then Left (ErrBadWire "token count exceeds remaining bytes")
        else do
          (toks, c7) <- readExactVect nTok readDecTok c6
          (entryU32, c8) <- readU32 c7
          (nRuleU32, c9) <- readU32 c8
          let nRules : Nat = cast nRuleU32
          if cast nRuleU32 > remaining c9
            then Left (ErrBadWire "rule count exceeds remaining bytes")
            else case natToFin (cast entryU32) nRules of
              Nothing => Left (ErrBadWire ("entryRule out of bounds: " ++ show entryU32))
              Just entryFin => do
                (rulePairs, c10) <- readExactVect nRules (readRuleDef nTok nRules incompIsAmbig) c9
                if remaining c10 /= 0
                  then Left (ErrBadWire "trailing bytes in TGS1 spec")
                  else
                    let rNames = map fst rulePairs
                        rBodies = map snd rulePairs
                        roleFn : Fin nTok -> TokRole = \i => (index i toks).role
                        core = mkCoreGrammar nRules (MkRuleId entryFin) rBodies roleFn
                    in Right (MkDecodedSpec nTok nRules incompIsAmbig strictShadowing toks rNames core)

------------------------------------------------------------------------------
-- Compiling DecodedSpec -> CompiledDfa + VerifiedGrammar
------------------------------------------------------------------------------

tokNameLookup : Vect nTok DecTok -> Fin nTok -> String
tokNameLookup toks i = (index i toks).name

ruleNameLookup : {nRules : Nat} -> Vect nRules String -> Nat -> String
ruleNameLookup {nRules} rNames r =
  case natToFin r nRules of
    Just f  => index f rNames
    Nothing => "rule_" ++ show r

compileDecodedLexer : (ds : DecodedSpec) -> Either KernelErr (CompiledDfa ds.nTok)
compileDecodedLexer ds =
  let roleFn : Fin ds.nTok -> TokRole = \i => (index i ds.toks).role
      spec : LexSpec (Fin ds.nTok) roleFn =
        MkLexSpec (allFinsVect ds.nTok)
                  (\i => let dt = index i ds.toks in MkTokenDecl i dt.rx dt.overlap)
      res = if ds.strictShadowing
              then compileLexerStrict {tok = Fin ds.nTok} {rule = Nat} {role = roleFn} spec
              else compileLexer {tok = Fin ds.nTok} {rule = Nat} {role = roleFn} spec
  in case res of
       Right dfa => Right dfa
       Left probs =>
         let msg = joinStrWith "; " (map (renderGrammarProblem (tokNameLookup ds.toks) (ruleNameLookup ds.ruleNames)) probs)
         in Left (ErrGrammar msg)

compileDecodedGrammar : (ds : DecodedSpec) -> CompiledDfa ds.nTok ->
                        Either KernelErr (VerifiedGrammar ds.nTok)
compileDecodedGrammar ds dfa =
  case compileCoreGrammar ds.core dfa.coAccept of
    Right vg => Right vg
    Left prob =>
      let fmtTok : TokId ds.nTok -> String = \t => tokNameLookup ds.toks (finOf t)
      in Left (ErrGrammar (renderGrammarProblem fmtTok (ruleNameLookup ds.ruleNames) prob))

------------------------------------------------------------------------------
-- Pure Maximal-Munch + Lazy Reps Lexer over `Linear.Packed`
------------------------------------------------------------------------------

record PureDfaState where
  constructor MkPureDfaState
  accKind : Int
  isSkip  : Bool
  inCycle : Bool
  trans   : IntMap Int

record PureDfa where
  constructor MkPureDfa
  startState     : Int
  hasNonAccCycle : Bool
  byteClass      : Bits8 -> Bits8
  states         : IntMap PureDfaState

buildRowMap : (cls : Int) -> List Int16 -> IntMap Int -> IntMap Int
buildRowMap _ [] mp = mp
buildRowMap cls (t :: ts) mp =
  let ti : Int = cast t
      mp1 = if ti >= 0 then imInsert cls ti mp else mp
  in buildRowMap (cls + 1) ts mp1

splitRow : Nat -> List a -> (List a, List a)
splitRow Z xs = ([], xs)
splitRow _ [] = ([], [])
splitRow (S k) (x :: xs) =
  let (a, b) = splitRow k xs
  in (x :: a, b)

buildPureDfaStates : {nTok : Nat} -> (dfa : CompiledDfa nTok) ->
                     (sIdx : Int) -> List (Fin dfa.nStates) -> List Int16 ->
                     IntMap PureDfaState -> IntMap PureDfaState
buildPureDfaStates _ _ [] _ acc = acc
buildPureDfaStates dfa sIdx (sf :: rest) flatTrans acc =
  let (rowList, remTrans) = splitRow dfa.nClasses flatTrans
      rowMap = buildRowMap 0 rowList IMEmpty
      st = MkPureDfaState
             (cast (index sf dfa.acceptKind))
             (index sf dfa.acceptIsSkip)
             (member sf dfa.inNonAccCycle)
             rowMap
  in buildPureDfaStates dfa (sIdx + 1) rest remTrans (imInsert sIdx st acc)

compilePureDfa : {nTok : Nat} -> CompiledDfa nTok -> PureDfa
compilePureDfa dfa =
  let stMap = buildPureDfaStates dfa 0 (allFinsList dfa.nStates) (toList dfa.trans) IMEmpty
  in MkPureDfa dfa.startState dfa.hasNonAccCycle (byteClassOf dfa) stMap

record PureTok where
  constructor MkPureTok
  tokId     : Int
  startByte : Int
  endByte   : Int
  startCol  : Int

record ScanInnerSt where
  constructor MkScanInnerSt
  siState    : Int
  siPos      : Int
  siLine     : Int
  siCol      : Int
  siAccKind  : Int
  siAccSkip  : Bool
  siAccEnd   : Int
  siAccLine  : Int
  siAccCol   : Int
  siVisCycle : List (Int, Int)

record ScanOuterSt where
  constructor MkScanOuterSt
  soPos      : Int
  soLine     : Int
  soCol      : Int
  soRepsFail : IntMap ()
  soToks     : SnocList PureTok

insertRepsPairs : Int -> List (Int, Int) -> IntMap () -> IntMap ()
insertRepsPairs _ [] mp = mp
insertRepsPairs stride ((s, p) :: rest) mp =
  insertRepsPairs stride rest (imInsert (s * stride + p) () mp)

readByteAt : Cursor -> Int -> Maybe Bits8
readByteAt base pos =
  case seek pos base of
    Left _ => Nothing
    Right c => case byte c of
      Left _ => Nothing
      Right (b, _) => Just b

lexPure : PureDfa -> Packed -> Either KernelErr (List PureTok)
lexPure pdfa input =
  let base = cursor input
      totalLen = remaining base
      stride = totalLen + 1
  in if totalLen <= 0
       then Right []
       else if pdfa.startState < 0
         then let b0 = fromMaybe 0 (readByteAt base 0)
              in Left (ErrLex 0 1 1 b0)
         else
           let initOuter = MkScanOuterSt 0 1 1 IMEmpty [<]
           in case whilePure 28 initOuter (outerStep base totalLen stride) of
                Left res => res
                Right st => Right (st.soToks <>> [])
  where
    innerStep : Cursor -> Int -> Int -> IntMap () -> ScanInnerSt ->
                Either ScanInnerSt ScanInnerSt
    innerStep base totalLen stride repsFail si =
      if si.siPos >= totalLen
        then Left si
        else case imLookup si.siState pdfa.states of
               Nothing => Left si
               Just stRec =>
                 if pdfa.hasNonAccCycle && stRec.inCycle && isJust (imLookup (si.siState * stride + si.siPos) repsFail)
                   then Left si
                   else case readByteAt base si.siPos of
                          Nothing => Left si
                          Just b =>
                            let cls : Int = cast (pdfa.byteClass b)
                            in case imLookup cls stRec.trans of
                                 Nothing => Left si
                                 Just nxt =>
                                   let nextPos  = si.siPos + 1
                                       nextLine = if b == 10 then si.siLine + 1 else si.siLine
                                       nextCol  = if b == 10 then 1 else si.siCol + 1
                                   in case imLookup nxt pdfa.states of
                                        Nothing => Left si
                                        Just nxtRec =>
                                          if nxtRec.accKind >= 0
                                            then Right (MkScanInnerSt nxt nextPos nextLine nextCol
                                                                      nxtRec.accKind nxtRec.isSkip
                                                                      nextPos nextLine nextCol [])
                                            else
                                              let vis' = if pdfa.hasNonAccCycle && nxtRec.inCycle
                                                           then (nxt, nextPos) :: si.siVisCycle
                                                           else si.siVisCycle
                                              in Right (MkScanInnerSt nxt nextPos nextLine nextCol
                                                                      si.siAccKind si.siAccSkip
                                                                      si.siAccEnd si.siAccLine si.siAccCol vis')

    outerStep : Cursor -> Int -> Int -> ScanOuterSt ->
                Either (Either KernelErr (List PureTok)) ScanOuterSt
    outerStep base totalLen stride so =
      if so.soPos >= totalLen
        then Left (Right (so.soToks <>> []))
        else
          let initIn = MkScanInnerSt pdfa.startState so.soPos so.soLine so.soCol
                                     (-1) False (-1) so.soLine so.soCol []
              doneIn = case whilePure 28 initIn (innerStep base totalLen stride so.soRepsFail) of
                         Left r  => r
                         Right r => r
              reps1 = if pdfa.hasNonAccCycle && not (isNil doneIn.siVisCycle)
                        then insertRepsPairs stride doneIn.siVisCycle so.soRepsFail
                        else so.soRepsFail
          in if doneIn.siAccKind < 0 || doneIn.siAccEnd <= so.soPos
               then
                 let badB = fromMaybe 0 (readByteAt base so.soPos)
                 in Left (Left (ErrLex (cast so.soPos) (cast so.soLine) (cast so.soCol) badB))
               else
                 let toks1 = if doneIn.siAccSkip
                               then so.soToks
                               else so.soToks :< MkPureTok doneIn.siAccKind so.soPos doneIn.siAccEnd so.soCol
                 in Right (MkScanOuterSt doneIn.siAccEnd doneIn.siAccLine doneIn.siAccCol reps1 toks1)

------------------------------------------------------------------------------
-- Pure Batch GLL + Leo + 1-Token FIRST Lookahead + Pure SPPF Walker
------------------------------------------------------------------------------

data PSlotKind : (nTok : Nat) -> Type where
  PSlotEnd     : PSlotKind nTok
  PSlotTok     : (tokId : Int) -> PSlotKind nTok
  PSlotCall    : (targetState : Int) -> PSlotKind nTok
  PSlotGuard   : (positive : Bool) -> (mask : BitMask nTok) -> PSlotKind nTok
  PSlotControl : (op : ControlOp) -> PSlotKind nTok

record PGllSlot (nTok : Nat) where
  constructor MkPGllSlot
  slotId     : Int
  stateId    : Int
  branchIdx  : Int
  origRule   : Int
  origBranch : Int
  dotPos     : Int
  synBefore  : Int
  isEnd      : Bool
  kind       : PSlotKind nTok

dummyPSlot : PGllSlot nTok
dummyPSlot = MkPGllSlot 0 0 0 0 0 0 0 True PSlotEnd

record PGllBranch (nTok : Nat) where
  constructor MkPGllBranch
  firstSlot   : Int
  branchIdx   : Int
  origRule    : Int
  origBranch  : Int
  isNullable  : Bool
  predictMask : BitMask nTok

record PGllState (nTok : Nat) where
  constructor MkPGllState
  stateId  : Int
  origRule : Int
  branches : List (PGllBranch nTok)

dummyPState : PGllState nTok
dummyPState = MkPGllState 0 0 []

record PGllTable (nTok : Nat) where
  constructor MkPGllTable
  nStates    : Int
  nSlots     : Int
  nTokInt    : Int
  entryState : Int
  usesLayout : Bool
  slotsMap   : IntMap (PGllSlot nTok)
  statesMap  : IntMap (PGllState nTok)

pSlotAt : PGllTable nTok -> Int -> PGllSlot nTok
pSlotAt tbl sid = fromMaybe dummyPSlot (imLookup sid tbl.slotsMap)

pStateAt : PGllTable nTok -> Int -> PGllState nTok
pStateAt tbl stId = fromMaybe dummyPState (imLookup stId tbl.statesMap)

symToPSlotKind : FlatSym nTok nSt -> (PSlotKind nTok, Bool)
symToPSlotKind (SymTok tok)     = (PSlotTok (intOf tok), True)
symToPSlotKind (SymCall target) = (PSlotCall (intOf target), True)
symToPSlotKind (SymGuard p m)   = (PSlotGuard p m, False)
symToPSlotKind (SymControl op)  = (PSlotControl op, False)

compilePBranchSlots : (stId, brIdx, origRule, origBranch, dotPos, synCnt, nextSlotId : Int) ->
                      List (FlatSym nTok nSt) -> IntMap (PGllSlot nTok) ->
                      (Int, IntMap (PGllSlot nTok))
compilePBranchSlots stId brIdx origRule origBranch dotPos synCnt sid [] smap =
  let endSlot = MkPGllSlot sid stId brIdx origRule origBranch dotPos synCnt True PSlotEnd
  in (sid + 1, imInsert sid endSlot smap)
compilePBranchSlots stId brIdx origRule origBranch dotPos synCnt sid (sym :: rest) smap =
  let (sk, isSyn) = symToPSlotKind sym
      sl = MkPGllSlot sid stId brIdx origRule origBranch dotPos synCnt False sk
      smap1 = imInsert sid sl smap
      synNext = if isSyn then synCnt + 1 else synCnt
  in compilePBranchSlots stId brIdx origRule origBranch (dotPos + 1) synNext (sid + 1) rest smap1

compilePStateBranches : (stId : Int) -> List (FlatBranch nTok nSt, BitMask nTok) ->
                        Int -> IntMap (PGllSlot nTok) -> SnocList (PGllBranch nTok) ->
                        (Int, IntMap (PGllSlot nTok), List (PGllBranch nTok))
compilePStateBranches _ [] nextSid smap acc = (nextSid, smap, acc <>> [])
compilePStateBranches stId ((br, pMask) :: rest) nextSid smap acc =
  let firstSid = nextSid
      (nextSid1, smap1) = compilePBranchSlots stId (cast br.branchIdx) (cast br.origRule)
                                              (cast br.origBranch) 0 0 firstSid br.rhs smap
      meta = MkPGllBranch firstSid (cast br.branchIdx) (cast br.origRule) (cast br.origBranch)
                          br.isNullable pMask
  in compilePStateBranches stId rest nextSid1 smap1 (acc :< meta)

compileAllPStates : {nTok : Nat} -> (g : FlatGrammar nTok) -> AnalysisResult nTok g.nStates ->
                    List (Fin g.nStates) -> Int ->
                    IntMap (PGllSlot nTok) -> IntMap (PGllState nTok) ->
                    (Int, IntMap (PGllSlot nTok), IntMap (PGllState nTok))
compileAllPStates _ _ [] nextSid slotM stateM = (nextSid, slotM, stateM)
compileAllPStates g an (stFin :: rest) nextSid slotM stateM =
  let stRec = index stFin g.states
      stId  = finToInt stFin
      preds = index stFin an.branchPredict
      (nextSid1, slotM1, brs) = compilePStateBranches stId (zip stRec.branches preds) nextSid slotM [<]
      stMeta = MkPGllState stId (cast stRec.origRule) brs
  in compileAllPStates g an rest nextSid1 slotM1 (imInsert stId stMeta stateM)

buildPGllTable : {nTok : Nat} -> VerifiedGrammar nTok -> PGllTable nTok
buildPGllTable {nTok} vg =
  withVerifiedGrammar vg $ \g, _, an, _ =>
    let (nSlots, slotM, stateM) = compileAllPStates g an (allFinsList g.nStates) 0 IMEmpty IMEmpty
    in MkPGllTable (cast g.nStates) nSlots (cast nTok) (intOf g.entryState) g.usesLayout slotM stateM

memberIntMask : {nTok : Nat} -> Int -> BitMask nTok -> Bool
memberIntMask {nTok} i m =
  if i < 0 then False
  else case natToFin (cast i) nTok of
         Just f  => member f m
         Nothing => False

-- Pure SPPF & Leo types

record PFam where
  constructor MkPFam
  pfOrigRule   : Int
  pfOrigBranch : Int
  pfLeft       : Int
  pfRight      : Int

pfEq : PFam -> PFam -> Bool
pfEq a b =
  a.pfOrigRule == b.pfOrigRule &&
  a.pfOrigBranch == b.pfOrigBranch &&
  a.pfLeft == b.pfLeft &&
  a.pfRight == b.pfRight

addUniquePFam : PFam -> List PFam -> List PFam
addUniquePFam f [] = [f]
addUniquePFam f (x :: xs) = if pfEq f x then x :: xs else x :: addUniquePFam f xs

record PLeoFam where
  constructor MkPLeoFam
  plInnerStep : Int
  plTailNode  : Int

plEq : PLeoFam -> PLeoFam -> Bool
plEq a b = a.plInnerStep == b.plInnerStep && a.plTailNode == b.plTailNode

addUniquePLeo : PLeoFam -> List PLeoFam -> List PLeoFam
addUniquePLeo l [] = [l]
addUniquePLeo l (x :: xs) = if plEq l x then x :: xs else x :: addUniquePLeo l xs

record PLeoStep where
  constructor MkPLeoStep
  lsOrigRule   : Int
  lsOrigBranch : Int
  lsLeftPos    : Int
  lsLeftChild  : Int
  lsParentStep : Int

data PSppfKind
  = PLeaf Int Int Int Int       -- tokId, tokPos, startByte, endByte
  | PInter Int Int Int Int Int  -- stateId, branchIdx, dotPos, leftPos, rightPos
  | PNonterm Int Int Int Int    -- stateId, origRule, leftPos, rightPos

record PSppfNode where
  constructor MkPSppfNode
  pnId    : Int
  pnKind  : PSppfKind
  pnFams  : List PFam
  pnLeos  : List PLeoFam

record PGssEdge where
  constructor MkPGssEdge
  peNextSlot     : Int
  peLeftNode     : Int
  peParentGss    : Int
  peLayoutCol    : Int
  peLeoTarget    : Int
  peLeoInnerStep : Int

edgeEq : Int -> Int -> Int -> PGssEdge -> Bool
edgeEq ns lf par e =
  e.peNextSlot == ns && e.peLeftNode == lf && e.peParentGss == par

record PGssNode where
  constructor MkPGssNode
  pgId        : Int
  pgStateId   : Int
  pgStartPos  : Int
  pgLayoutCol : Int
  pgEdges     : List PGssEdge

record PFrontierItem where
  constructor MkPFrontierItem
  pfSlot      : Int
  pfLeftNode  : Int
  pfGssId     : Int
  pfLayoutCol : Int

data PWork
  = PWDesc Int Int Int Int         -- slotId, leftNode, gssId, layoutCol
  | PWComplete Int Int Int Int Int -- origRule, origBranch, leftNode, rightNode, gssId
  | PWLeo Int Int Int              -- targetGss, innerStep, tailNode

record PGllCtx (nTok : Nat) where
  constructor MkPGllCtx
  pcTable      : PGllTable nTok
  pcTokMap     : IntMap PureTok
  pcTokCount   : Int
  pcTextLen    : Int
  pcPrune      : Bool
  pcBuildSppf  : Bool
  pcPos        : Int
  pcCurTok     : Int
  pcRootGss    : Int
  pcNextGss    : Int
  pcNextNode   : Int
  pcNextLeo    : Int
  pcGssMap     : IntMap PGssNode
  pcSppfMap    : IntMap PSppfNode
  pcLeoMap     : IntMap PLeoStep
  -- Per-step ephemeral maps (reset at each token position):
  pcGssHere    : IntMap (List (Int, Int))            -- stateId -> [(lCol, gssId)]
  pcPoppedHere : IntMap Int                          -- gssId -> sppfNodeId
  pcInterHere  : IntMap (List (Int, Int))            -- parentGss -> [(slotId, sppfNodeId)]
  pcSeenHere   : IntMap (List (Int, Int, Int))       -- gssId -> [(slotId, leftNode, lCol)]
  pcFrontier   : IntMap (List PFrontierItem)         -- tokId -> items
  pcWork       : SnocList PWork
  pcNewEdges   : SnocList (Int, PGssEdge)
  pcAccept     : Int
  pcLayoutErr  : Maybe (Int, Int, Int)               -- (byteOff, expCol, actCol)

evalPureLayout : IntMap PureTok -> Int -> Int -> Int -> LayoutOp -> Either (Int, Int) Int
evalPureLayout tokMap tokCount pos activeCol op =
  let atEof = pos >= tokCount
      curCol = if atEof then 0 else case imLookup pos tokMap of
                                      Just tk => tk.startCol
                                      Nothing => 0
  in case op of
       Block =>
         if atEof || activeCol < 0 || curCol >= activeCol then Right curCol else Left (activeCol, curCol)
       BlockAfter =>
         if atEof || activeCol < 0 || curCol > activeCol then Right curCol else Left (activeCol + 1, curCol)
       NonEmptyBlock =>
         if not atEof && (activeCol < 0 || curCol >= activeCol) then Right curCol
         else Left (if activeCol < 0 then 0 else activeCol, curCol)
       NonEmptyBlockAfter =>
         if not atEof && (activeCol < 0 || curCol > activeCol) then Right curCol
         else Left (if activeCol < 0 then 1 else activeCol + 1, curCol)
       CheckAtEnd =>
         if atEof || activeCol < 0 || curCol < activeCol then Right activeCol else Left (activeCol, curCol)
       CheckContinue =>
         if not atEof && (activeCol < 0 || curCol == activeCol) then Right activeCol else Left (activeCol, curCol)
       MustContinue =>
         if not atEof && (activeCol < 0 || curCol > activeCol) then Right activeCol else Left (activeCol + 1, curCol)

pSeenContains : Int -> Int -> Int -> List (Int, Int, Int) -> Bool
pSeenContains _ _ _ [] = False
pSeenContains sl lf lc ((s0, l0, c0) :: rest) =
  if s0 == sl && l0 == lf && c0 == lc then True else pSeenContains sl lf lc rest

pEnqueueDesc : Int -> Int -> Int -> Int -> PGllCtx nTok -> PGllCtx nTok
pEnqueueDesc slotId left gssId lCol ctx =
  let old = fromMaybe [] (imLookup gssId ctx.pcSeenHere)
  in if pSeenContains slotId left lCol old
       then ctx
       else { pcSeenHere := imInsert gssId ((slotId, left, lCol) :: old) ctx.pcSeenHere
            , pcWork := ctx.pcWork :< PWDesc slotId left gssId lCol
            } ctx

pAddFrontier : Int -> PFrontierItem -> PGllCtx nTok -> PGllCtx nTok
pAddFrontier tokId item ctx =
  let old = fromMaybe [] (imLookup tokId ctx.pcFrontier)
  in { pcFrontier := imInsert tokId (item :: old) ctx.pcFrontier } ctx

pLookupPairList : Int -> List (Int, Int) -> Maybe Int
pLookupPairList _ [] = Nothing
pLookupPairList k ((k0, v0) :: rest) = if k0 == k then Just v0 else pLookupPairList k rest

pInternInter : Int -> Int -> Int -> Int -> Int -> Int -> PGllCtx nTok -> (Int, PGllCtx nTok)
pInternInter slotId parentGss origRule origBranch left right ctx =
  if not ctx.pcBuildSppf
    then (0, ctx)
    else
      let fam = MkPFam origRule origBranch left right
          oldList = fromMaybe [] (imLookup parentGss ctx.pcInterHere)
      in case pLookupPairList slotId oldList of
           Just existing =>
             case imLookup existing ctx.pcSppfMap of
               Nothing => (existing, ctx)
               Just nd =>
                 let nd1 = { pnFams := addUniquePFam fam nd.pnFams } nd
                 in (existing, { pcSppfMap := imInsert existing nd1 ctx.pcSppfMap } ctx)
           Nothing =>
             let sl = pSlotAt ctx.pcTable slotId
                 sPos = case imLookup parentGss ctx.pcGssMap of
                          Just pn => pn.pgStartPos
                          Nothing => ctx.pcPos
                 nid = ctx.pcNextNode
                 nd = MkPSppfNode nid (PInter sl.stateId sl.branchIdx sl.dotPos sPos ctx.pcPos) [fam] []
             in (nid, { pcNextNode := nid + 1
                      , pcSppfMap := imInsert nid nd ctx.pcSppfMap
                      , pcInterHere := imInsert parentGss ((slotId, nid) :: oldList) ctx.pcInterHere
                      } ctx)

pPushCont : Int -> Int -> Int -> Int -> Int -> PGllCtx nTok -> PGllCtx nTok
pPushCont nextSlot left parentGss child lCol ctx =
  let sl = pSlotAt ctx.pcTable nextSlot
  in if sl.isEnd
       then { pcWork := ctx.pcWork :< PWComplete sl.origRule sl.origBranch left child parentGss } ctx
       else if sl.synBefore <= 1
         then pEnqueueDesc nextSlot child parentGss lCol ctx
         else
           let (interId, ctx1) = pInternInter nextSlot parentGss sl.origRule sl.origBranch left child ctx
           in pEnqueueDesc nextSlot interId parentGss lCol ctx1

pSeedBranches : {nTok : Nat} -> Int -> Int -> List (PGllBranch nTok) -> PGllCtx nTok -> PGllCtx nTok
pSeedBranches _ _ [] ctx = ctx
pSeedBranches gssId lCol (br :: rest) ctx =
  let admit = if not ctx.pcPrune then True
              else if ctx.pcCurTok >= 0 then memberIntMask ctx.pcCurTok br.predictMask
              else br.isNullable
      ctx1 = if not admit
               then ctx
               else
                 let sl = pSlotAt ctx.pcTable br.firstSlot
                 in case sl.kind of
                      PSlotTok t =>
                        if not ctx.pcPrune || ctx.pcCurTok == t
                          then pAddFrontier t (MkPFrontierItem br.firstSlot (-1) gssId lCol) ctx
                          else ctx
                      PSlotEnd        => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                      PSlotCall _     => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                      PSlotGuard _ _  => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                      PSlotControl _  => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
  in pSeedBranches gssId lCol rest ctx1

pGssFor : {nTok : Nat} -> Int -> Int -> PGllCtx nTok -> (Int, Bool, PGllCtx nTok)
pGssFor stateId lCol ctx =
  let keyCol = if ctx.pcTable.usesLayout then lCol else (-1)
      oldList = fromMaybe [] (imLookup stateId ctx.pcGssHere)
  in case pLookupPairList keyCol oldList of
       Just existing => (existing, False, ctx)
       Nothing =>
         let gid = ctx.pcNextGss
             node = MkPGssNode gid stateId ctx.pcPos keyCol []
             ctx1 = { pcNextGss := gid + 1
                    , pcGssMap := imInsert gid node ctx.pcGssMap
                    , pcGssHere := imInsert stateId ((keyCol, gid) :: oldList) ctx.pcGssHere
                    } ctx
             stMeta = pStateAt ctx1.pcTable stateId
             ctx2 = pSeedBranches gid keyCol stMeta.branches ctx1
         in (gid, True, ctx2)

pHasEdge : Int -> Int -> Int -> List PGssEdge -> Bool
pHasEdge _ _ _ [] = False
pHasEdge ns lf par (e :: es) = if edgeEq ns lf par e then True else pHasEdge ns lf par es

pProcessDesc : {nTok : Nat} -> Int -> Int -> Int -> Int -> PGllCtx nTok -> PGllCtx nTok
pProcessDesc slotId left gssId lCol ctx =
  let sl = pSlotAt ctx.pcTable slotId
  in case sl.kind of
       PSlotEnd =>
         { pcWork := ctx.pcWork :< PWComplete sl.origRule sl.origBranch left (-1) gssId } ctx
       PSlotTok t =>
         if not ctx.pcPrune || ctx.pcCurTok == t
           then pAddFrontier t (MkPFrontierItem slotId left gssId lCol) ctx
           else ctx
       PSlotGuard positive mask =>
         let hit = if ctx.pcCurTok >= 0 then memberIntMask ctx.pcCurTok mask else False
             ok  = if positive then hit else not hit
         in if ok then pEnqueueDesc (slotId + 1) left gssId lCol ctx else ctx
       PSlotControl op =>
         case op of
           Layout lop =>
             case evalPureLayout ctx.pcTokMap ctx.pcTokCount ctx.pcPos lCol lop of
               Right lCol1 => pEnqueueDesc (slotId + 1) left gssId lCol1 ctx
               Left (expC, actC) =>
                 let off = case imLookup ctx.pcPos ctx.pcTokMap of
                             Just tk => tk.startByte
                             Nothing => ctx.pcTextLen
                 in { pcLayoutErr := Just (off, expC, actC) } ctx
           Commit       => pEnqueueDesc (slotId + 1) left gssId lCol ctx
           WithFlag _ _ => pEnqueueDesc (slotId + 1) left gssId lCol ctx
           Label _      => pEnqueueDesc (slotId + 1) left gssId lCol ctx
           Hide         => pEnqueueDesc (slotId + 1) left gssId lCol ctx
           EmitSide _   => pEnqueueDesc (slotId + 1) left gssId lCol ctx
       PSlotCall targetSt =>
         let (vId, created, ctx1) = pGssFor targetSt lCol ctx
             nextSl = slotId + 1
         in case imLookup vId ctx1.pcGssMap of
              Nothing => ctx1
              Just vNode =>
                if pHasEdge nextSl left gssId vNode.pgEdges
                  then ctx1
                  else
                    let edge = MkPGssEdge nextSl left gssId lCol (-1) (-1)
                        vNode1 = { pgEdges := edge :: vNode.pgEdges } vNode
                        ctx2 = { pcGssMap := imInsert vId vNode1 ctx1.pcGssMap
                               , pcNewEdges := ctx1.pcNewEdges :< (vId, edge)
                               } ctx1
                    in if created
                         then ctx2
                         else case imLookup vId ctx2.pcPoppedHere of
                                Just poppedNid => pPushCont nextSl left gssId poppedNid lCol ctx2
                                Nothing        => ctx2

pPopEdges : Int -> List PGssEdge -> PGllCtx nTok -> PGllCtx nTok
pPopEdges _ [] ctx = ctx
pPopEdges nid (e :: rest) ctx =
  let ctx1 = if e.peLeoTarget >= 0
               then { pcWork := ctx.pcWork :< PWLeo e.peLeoTarget e.peLeoInnerStep nid } ctx
               else pPushCont e.peNextSlot e.peLeftNode e.peParentGss nid e.peLayoutCol ctx
  in pPopEdges nid rest ctx1

pCompleteWith : Int -> Maybe PFam -> Maybe PLeoFam -> PGllCtx nTok -> PGllCtx nTok
pCompleteWith gssId mFam mLeo ctx =
  case imLookup gssId ctx.pcPoppedHere of
    Just existing =>
      if not ctx.pcBuildSppf then ctx
      else case imLookup existing ctx.pcSppfMap of
             Nothing => ctx
             Just nd =>
               let nd1 = case mFam of
                           Just f  => { pnFams := addUniquePFam f nd.pnFams } nd
                           Nothing => nd
                   nd2 = case mLeo of
                           Just l  => { pnLeos := addUniquePLeo l nd1.pnLeos } nd1
                           Nothing => nd1
               in { pcSppfMap := imInsert existing nd2 ctx.pcSppfMap } ctx
    Nothing =>
      let (nid, ctx1) =
            if ctx.pcBuildSppf
              then
                let id0 = ctx.pcNextNode
                    (stId, sPos) = case imLookup gssId ctx.pcGssMap of
                                     Just g  => (g.pgStateId, g.pgStartPos)
                                     Nothing => (0, ctx.pcPos)
                    origR = (pStateAt ctx.pcTable stId).origRule
                    fams = case mFam of Just f => [f]; Nothing => []
                    leos = case mLeo of Just l => [l]; Nothing => []
                    nd = MkPSppfNode id0 (PNonterm stId origR sPos ctx.pcPos) fams leos
                in (id0, { pcNextNode := id0 + 1, pcSppfMap := imInsert id0 nd ctx.pcSppfMap } ctx)
              else (0, ctx)
          acc1 = if gssId == ctx1.pcRootGss then nid else ctx1.pcAccept
          ctx2 = { pcPoppedHere := imInsert gssId nid ctx1.pcPoppedHere
                 , pcAccept := acc1
                 } ctx1
      in case imLookup gssId ctx2.pcGssMap of
           Nothing => ctx2
           Just g  => pPopEdges nid g.pgEdges ctx2

pRunClosure : {nTok : Nat} -> PGllCtx nTok -> PGllCtx nTok
pRunClosure ctx0 =
  let q0 = ctx0.pcWork <>> []
      c0 = { pcWork := [<] } ctx0
  in case whilePure 26 (q0, c0) step of
       Left done    => done
       Right (_, c) => c
  where
    step : (List PWork, PGllCtx nTok) -> Either (PGllCtx nTok) (List PWork, PGllCtx nTok)
    step ([], ctx) =
      case ctx.pcWork <>> [] of
        []   => Left ctx
        more => Right (more, { pcWork := [<] } ctx)
    step (w :: ws, ctx) =
      let ctx1 = case w of
                   PWDesc sl lf gid lc => pProcessDesc sl lf gid lc ctx
                   PWComplete oR oB lf rt gid =>
                     let mf = if ctx.pcBuildSppf then Just (MkPFam oR oB lf rt) else Nothing
                     in pCompleteWith gid mf Nothing ctx
                   PWLeo tgt inSt tailN =>
                     let ml = if ctx.pcBuildSppf then Just (MkPLeoFam inSt tailN) else Nothing
                     in pCompleteWith tgt Nothing ml ctx
      in Right (ws, ctx1)

pUpdateEdgeLeo : Int -> Int -> Int -> Int -> Int -> List PGssEdge -> List PGssEdge
pUpdateEdgeLeo _ _ _ _ _ [] = []
pUpdateEdgeLeo ns lf par tgt stepId (e :: rest) =
  if edgeEq ns lf par e
    then MkPGssEdge e.peNextSlot e.peLeftNode e.peParentGss e.peLayoutCol tgt stepId :: rest
    else e :: pUpdateEdgeLeo ns lf par tgt stepId rest

pFinalizeLeo : List (Int, PGssEdge) -> PGllCtx nTok -> PGllCtx nTok
pFinalizeLeo [] ctx = ctx
pFinalizeLeo ((vId, e) :: rest) ctx =
  let slE = pSlotAt ctx.pcTable e.peNextSlot
  in if not slE.isEnd || e.peParentGss == ctx.pcRootGss
       then pFinalizeLeo rest ctx
       else case imLookup e.peParentGss ctx.pcGssMap of
              Nothing => pFinalizeLeo rest ctx
              Just g =>
                case g.pgEdges of
                  [eg] =>
                    let slEg = pSlotAt ctx.pcTable eg.peNextSlot
                    in if not slEg.isEnd
                         then pFinalizeLeo rest ctx
                         else if eg.peLeoTarget >= 0
                           then
                             let (stepId, ctx1) =
                                   if ctx.pcBuildSppf
                                     then let sid = ctx.pcNextLeo
                                              st  = MkPLeoStep slE.origRule slE.origBranch g.pgStartPos e.peLeftNode eg.peLeoInnerStep
                                          in (sid, { pcNextLeo := sid + 1, pcLeoMap := imInsert sid st ctx.pcLeoMap } ctx)
                                     else (-1, ctx)
                                 ctx2 = case imLookup vId ctx1.pcGssMap of
                                          Nothing => ctx1
                                          Just vN =>
                                            let es' = pUpdateEdgeLeo e.peNextSlot e.peLeftNode e.peParentGss eg.peLeoTarget stepId vN.pgEdges
                                            in { pcGssMap := imInsert vId ({ pgEdges := es' } vN) ctx1.pcGssMap } ctx1
                             in pFinalizeLeo rest ctx2
                           else
                             case imLookup eg.peParentGss ctx.pcGssMap of
                               Nothing => pFinalizeLeo rest ctx
                               Just p =>
                                 let (innerId, ctx1) =
                                       if ctx.pcBuildSppf
                                         then let outerId = ctx.pcNextLeo
                                                  outerSt = MkPLeoStep slEg.origRule slEg.origBranch p.pgStartPos eg.peLeftNode (-1)
                                                  inId    = outerId + 1
                                                  inSt    = MkPLeoStep slE.origRule slE.origBranch g.pgStartPos e.peLeftNode outerId
                                                  lm1     = imInsert outerId outerSt ctx.pcLeoMap
                                                  lm2     = imInsert inId inSt lm1
                                              in (inId, { pcNextLeo := inId + 1, pcLeoMap := lm2 } ctx)
                                         else (-1, ctx)
                                     ctx2 = case imLookup vId ctx1.pcGssMap of
                                              Nothing => ctx1
                                              Just vN =>
                                                let es' = pUpdateEdgeLeo e.peNextSlot e.peLeftNode e.peParentGss p.pgId innerId vN.pgEdges
                                                in { pcGssMap := imInsert vId ({ pgEdges := es' } vN) ctx1.pcGssMap } ctx1
                                 in pFinalizeLeo rest ctx2
                  [] => pFinalizeLeo rest ctx
                  (_ :: _ :: _) => pFinalizeLeo rest ctx

pAdvanceFrontier : Int -> List PFrontierItem -> PGllCtx nTok -> PGllCtx nTok
pAdvanceFrontier _ [] ctx = ctx
pAdvanceFrontier leafId (it :: rest) ctx =
  let ctx1 = pPushCont (it.pfSlot + 1) it.pfLeftNode it.pfGssId leafId it.pfLayoutCol ctx
  in pAdvanceFrontier leafId rest ctx1

pIndexToks : Int -> List PureTok -> IntMap PureTok -> (Int, IntMap PureTok)
pIndexToks cnt [] mp = (cnt, mp)
pIndexToks cnt (t :: ts) mp = pIndexToks (cnt + 1) ts (imInsert cnt t mp)

pPeekTok : IntMap PureTok -> Int -> Int
pPeekTok mp pos = case imLookup pos mp of
  Just tk => tk.tokId
  Nothing => (-1)

pExpectedFromFrontier : IntMap (List PFrontierItem) -> List Bits32
pExpectedFromFrontier fMap =
  imFoldAsc (\snoc, tokInt, items =>
               case items of
                 []       => snoc
                 (_ :: _) => snoc :< cast tokInt)
            (the (SnocList Bits32) [<])
            fMap <>> []

runPureGll : {nTok : Nat} -> Bool -> Bool -> PGllTable nTok -> IntMap PureTok ->
             Int -> Int -> (Bool, PGllCtx nTok)
runPureGll prune buildSppf tbl tokMap tokCount textLen =
  let curTok0 = pPeekTok tokMap 0
      ctx0 = MkPGllCtx tbl tokMap tokCount textLen prune buildSppf 0 curTok0 0 0 0 0
                       IMEmpty IMEmpty IMEmpty IMEmpty IMEmpty IMEmpty IMEmpty IMEmpty
                       [<] [<] (-1) Nothing
      (rootGss, _, ctx1) = pGssFor tbl.entryState (-1) ctx0
      ctx2 = { pcRootGss := rootGss } ctx1
      ctx3 = pRunClosure ctx2
      ctx4 = pFinalizeLeo (ctx3.pcNewEdges <>> []) ctx3
  in case whilePure 28 (0, ctx4) tokenStep of
       Left res => res
       Right (_, finalCtx) => (finalCtx.pcAccept >= 0, finalCtx)
  where
    tokenStep : (Int, PGllCtx nTok) -> Either (Bool, PGllCtx nTok) (Int, PGllCtx nTok)
    tokenStep (pos, ctx) =
      if pos >= tokCount
        then Left (ctx.pcAccept >= 0, ctx)
        else
          case imLookup pos tokMap of
            Nothing => Left (False, ctx)
            Just tk =>
              let bucket = fromMaybe [] (imLookup tk.tokId ctx.pcFrontier)
              in case bucket of
                   [] => Left (False, ctx)
                   items =>
                     let nextPos = pos + 1
                         nextTok = pPeekTok tokMap nextPos
                         (leafId, nextNid, sppf1) =
                           if ctx.pcBuildSppf
                             then let lid = ctx.pcNextNode
                                      nd  = MkPSppfNode lid (PLeaf tk.tokId pos tk.startByte tk.endByte) [] []
                                  in (lid, lid + 1, imInsert lid nd ctx.pcSppfMap)
                             else (-1, ctx.pcNextNode, ctx.pcSppfMap)
                         step0 = { pcPos        := nextPos
                                 , pcCurTok     := nextTok
                                 , pcNextNode   := nextNid
                                 , pcSppfMap    := sppf1
                                 , pcGssHere    := IMEmpty
                                 , pcPoppedHere := IMEmpty
                                 , pcInterHere  := IMEmpty
                                 , pcSeenHere   := IMEmpty
                                 , pcFrontier   := IMEmpty
                                 , pcWork       := [<]
                                 , pcNewEdges   := [<]
                                 , pcAccept     := (-1)
                                 } ctx
                         step1 = pAdvanceFrontier leafId items step0
                         step2 = pRunClosure step1
                         step3 = pFinalizeLeo (step2.pcNewEdges <>> []) step2
                     in Right (nextPos, step3)

-- Pure iterative SPPF walker (exact post-order TapeEvent extraction + ambiguity check)

data PWalkTask
  = PTaskVisit Int
  | PTaskReduce Int Int Bits32 Bits32

clampByte : Int -> Int -> Int -> Int
clampByte lo hi x = if x < lo then lo else if x > hi then hi else x

spanBytesPure : IntMap PureTok -> Int -> Int -> Int -> Int -> (Bits32, Bits32)
spanBytesPure tokMap tokCount textLen leftPos rightPos =
  if leftPos < rightPos && leftPos >= 0 && rightPos <= tokCount
    then
      let s = case imLookup leftPos tokMap of Just tk => tk.startByte; Nothing => 0
          e = case imLookup (rightPos - 1) tokMap of Just tk => tk.endByte; Nothing => textLen
          s1 = clampByte 0 textLen s
          e1 = clampByte s1 textLen e
      in (cast s1, cast e1)
    else
      let raw = case imLookup leftPos tokMap of Just tk => tk.startByte; Nothing => textLen
          o1  = clampByte 0 textLen raw
      in (cast o1, cast o1)

unwindLeoPure : IntMap PLeoStep -> Int -> List PLeoStep
unwindLeoPure leoMap startStepId =
  case whilePure 26 (startStepId, the (List PLeoStep) []) step of
    Left out     => out
    Right (_, a) => a
  where
    step : (Int, List PLeoStep) -> Either (List PLeoStep) (Int, List PLeoStep)
    step (curId, acc) =
      if curId < 0 then Left acc
      else case imLookup curId leoMap of
             Nothing => Left acc
             Just st => Right (st.lsParentStep, st :: acc)

pushLeoTasks : IntMap PureTok -> Int -> Int -> Int -> List PLeoStep -> List PWalkTask -> List PWalkTask
pushLeoTasks tokMap tokCount textLen rightPos outerFirst stack =
  -- Push TaskReduce outermost-first onto stack so innermost pops first,
  -- then caller pushes tailNode, then leftChildren innermost-first so outermost visits first.
  go outerFirst stack
  where
    go : List PLeoStep -> List PWalkTask -> List PWalkTask
    go [] stk = stk
    go (s :: rest) stk =
      let (sb, eb) = spanBytesPure tokMap tokCount textLen s.lsLeftPos rightPos
      in go rest (PTaskReduce s.lsOrigRule s.lsOrigBranch sb eb :: stk)

pushLeoLefts : List PLeoStep -> List PWalkTask -> List PWalkTask
pushLeoLefts [] stk = stk
pushLeoLefts (s :: rest) stk =
  let stk1 = if s.lsLeftChild >= 0 then PTaskVisit s.lsLeftChild :: stk else stk
  in pushLeoLefts rest stk1

walkPureSppf : PGllCtx nTok -> Either KernelErr (List TapeEvent)
walkPureSppf ctx =
  if ctx.pcAccept < 0
    then Left (ErrParse (cast ctx.pcTextLen) "no accepting derivation" [])
    else
      case whilePure 28 ([PTaskVisit ctx.pcAccept], the (SnocList TapeEvent) [<]) step of
        Left res       => res
        Right (_, acc) => Right (acc <>> [])
  where
    step : (List PWalkTask, SnocList TapeEvent) ->
           Either (Either KernelErr (List TapeEvent)) (List PWalkTask, SnocList TapeEvent)
    step ([], acc) = Left (Right (acc <>> []))
    step (PTaskReduce origR origB sb eb :: stk, acc) =
      Right (stk, acc :< TapeReduce (cast origR) (cast origB) sb eb)
    step (PTaskVisit nid :: stk, acc) =
      case imLookup nid ctx.pcSppfMap of
        Nothing => Right (stk, acc)
        Just nd =>
          case nd.pnKind of
            PLeaf tokId _ sByte eByte =>
              let s1 = clampByte 0 ctx.pcTextLen sByte
                  e1 = clampByte s1 ctx.pcTextLen eByte
              in Right (stk, acc :< TapeTok (cast tokId) 0 (cast s1) (cast e1))
            PInter _ _ _ leftPos rightPos =>
              case nd.pnFams of
                [] => Right (stk, acc)
                (f1 :: _ :: _) =>
                  let (sb, eb) = spanBytesPure ctx.pcTokMap ctx.pcTokCount ctx.pcTextLen leftPos rightPos
                  in Left (Left (ErrAmbiguous (cast f1.pfOrigRule) sb eb))
                [f1] =>
                  let stk1 = if f1.pfRight >= 0 then PTaskVisit f1.pfRight :: stk else stk
                      stk2 = if f1.pfLeft >= 0 then PTaskVisit f1.pfLeft :: stk1 else stk1
                  in Right (stk2, acc)
            PNonterm _ origRule leftPos rightPos =>
              let (sb, eb) = spanBytesPure ctx.pcTokMap ctx.pcTokCount ctx.pcTextLen leftPos rightPos
              in case (nd.pnFams, nd.pnLeos) of
                   (_ :: _ :: _, _) => Left (Left (ErrAmbiguous (cast origRule) sb eb))
                   ([_], _ :: _)    => Left (Left (ErrAmbiguous (cast origRule) sb eb))
                   ([], _ :: _ :: _) => Left (Left (ErrAmbiguous (cast origRule) sb eb))
                   ([f1], []) =>
                     let stk0 = PTaskReduce f1.pfOrigRule f1.pfOrigBranch sb eb :: stk
                         stk1 = if f1.pfRight >= 0 then PTaskVisit f1.pfRight :: stk0 else stk0
                         stk2 = if f1.pfLeft >= 0 then PTaskVisit f1.pfLeft :: stk1 else stk1
                     in Right (stk2, acc)
                   ([], [lf]) =>
                     let outerFirst = unwindLeoPure ctx.pcLeoMap lf.plInnerStep
                         stk1 = pushLeoTasks ctx.pcTokMap ctx.pcTokCount ctx.pcTextLen rightPos outerFirst stk
                         stk2 = if lf.plTailNode >= 0 then PTaskVisit lf.plTailNode :: stk1 else stk1
                         stk3 = pushLeoLefts (reverse outerFirst) stk2
                     in Right (stk3, acc)
                   ([], []) => Right (stk, acc)

buildPureParseError : {nTok : Nat} -> Vect nTok DecTok -> PGllTable nTok ->
                      IntMap PureTok -> Int -> Int -> Maybe (Int, Int, Int) -> KernelErr
buildPureParseError toks tbl tokMap tokCount textLen mLayoutErr =
  let (_, errCtx) = runPureGll False False tbl tokMap tokCount textLen
      expected = pExpectedFromFrontier errCtx.pcFrontier
  in case errCtx.pcLayoutErr <|> mLayoutErr of
       Just (off, expC, actC) =>
         ErrParse (cast off) ("invalid indentation: expected col " ++ show expC ++ ", got " ++ show actC) expected
       Nothing =>
         if errCtx.pcPos < tokCount
           then case imLookup errCtx.pcPos tokMap of
                  Just tk =>
                    let foundName = case natToFin (cast tk.tokId) nTok of
                                      Just f  => (index f toks).name
                                      Nothing => "token#" ++ show tk.tokId
                    in ErrParse (cast tk.startByte) ("unexpected " ++ foundName) expected
                  Nothing => ErrParse (cast textLen) "unexpected end of input" expected
           else ErrParse (cast textLen) "unexpected end of input" expected

------------------------------------------------------------------------------
-- Pure Bit-Exact `"HDT1"` Binary Encoder & Verifier
------------------------------------------------------------------------------

pushU32LE : Bits32 -> SnocList Bits8 -> SnocList Bits8
pushU32LE w acc =
  acc :< cast (w .&. 0xff)
      :< cast (prim__shr_Bits32 w 8  .&. 0xff)
      :< cast (prim__shr_Bits32 w 16 .&. 0xff)
      :< cast (prim__shr_Bits32 w 24 .&. 0xff)

pushU64LE : Bits64 -> SnocList Bits8 -> SnocList Bits8
pushU64LE w acc =
  let lo : Bits32 = cast (w .&. 0xffffffff)
      hi : Bits32 = cast (prim__shr_Bits64 w 32 .&. 0xffffffff)
  in pushU32LE hi (pushU32LE lo acc)

pushEventsLE : List TapeEvent -> SnocList Bits8 -> SnocList Bits8
pushEventsLE [] acc = acc
pushEventsLE (TapeTok tid aux sb eb :: rest) acc =
  let acc1 = pushU32LE eb (pushU32LE sb (pushU32LE aux (pushU32LE (tid .&. hdt1IdMask) acc)))
  in pushEventsLE rest acc1
pushEventsLE (TapeReduce rid bidx sb eb :: rest) acc =
  let acc1 = pushU32LE eb (pushU32LE sb (pushU32LE bidx (pushU32LE (hdt1TagMask .|. (rid .&. hdt1IdMask)) acc)))
  in pushEventsLE rest acc1

pushPackedTail : Cursor -> SnocList Bits8 -> SnocList Bits8
pushPackedTail c0 acc0 =
  case whilePure 28 (c0, acc0) step of
    Left out       => out
    Right (_, acc) => acc
  where
    step : (Cursor, SnocList Bits8) -> Either (SnocList Bits8) (Cursor, SnocList Bits8)
    step (c, acc) =
      case byte c of
        Left _        => Left acc
        Right (b, c1) => Right (c1, acc :< b)

encodeHdt1Pure : Bits32 -> Sha256Digest -> List TapeEvent -> Packed -> List Bits8
encodeHdt1Pure flags sha events input =
  let c0 = cursor input
      textLen : Bits32 = cast (remaining c0)
      evCount : Bits32 = cast (length events)
      h0 = pushU32LE hdt1Magic [<]
      h1 = pushU32LE flags h0
      h2 = pushU64LE sha.w3 (pushU64LE sha.w2 (pushU64LE sha.w1 (pushU64LE sha.w0 h1)))
      h3 = pushU32LE textLen (pushU32LE evCount h2)
      h4 = pushEventsLE events h3
      h5 = pushPackedTail c0 h4
  in h5 <>> []

computeSpecHadalHash : (ds : DecodedSpec) -> VerifiedGrammar ds.nTok ->
                       CompiledDfa ds.nTok -> Sha256Digest
computeSpecHadalHash ds vg dfa =
  let opts = MkLarkOptions HadalLark False Nothing
               (tokNameLookup ds.toks) (ruleNameLookup ds.ruleNames)
      rxFn : Fin ds.nTok -> Rx = \i => (index i ds.toks).rx
  in case emitLarkFin opts vg dfa rxFn of
       Right cert => larkGrammarHash cert
       Left _     => zeroSha256

------------------------------------------------------------------------------
-- Five Exported Freestanding Wasm64 `idris2ts` Entry Points
------------------------------------------------------------------------------

tierToBits8 : ExecTier -> Bits8
tierToBits8 Tier0A_Fused  = 0
tierToBits8 Tier0B_Direct = 1
tierToBits8 Tier1_Gll     = 2

export
checkSpec : (spec : Packed) -> Either KernelErr CompileInfo
checkSpec spec = do
  ds <- decodeSpec spec
  dfa <- compileDecodedLexer ds
  vg <- compileDecodedGrammar ds dfa
  let flat = verifiedFlat vg
  Right (MkCompileInfo
    (tierToBits8 (verifiedTier vg))
    (verifiedIsDet vg)
    (cast flat.nStates)
    (cast dfa.nStates)
    (cast dfa.nClasses)
    dfa.hasNonAccCycle)

decodeDialect : Bits8 -> Either KernelErr LarkDialect
decodeDialect 0 = Right OpenAiLark
decodeDialect 1 = Right HadalLark
decodeDialect b = Left (ErrBadWire ("invalid dialect code " ++ show b))

export
emitLarkFromSpec : (spec : Packed) -> (dialect : Bits8) -> (compact : Bits8) ->
                   Either KernelErr LarkBundle
emitLarkFromSpec spec dialect compact = do
  dial <- decodeDialect dialect
  isComp <- decodeFlag01 "compact" compact
  ds <- decodeSpec spec
  dfa <- compileDecodedLexer ds
  vg <- compileDecodedGrammar ds dfa
  let opts = MkLarkOptions dial isComp Nothing
               (tokNameLookup ds.toks) (ruleNameLookup ds.ruleNames)
  let rxFn : Fin ds.nTok -> Rx = \i => (index i ds.toks).rx
  case emitLarkFin opts vg dfa rxFn of
    Left probs =>
      let fmtTok : TokId ds.nTok -> String = \t => tokNameLookup ds.toks (finOf t)
          msg = joinStrWith "; " (map (renderLarkProblem fmtTok (ruleNameLookup ds.ruleNames)) probs)
      in Left (ErrLark msg)
    Right cert =>
      let tm = larkTapeMap cert
          g  = larkGuarantees cert
      in Right (MkLarkBundle
           (larkGrammarText cert)
           (sha256ToHex (larkGrammarHash cert))
           g.lexEquiv
           g.syntaxEquiv
           g.tapeBijection
           (map fst tm.ruleIdOfName)
           (map (cast . snd) tm.ruleIdOfName)
           (map (\(lr, _, _, _) => cast lr) tm.branchMap)
           (map (\(_, lb, _, _) => cast lb) tm.branchMap)
           (map (\(_, _, or_, _) => cast or_) tm.branchMap)
           (map (\(_, _, _, ob) => cast ob) tm.branchMap)
           (map fst tm.tokIdOfName)
           (map (cast . snd) tm.tokIdOfName))

flattenLexTriples : List PureTok -> SnocList Bits32 -> List Bits32
flattenLexTriples [] acc = acc <>> []
flattenLexTriples (tk :: rest) acc =
  flattenLexTriples rest (acc :< cast tk.tokId :< cast tk.startByte :< cast tk.endByte)

export
lexTokens : (spec : Packed) -> (input : Packed) -> Either KernelErr (List Bits32)
lexTokens spec input = do
  ds <- decodeSpec spec
  dfa <- compileDecodedLexer ds
  toks <- lexPure (compilePureDfa dfa) input
  Right (flattenLexTriples toks [<])

export
parseToHdt1 : (spec : Packed) -> (input : Packed) -> Either KernelErr (List Bits8)
parseToHdt1 spec input = do
  ds <- decodeSpec spec
  dfa <- compileDecodedLexer ds
  vg <- compileDecodedGrammar ds dfa
  toks <- lexPure (compilePureDfa dfa) input
  let textLen = remaining (cursor input)
  let (tokCount, tokMap) = pIndexToks 0 toks IMEmpty
  let tbl = buildPGllTable vg
  let (ok, ctx) = runPureGll True True tbl tokMap tokCount textLen
  if not ok
    then Left (buildPureParseError ds.toks tbl tokMap tokCount textLen ctx.pcLayoutErr)
    else do
      events <- walkPureSppf ctx
      let sha = computeSpecHadalHash ds vg dfa
      Right (encodeHdt1Pure hdt1FlagUnambiguous sha events input)

export
verifyHdt1Bytes : (expectedSha256Hex : String) -> (tape : Packed) -> Either KernelErr Bits32
verifyHdt1Bytes expectedSha256Hex tape =
  case sha256FromHex expectedSha256Hex of
    Nothing => Left (ErrTape "invalid expected SHA-256 hex")
    Just expectedSha =>
      let c0 = cursor tape
          totalLen = remaining c0
      in if totalLen < hdt1HeaderBytes
           then Left (ErrTape "truncated HDT1 header")
           else do
             (magic, c1) <- mapLeft tapeErrMap (readU32 c0)
             if magic /= hdt1Magic
               then Left (ErrTape "bad HDT1 magic")
               else do
                 (_, c2)       <- mapLeft tapeErrMap (readU32 c1)
                 (w0, c3)      <- mapLeft tapeErrMap (readU64 c2)
                 (w1, c4)      <- mapLeft tapeErrMap (readU64 c3)
                 (w2, c5)      <- mapLeft tapeErrMap (readU64 c4)
                 (w3, c6)      <- mapLeft tapeErrMap (readU64 c5)
                 (evCount, c7) <- mapLeft tapeErrMap (readU32 c6)
                 (txtLen, c8)  <- mapLeft tapeErrMap (readU32 c7)
                 let actualSha = MkSha256 w0 w1 w2 w3
                 if actualSha /= expectedSha
                   then Left (ErrTape "HDT1 SHA-256 hash mismatch")
                   else
                     let ev64  : Bits64 = cast evCount
                         txt64 : Bits64 = cast txtLen
                         exp64 : Bits64 = 48 + ev64 * 16 + txt64
                         tot64 : Bits64 = cast totalLen
                     in if tot64 /= exp64
                          then Left (ErrTape "HDT1 byte length mismatch")
                          else checkEventSpans evCount txtLen c8
  where
    tapeErrMap : KernelErr -> KernelErr
    tapeErrMap (ErrBadWire m) = ErrTape m
    tapeErrMap other          = other

    mapLeft : (a -> b) -> Either a c -> Either b c
    mapLeft f (Left x)  = Left (f x)
    mapLeft _ (Right y) = Right y

    checkEventSpans : Bits32 -> Bits32 -> Cursor -> Either KernelErr Bits32
    checkEventSpans evCount txtLen cStart =
      case whilePure 28 (the Bits32 0, cStart) step of
        Left res => res
        Right _  => Right evCount
      where
        step : (Bits32, Cursor) -> Either (Either KernelErr Bits32) (Bits32, Cursor)
        step (i, c) =
          if i >= evCount
            then Left (Right evCount)
            else
              let rec : Either KernelErr (Bits32, Bits32, Cursor) = do
                    (_, c1)  <- readU32 c
                    (_, c2)  <- readU32 c1
                    (sb, c3) <- readU32 c2
                    (eb, c4) <- readU32 c3
                    Right (sb, eb, c4)
              in case rec of
                   Left _ => Left (Left (ErrTape "truncated HDT1 event record"))
                   Right (sb, eb, cNext) =>
                     if sb > eb || eb > txtLen
                       then Left (Left (ErrTape ("invalid HDT1 event span at index " ++ show i)))
                       else Right (i + 1, cNext)
