-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Freestanding Wasm64 + SIMD128 `idris2ts` Kernel for `typecomb`.
|||
||| 100% pure, `%default total`, zero `IO`, zero `AllocCaf`, zero Wasm imports.
||| Exposes 6 closed `idris2ts` boundary operations over `TGS1` specs,
||| precompiled flat `TGC1` artifacts, and self-contained `"HDT1"` tapes:
|||   - `analyzeSpec`      : static tier + bounded ambiguity witness search
|||   - `compileSpec`      : decode `TGS1` + compile DFA & syntax once -> `TGC1` binary
|||   - `emitLarkFromSpec` : certified `openai-lark` / `hadal-lark` + SHA-256 + stats + TapeMap
|||   - `lexCompiled`      : zero-recompile flat `TGC1` DFA maximal-munch + lazy Reps lexing
|||   - `parseCompiled`    : zero-recompile flat `TGC1` lex + Tier 0 LL(1)/Pratt VM (or Tier 1 GLL)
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
import Linear.ST
import Typecomb.Compile.Analyze
import Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn
import Typecomb.Engine.Det
import Typecomb.Engine.Gll
import Typecomb.Hadal.Tape
import Typecomb.Lark.Emit
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx

%default total

------------------------------------------------------------------------------
-- Public `idris2ts` Wire Types (Closed First-Order Records & Sums Only)
------------------------------------------------------------------------------

public export
record CompiledSpec where
  constructor MkCompiledSpec
  tier            : Bits8       -- 0=Tier0A_Fused, 1=Tier0B_Direct, 2=Tier1_Gll
  isDeterministic : Bool
  nStates         : Bits32
  dfaStates       : Bits32
  dfaClasses      : Bits32
  hasNonAccCycle  : Bool
  compiledBytes   : List Bits8  -- Precompiled 4-byte-aligned `TGC1` binary artifact

public export
record ParsedEvents where
  constructor MkParsedEvents
  flags  : Bits32
  events : List Bits32          -- Flat 4-u32 quads: [tagId, aux, startByte, endByte, ...]

public export
record AnalyzeResult where
  constructor MkAnalyzeResult
  tier            : Bits8
  isDeterministic : Bool
  nStates         : Bits32
  dfaStates       : Bits32
  dfaClasses      : Bits32
  ambiguityTag    : Bits8        -- 0=ProvenDet, 1=Found, 2=Unproven, 3=Skipped
  witnessToks     : List Bits32
  witnessCount    : Bits32
  maxWitnessLen   : Bits32
  maxSearchSteps  : Bits32

public export
record LarkBundle where
  constructor MkLarkBundle
  grammarText    : String
  sha256Hex      : String
  certifiedExact : Bool
  lexEquiv       : Bool
  syntaxEquiv    : Bool
  tapeBiject     : Bool
  statsBytes     : Bits32
  statsRules     : Bits32
  statsTerminals : Bits32
  ruleNames      : List String
  ruleOrigIds    : List Bits32
  branchRules    : List Bits32
  branchIdxs     : List Bits32
  branchOrigR    : List Bits32
  branchOrigB    : List Bits32
  tokNames       : List String
  tokOrigIds     : List Bits32

public export
data KernelErr
  = ErrBadWire String
  | ErrGrammar String
  | ErrLex Bits32 Bits32 Bits32 Bits8
  | ErrParse Bits32 Bits32 String (List Bits32)  -- startByte, endByte, message, expected
  | ErrUnexpectedToken Bits32 Bits32 Bits32 Bits32 (List Bits32) -- startByte, endByte, tokId, tokenIndex, expected
  | ErrAmbiguous Bits32 Bits32 Bits32
  | ErrLark String
  | ErrLarkTooLarge Bits32 Bits32
  | ErrTape String

------------------------------------------------------------------------------
-- Pure Binary-Split Loops (Pure & ST) + Persistent AVL IntMap (Tier 1 GLL)
------------------------------------------------------------------------------

whilePure : (bits : Nat) -> st -> (st -> Either res st) -> Either res st
whilePure Z st step = step st
whilePure (S b) st step =
  case whilePure b st step of
    Left done => Left done
    Right st1 => whilePure b st1 step

whileST : (bits : Nat) -> st -> (st -> ST s (Either res st)) -> ST s (Either res st)
whileST Z st step = step st
whileST (S b) st step = do
  r <- whileST b st step
  case r of
    Left done => pure (Left done)
    Right st1 => whileST b st1 step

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
-- Pure Cursor Decoders & Little-Endian Byte Writers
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

readByteAt : Cursor -> Int -> Maybe Bits8
readByteAt base pos =
  case seek pos base of
    Left _ => Nothing
    Right c => case byte c of
      Left _       => Nothing
      Right (b, _) => Just b

readU8At : Cursor -> Int -> Bits8
readU8At base pos = fromMaybe 0 (readByteAt base pos)

readU32At : Cursor -> Int -> Bits32
readU32At base pos =
  case seek pos base of
    Left _ => 0
    Right c => case little32 c of
      Left _       => 0
      Right (w, _) => w

readI32At : Cursor -> Int -> Int
readI32At base pos =
  let w : Bits32 = readU32At base pos
      i32 : Int32 = cast w
  in cast i32

readU64At : Cursor -> Int -> Bits64
readU64At base pos =
  let lo = readU32At base pos
      hi = readU32At base (pos + 4)
  in packU64 lo hi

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

pushU32LE : Bits32 -> SnocList Bits8 -> SnocList Bits8
pushU32LE w acc =
  acc :< cast (w .&. 0xff)
      :< cast (prim__shr_Bits32 w 8  .&. 0xff)
      :< cast (prim__shr_Bits32 w 16 .&. 0xff)
      :< cast (prim__shr_Bits32 w 24 .&. 0xff)

pushI32LE : Int -> SnocList Bits8 -> SnocList Bits8
pushI32LE x acc =
  let i32 : Int32 = cast x
  in pushU32LE (cast i32) acc

pushU64LE : Bits64 -> SnocList Bits8 -> SnocList Bits8
pushU64LE w acc =
  let lo : Bits32 = cast (w .&. 0xffffffff)
      hi : Bits32 = cast (prim__shr_Bits64 w 32 .&. 0xffffffff)
  in pushU32LE hi (pushU32LE lo acc)

pushBytesList : List Bits8 -> SnocList Bits8 -> SnocList Bits8
pushBytesList [] acc = acc
pushBytesList (b :: bs) acc = pushBytesList bs (acc :< b)

pad4Zeros : Int -> SnocList Bits8 -> (Int, SnocList Bits8)
pad4Zeros n acc =
  let rem = prim__and_Int n 3
  in if rem == 0 then (n, acc)
     else if rem == 1 then (n + 3, acc :< 0 :< 0 :< 0)
     else if rem == 2 then (n + 2, acc :< 0 :< 0)
     else (n + 1, acc :< 0)

align4 : Int -> Int
align4 n =
  let rem = prim__and_Int n 3
  in if rem == 0 then n else n + (4 - rem)

------------------------------------------------------------------------------
-- Pure `TGS1` Wire Protocol Decoder
------------------------------------------------------------------------------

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
  name       : String
  nameOff    : Int
  nameLen    : Int
  role       : TokRole
  overlap    : Bool
  rx         : Rx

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
  (nLenU32, c1) <- readU32 c
  let nOff = position c1
  let nLen : Int = cast nLenU32
  (nm, c2) <- case utf8 nLenU32 c1 of
                Left e  => Left (wireErr e)
                Right r => Right r
  (roleB, c3) <- readU8 c2
  role <- decodeRole roleB
  (ovB, c4) <- readU8 c3
  ov <- decodeFlag01 "token overlap" ovB
  (rx, c5) <- readRx (cast (remaining c4)) c4
  Right (MkDecTok nm nOff nLen role ov rx, c5)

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

encodeControlOp : ControlOp -> (Bits8, Bits32, Bits8)
encodeControlOp Commit           = (0, 0, 0)
encodeControlOp (Layout lop)     = (1, cast (layoutOpToInt32 lop), 0)
encodeControlOp (WithFlag f v)   = (2, cast f, if v then 1 else 0)
encodeControlOp (Label l)        = (3, cast l, 0)
encodeControlOp Hide             = (4, 0, 0)
encodeControlOp (EmitSide s)     = (5, cast s, 0)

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
-- `TGC1` Precompiled Binary Format (Flat 4-Byte-Aligned DFA + Det/GLL Tables)
------------------------------------------------------------------------------

tgc1Magic : Bits32
tgc1Magic = 0x31434754 -- LE "TGC1"

tgc1HeaderBytes : Int
tgc1HeaderBytes = 40

tgc1ClassLutOff : Int
tgc1ClassLutOff = 40

tgc1TransOff : Int
tgc1TransOff = 296 -- 40 + 256

tgc1DeadTrans : Bits32
tgc1DeadTrans = 0xffffffff

tierToBits8 : ExecTier -> Bits8
tierToBits8 Tier0A_Fused  = 0
tierToBits8 Tier0B_Direct = 1
tierToBits8 Tier1_Gll     = 2

-- Pack one DFA transition into 32 bits:
--   0xffffffff => dead transition
--   bits  0..14: nextState (0..32766)
--   bit  15    : inNonAccCycle
--   bit  16    : isAccepting
--   bit  17    : isSkip
--   bits 18..31: acceptKind (0..16383)
packDfaCell : {nTok : Nat} -> (dfa : CompiledDfa nTok) -> Int16 -> Bits32
packDfaCell dfa rawNxt =
  let nxt : Int = cast rawNxt
  in if nxt < 0
       then tgc1DeadTrans
       else case natToFin (cast nxt) dfa.nStates of
              Nothing => tgc1DeadTrans
              Just nf =>
                let accK   : Int = cast (index nf dfa.acceptKind)
                    isAcc  : Bits32 = if accK >= 0 then 0x10000 else 0
                    isSkp  : Bits32 = if index nf dfa.acceptIsSkip then 0x20000 else 0
                    inCyc  : Bits32 = if member nf dfa.inNonAccCycle then 0x8000 else 0
                    accFld : Bits32 = if accK >= 0 then prim__shl_Bits32 (cast accK) 18 else 0
                    stFld  : Bits32 = cast nxt .&. 0x7fff
                in stFld .|. inCyc .|. isAcc .|. isSkp .|. accFld

encodeClassLut : {nTok : Nat} -> CompiledDfa nTok -> SnocList Bits8 -> SnocList Bits8
encodeClassLut dfa acc0 =
  case whilePure 9 (the Int 0, acc0) step of
    Left out       => out
    Right (_, acc) => acc
  where
    step : (Int, SnocList Bits8) -> Either (SnocList Bits8) (Int, SnocList Bits8)
    step (i, acc) =
      if i >= 256 then Left acc
      else Right (i + 1, acc :< byteClassOf dfa (cast i))

encodeDfaTrans : {nTok : Nat} -> CompiledDfa nTok -> List Int16 -> SnocList Bits8 -> SnocList Bits8
encodeDfaTrans _ [] acc = acc
encodeDfaTrans dfa (t :: ts) acc = encodeDfaTrans dfa ts (pushU32LE (packDfaCell dfa t) acc)

copyRawSlice : Cursor -> Int -> Int -> SnocList Bits8 -> SnocList Bits8
copyRawSlice srcBase off len acc0 =
  case whilePure 20 (the Int 0, acc0) step of
    Left out       => out
    Right (_, acc) => acc
  where
    step : (Int, SnocList Bits8) -> Either (SnocList Bits8) (Int, SnocList Bits8)
    step (i, acc) =
      if i >= len then Left acc
      else Right (i + 1, acc :< readU8At srcBase (off + i))

encodeTokNames : Cursor -> List DecTok -> Int -> SnocList Bits8 -> (Int, SnocList Bits8)
encodeTokNames _ [] cnt acc = pad4Zeros cnt acc
encodeTokNames specBase (dt :: rest) cnt acc =
  let acc1 = pushU32LE (cast dt.nameLen) acc
      acc2 = copyRawSlice specBase dt.nameOff dt.nameLen acc1
  in encodeTokNames specBase rest (cnt + 4 + dt.nameLen) acc2

-- Populate dense flat Int arrays via `Linear.ST` for O(1) TGC1 Det serialization.
stFillIntPairs : STArray s n Int -> List (Int, Int) -> ST s ()
stFillIntPairs _ [] = pure ()
stFillIntPairs arr ((idx, val) :: rest) = do
  writeSTArrayNat arr (cast idx) val
  stFillIntPairs arr rest

stFillBranchMetas : STArray s nb Int -> STArray s nb Int -> STArray s nb Int ->
                    STArray s na Bits8 -> STArray s na Int -> Int ->
                    List CompiledBranchMeta -> ST s ()
stFillBranchMetas _ _ _ _ _ _ [] = pure ()
stFillBranchMetas brStart brTrail ledLeft admits origTr maxOrig (m :: rest) = do
  writeSTArrayNat brStart (cast m.globalBr) m.codeStart
  writeSTArrayNat brTrail (cast m.globalBr) m.trailStart
  writeSTArrayNat ledLeft (cast m.globalBr) m.ledLeftSt
  let cell : Nat = cast (m.stIdx * maxOrig + m.origBranch)
  writeSTArrayNat admits cell 1
  if m.trailStart >= 0
    then writeSTArrayNat origTr cell m.trailStart
    else pure ()
  stFillBranchMetas brStart brTrail ledLeft admits origTr maxOrig rest

stPushI32Array : STArray s n Int -> Int -> SnocList Bits8 -> ST s (SnocList Bits8)
stPushI32Array arr len acc0 = do
  r <- whileST 24 (the Int 0, acc0) $ \(i, acc) =>
         if i >= len then pure (Left acc)
         else do
           mv <- readSTArrayNat arr (cast i)
           pure (Right (i + 1, pushI32LE (fromMaybe 0 mv) acc))
  pure (case r of Left out => out; Right (_, acc) => acc)

stPushU8Array : STArray s n Bits8 -> Int -> SnocList Bits8 -> ST s (SnocList Bits8)
stPushU8Array arr len acc0 = do
  r <- whileST 24 (the Int 0, acc0) $ \(i, acc) =>
         if i >= len then pure (Left acc)
         else do
           mv <- readSTArrayNat arr (cast i)
           pure (Right (i + 1, acc :< fromMaybe 0 mv))
  pure (case r of Left out => out; Right (_, acc) => acc)

pushBoolBytes : List Bool -> SnocList Bits8 -> SnocList Bits8
pushBoolBytes [] acc = acc
pushBoolBytes (b :: bs) acc = pushBoolBytes bs (acc :< (if b then 1 else 0))

pushU32List : List Bits32 -> SnocList Bits8 -> SnocList Bits8
pushU32List [] acc = acc
pushU32List (w :: ws) acc = pushU32List ws (pushU32LE w acc)

pushWideMasks : {nTok : Nat} -> List (BitMask nTok) -> SnocList Bits8 -> SnocList Bits8
pushWideMasks [] acc = acc
pushWideMasks (m :: ms) acc =
  let ws = toList (toWords {n = nTok} m)
  in pushWideMasks ms (goWords ws acc)
  where
    goWords : List Bits64 -> SnocList Bits8 -> SnocList Bits8
    goWords [] a = a
    goWords (w :: rest) a = goWords rest (pushU64LE w a)

encodeDetSection : {nTok : Nat} -> Int -> PureDetProgram nTok -> SnocList Bits8 -> SnocList Bits8
encodeDetSection offSyntax prog acc0 =
  runST $ \_ => do
    let tableCells = prog.nStates * prog.stride
    let admitsCells = prog.nStates * prog.maxOrigBranch
    predArr   <- newSTArray (cast tableCells) (the Int (-1))
    ledArr    <- newSTArray (cast tableCells) (the Int (-1))
    stBaseArr <- newSTArray (cast prog.nStates) (the Int 0)
    brStArr   <- newSTArray (cast prog.totalBranches) (the Int 0)
    brTrArr   <- newSTArray (cast prog.totalBranches) (the Int (-1))
    ledLArr   <- newSTArray (cast prog.totalBranches) (the Int (-1))
    admitsArr <- newSTArray (cast admitsCells) (the Bits8 0)
    origTrArr <- newSTArray (cast admitsCells) (the Int (-1))
    stFillIntPairs predArr prog.predictEntries
    stFillIntPairs ledArr prog.ledEntries
    stFillIntPairs stBaseArr prog.stateBases
    stFillBranchMetas brStArr brTrArr ledLArr admitsArr origTrArr prog.maxOrigBranch prog.branchMetas

    let rhsCnt       : Int = cast (length prog.rhsWords)
    let wideGuardCnt : Int = cast (length prog.wideMasks)
    let offPredict   : Int = offSyntax + 56
    let offLed       : Int = offPredict + tableCells * 4
    let offIsPratt   : Int = offLed + tableCells * 4
    let flagsRawLen  : Int = prog.nStates + prog.nTokInt
    let offBrMeta    : Int = offIsPratt + align4 flagsRawLen
    let admitsRawLen : Int = admitsCells
    let offRhs       : Int = offBrMeta
                           + prog.nStates * 4
                           + prog.totalBranches * 12
                           + align4 admitsRawLen
                           + admitsCells * 4
    let offWide      : Int = offRhs + rhsCnt * 4

    let h0 = pushU32LE (cast prog.nStates) acc0
    let h1 = pushU32LE (cast prog.stride) h0
    let h2 = pushU32LE (cast prog.entryState) h1
    let h3 = pushU32LE (cast prog.totalBranches) h2
    let h4 = pushU32LE (cast prog.maxOrigBranch) h3
    let h5 = pushU32LE (cast rhsCnt) h4
    let h6 = pushU32LE (cast prog.wideMaskWords) h5
    let h7 = pushU32LE (cast wideGuardCnt) h6
    let h8 = pushU32LE (cast offPredict) h7
    let h9 = pushU32LE (cast offLed) h8
    let h10 = pushU32LE (cast offIsPratt) h9
    let h11 = pushU32LE (cast offBrMeta) h10
    let h12 = pushU32LE (cast offRhs) h11
    let h13 = pushU32LE (cast offWide) h12

    a1 <- stPushI32Array predArr tableCells h13
    a2 <- stPushI32Array ledArr tableCells a1
    let a3 = pushBoolBytes prog.isPrattStates a2
    let a4 = pushBoolBytes prog.roleParseFlags a3
    let (_, a5) = pad4Zeros flagsRawLen a4
    a6 <- stPushI32Array stBaseArr prog.nStates a5
    a7 <- stPushI32Array brStArr prog.totalBranches a6
    a8 <- stPushI32Array brTrArr prog.totalBranches a7
    a9 <- stPushI32Array ledLArr prog.totalBranches a8
    a10 <- stPushU8Array admitsArr admitsCells a9
    let (_, a11) = pad4Zeros admitsRawLen a10
    a12 <- stPushI32Array origTrArr admitsCells a11
    let a13 = pushU32List prog.rhsWords a12
    pure (pushWideMasks prog.wideMasks a13)

------------------------------------------------------------------------------
-- Pure Batch GLL + Leo + 1-Token FIRST Lookahead (for Tier1_Gll Grammars)
------------------------------------------------------------------------------

data PSlotKind : Type where
  PSlotEnd     : PSlotKind
  PSlotTok     : (tokId : Int) -> PSlotKind
  PSlotCall    : (targetState : Int) -> PSlotKind
  PSlotGuard   : (positive : Bool) -> (words : List Bits64) -> PSlotKind
  PSlotControl : (op : ControlOp) -> PSlotKind

record PGllSlot where
  constructor MkPGllSlot
  slotId     : Int
  stateId    : Int
  branchIdx  : Int
  origRule   : Int
  origBranch : Int
  dotPos     : Int
  synBefore  : Int
  isEnd      : Bool
  kind       : PSlotKind

dummyPSlot : PGllSlot
dummyPSlot = MkPGllSlot 0 0 0 0 0 0 0 True PSlotEnd

record PGllBranch where
  constructor MkPGllBranch
  firstSlot   : Int
  branchIdx   : Int
  origRule    : Int
  origBranch  : Int
  isNullable  : Bool
  predictWords : List Bits64

record PGllState where
  constructor MkPGllState
  stateId  : Int
  origRule : Int
  branches : List PGllBranch

dummyPState : PGllState
dummyPState = MkPGllState 0 0 []

record PGllTable where
  constructor MkPGllTable
  nStates    : Int
  nSlots     : Int
  nTokInt    : Int
  entryState : Int
  usesLayout : Bool
  slotsMap   : IntMap PGllSlot
  statesMap  : IntMap PGllState

pSlotAt : PGllTable -> Int -> PGllSlot
pSlotAt tbl sid = fromMaybe dummyPSlot (imLookup sid tbl.slotsMap)

pStateAt : PGllTable -> Int -> PGllState
pStateAt tbl stId = fromMaybe dummyPState (imLookup stId tbl.statesMap)

maskWordsList : {nTok : Nat} -> BitMask nTok -> List Bits64
maskWordsList {nTok} m = toList (toWords {n = nTok} m)

symToPSlotKind : {nTok : Nat} -> FlatSym nTok nSt -> (PSlotKind, Bool)
symToPSlotKind (SymTok tok)     = (PSlotTok (intOf tok), True)
symToPSlotKind (SymCall target) = (PSlotCall (intOf target), True)
symToPSlotKind (SymGuard p m)   = (PSlotGuard p (maskWordsList m), False)
symToPSlotKind (SymControl op)  = (PSlotControl op, False)

compilePBranchSlots : {nTok : Nat} -> (stId, brIdx, origRule, origBranch, dotPos, synCnt, nextSlotId : Int) ->
                      List (FlatSym nTok nSt) -> IntMap PGllSlot ->
                      (Int, IntMap PGllSlot)
compilePBranchSlots stId brIdx origRule origBranch dotPos synCnt sid [] smap =
  let endSlot = MkPGllSlot sid stId brIdx origRule origBranch dotPos synCnt True PSlotEnd
  in (sid + 1, imInsert sid endSlot smap)
compilePBranchSlots stId brIdx origRule origBranch dotPos synCnt sid (sym :: rest) smap =
  let (sk, isSyn) = symToPSlotKind sym
      sl = MkPGllSlot sid stId brIdx origRule origBranch dotPos synCnt False sk
      smap1 = imInsert sid sl smap
      synNext = if isSyn then synCnt + 1 else synCnt
  in compilePBranchSlots stId brIdx origRule origBranch (dotPos + 1) synNext (sid + 1) rest smap1

compilePStateBranches : {nTok : Nat} -> (stId : Int) -> List (FlatBranch nTok nSt, BitMask nTok) ->
                        Int -> IntMap PGllSlot -> SnocList PGllBranch ->
                        (Int, IntMap PGllSlot, List PGllBranch)
compilePStateBranches _ [] nextSid smap acc = (nextSid, smap, acc <>> [])
compilePStateBranches stId ((br, pMask) :: rest) nextSid smap acc =
  let firstSid = nextSid
      (nextSid1, smap1) = compilePBranchSlots stId (cast br.branchIdx) (cast br.origRule)
                                              (cast br.origBranch) 0 0 firstSid br.rhs smap
      meta = MkPGllBranch firstSid (cast br.branchIdx) (cast br.origRule) (cast br.origBranch)
                          br.isNullable (maskWordsList pMask)
  in compilePStateBranches stId rest nextSid1 smap1 (acc :< meta)

compileAllPStates : {nTok : Nat} -> (g : FlatGrammar nTok) -> AnalysisResult nTok g.nStates ->
                    List (Fin g.nStates) -> Int ->
                    IntMap PGllSlot -> IntMap PGllState ->
                    (Int, IntMap PGllSlot, IntMap PGllState)
compileAllPStates _ _ [] nextSid slotM stateM = (nextSid, slotM, stateM)
compileAllPStates g an (stFin :: rest) nextSid slotM stateM =
  let stRec = index stFin g.states
      stId  = finToInt stFin
      preds = index stFin an.branchPredict
      (nextSid1, slotM1, brs) = compilePStateBranches stId (zip stRec.branches preds) nextSid slotM [<]
      stMeta = MkPGllState stId (cast stRec.origRule) brs
  in compileAllPStates g an rest nextSid1 slotM1 (imInsert stId stMeta stateM)

buildPGllTable : {nTok : Nat} -> VerifiedGrammar nTok -> PGllTable
buildPGllTable {nTok} vg =
  withVerifiedGrammar vg $ \g, _, an, _ =>
    let (nSlots, slotM, stateM) = compileAllPStates g an (allFinsList g.nStates) 0 IMEmpty IMEmpty
    in MkPGllTable (cast g.nStates) nSlots (cast nTok) (intOf g.entryState) g.usesLayout slotM stateM

pushWords64 : List Bits64 -> SnocList Bits8 -> SnocList Bits8
pushWords64 [] acc = acc
pushWords64 (w :: ws) acc = pushWords64 ws (pushU64LE w acc)

encodeGllBranch : PGllBranch -> SnocList Bits8 -> SnocList Bits8
encodeGllBranch br acc =
  let a1 = pushU32LE (cast br.firstSlot) acc
      a2 = pushU32LE (cast br.branchIdx) a1
      a3 = pushU32LE (cast br.origRule) a2
      a4 = pushU32LE (cast br.origBranch) a3
      a5 = a4 :< (if br.isNullable then 1 else 0)
  in pushWords64 br.predictWords a5

encodeGllBranches : List PGllBranch -> SnocList Bits8 -> SnocList Bits8
encodeGllBranches [] acc = acc
encodeGllBranches (b :: bs) acc = encodeGllBranches bs (encodeGllBranch b acc)

encodeGllSlot : PGllSlot -> SnocList Bits8 -> SnocList Bits8
encodeGllSlot sl acc =
  let a1 = pushU32LE (cast sl.stateId) acc
      a2 = pushU32LE (cast sl.branchIdx) a1
      a3 = pushU32LE (cast sl.origRule) a2
      a4 = pushU32LE (cast sl.origBranch) a3
      a5 = pushU32LE (cast sl.dotPos) a4
      a6 = pushU32LE (cast sl.synBefore) a5
      a7 = a6 :< (if sl.isEnd then 1 else 0)
  in case sl.kind of
       PSlotEnd => a7 :< 0
       PSlotTok tid => pushU32LE (cast tid) (a7 :< 1)
       PSlotCall tgt => pushU32LE (cast tgt) (a7 :< 2)
       PSlotGuard pos ws => pushWords64 ws ((a7 :< 3) :< (if pos then 1 else 0))
       PSlotControl op =>
         let (ct, a0, fl) = encodeControlOp op
         in (pushU32LE a0 ((a7 :< 4) :< ct)) :< fl

encodeGllSection : Int -> PGllTable -> SnocList Bits8 -> SnocList Bits8
encodeGllSection nMaskWords tbl acc0 =
  let h0 = pushU32LE (cast tbl.nStates) acc0
      h1 = pushU32LE (cast tbl.nSlots) h0
      h2 = pushU32LE (cast tbl.entryState) h1
      h3 = pushU32LE (cast nMaskWords) h2
      s1 = goStates 0 h3
  in goSlots 0 s1
  where
    goStates : Int -> SnocList Bits8 -> SnocList Bits8
    goStates i acc =
      case whilePure 20 (i, acc) (\(idx, a) =>
        if idx >= tbl.nStates then Left a
        else
          let st = pStateAt tbl idx
              a1 = pushU32LE (cast st.origRule) a
              a2 = pushU32LE (cast (length st.branches)) a1
          in Right (idx + 1, encodeGllBranches st.branches a2)) of
        Left out     => out
        Right (_, a) => a

    goSlots : Int -> SnocList Bits8 -> SnocList Bits8
    goSlots i acc =
      case whilePure 22 (i, acc) (\(idx, a) =>
        if idx >= tbl.nSlots then Left a
        else Right (idx + 1, encodeGllSlot (pSlotAt tbl idx) a)) of
        Left out     => out
        Right (_, a) => a

decodeGllSection : Int -> Bool -> Cursor -> Either KernelErr PGllTable
decodeGllSection nTok usesLayout c0 = do
  (nStU32, c1)    <- readU32 c0
  (nSlU32, c2)    <- readU32 c1
  (entryU32, c3)  <- readU32 c2
  (nMaskU32, c4)  <- readU32 c3
  let nSt : Int = cast nStU32
  let nSl : Int = cast nSlU32
  let nMW : Nat = cast nMaskU32
  (stMap, c5) <- readStates 0 nSt nMW IMEmpty c4
  (slMap, _)  <- readSlots 0 nSl nMW IMEmpty c5
  Right (MkPGllTable nSt nSl nTok (cast entryU32) usesLayout slMap stMap)
  where
    readWords : Nat -> SnocList Bits64 -> Cursor -> Either KernelErr (List Bits64, Cursor)
    readWords Z acc c = Right (acc <>> [], c)
    readWords (S k) acc c = do
      (w, c1) <- readU64 c
      readWords k (acc :< w) c1

    readBranch : Nat -> Cursor -> Either KernelErr (PGllBranch, Cursor)
    readBranch nMW c = do
      (fs, c1) <- readU32 c
      (bi, c2) <- readU32 c1
      (or_, c3) <- readU32 c2
      (ob, c4) <- readU32 c3
      (nb, c5) <- readU8 c4
      (ws, c6) <- readWords nMW [<] c5
      Right (MkPGllBranch (cast fs) (cast bi) (cast or_) (cast ob) (nb /= 0) ws, c6)

    readStates : Int -> Int -> Nat -> IntMap PGllState -> Cursor ->
                 Either KernelErr (IntMap PGllState, Cursor)
    readStates idx tot nMW mp c =
      case whilePure 20 (idx, mp, c) step of
        Left res => res
        Right (_, m, cur) => Right (m, cur)
      where
        step : (Int, IntMap PGllState, Cursor) ->
               Either (Either KernelErr (IntMap PGllState, Cursor)) (Int, IntMap PGllState, Cursor)
        step (i, m, cur) =
          if i >= tot then Left (Right (m, cur))
          else
            let parsed : Either KernelErr (PGllState, Cursor) = do
                  (origR, c1) <- readU32 cur
                  (nB, c2)    <- readU32 c1
                  (brs, c3)   <- readExactList (cast nB) (readBranch nMW) [<] c2
                  Right (MkPGllState i (cast origR) brs, c3)
            in case parsed of
                 Left err      => Left (Left err)
                 Right (s, cN) => Right (i + 1, imInsert i s m, cN)

    readSlotKind : Nat -> Cursor -> Either KernelErr (PSlotKind, Cursor)
    readSlotKind nMW c = do
      (kt, c1) <- readU8 c
      case kt of
        0 => Right (PSlotEnd, c1)
        1 => do (tid, c2) <- readU32 c1; Right (PSlotTok (cast tid), c2)
        2 => do (tgt, c2) <- readU32 c1; Right (PSlotCall (cast tgt), c2)
        3 => do
          (posB, c2) <- readU8 c1
          (ws, c3)   <- readWords nMW [<] c2
          Right (PSlotGuard (posB /= 0) ws, c3)
        4 => do
          (ct, c2) <- readU8 c1
          (a0, c3) <- readU32 c2
          (fl, c4) <- readU8 c3
          op <- decodeControlOp ct a0 fl
          Right (PSlotControl op, c4)
        _ => Left (ErrBadWire ("bad GLL slot kind " ++ show kt))

    readSlots : Int -> Int -> Nat -> IntMap PGllSlot -> Cursor ->
                Either KernelErr (IntMap PGllSlot, Cursor)
    readSlots idx tot nMW mp c =
      case whilePure 22 (idx, mp, c) step of
        Left res => res
        Right (_, m, cur) => Right (m, cur)
      where
        step : (Int, IntMap PGllSlot, Cursor) ->
               Either (Either KernelErr (IntMap PGllSlot, Cursor)) (Int, IntMap PGllSlot, Cursor)
        step (i, m, cur) =
          if i >= tot then Left (Right (m, cur))
          else
            let parsed : Either KernelErr (PGllSlot, Cursor) = do
                  (stId, c1) <- readU32 cur
                  (bi, c2)   <- readU32 c1
                  (or_, c3)  <- readU32 c2
                  (ob, c4)   <- readU32 c3
                  (dp, c5)   <- readU32 c4
                  (sb, c6)   <- readU32 c5
                  (ie, c7)   <- readU8 c6
                  (sk, c8)   <- readSlotKind nMW c7
                  Right (MkPGllSlot i (cast stId) (cast bi) (cast or_) (cast ob) (cast dp) (cast sb) (ie /= 0) sk, c8)
            in case parsed of
                 Left err      => Left (Left err)
                 Right (s, cN) => Right (i + 1, imInsert i s m, cN)

------------------------------------------------------------------------------
-- `TGC1` Header View & Cold-Path Token Name Lookup
------------------------------------------------------------------------------

record TgcHeader where
  constructor MkTgcHeader
  isDeterministic : Bool
  usesLayout      : Bool
  hasNonAccCycle  : Bool
  tier            : Bits8
  nTok            : Int
  dfaStates       : Int
  dfaClasses      : Int
  dfaStartState   : Int
  offTrans        : Int
  offTokNames     : Int
  offSyntax       : Int

readTgcHeader : Cursor -> Either KernelErr TgcHeader
readTgcHeader c0 =
  if remaining c0 < tgc1TransOff
    then Left (ErrBadWire "truncated TGC1 header")
    else
      let magic = readU32At c0 0
      in if magic /= tgc1Magic
           then Left (ErrBadWire "bad TGC1 magic")
           else
             let flags   = readU32At c0 4
                 tierB   : Bits8 = cast (readU32At c0 8 .&. 0xff)
                 nTok    : Int = cast (readU32At c0 12)
                 nSt     : Int = cast (readU32At c0 16)
                 nCls    : Int = cast (readU32At c0 20)
                 startSt : Int = readI32At c0 24
                 offTr   : Int = cast (readU32At c0 28)
                 offNm   : Int = cast (readU32At c0 32)
                 offSyn  : Int = cast (readU32At c0 36)
                 totLen  = remaining c0
                 trBytes = nSt * nCls * 4
             in if offTr < tgc1TransOff || offTr + trBytes > totLen || offNm > totLen || offSyn > totLen
                  then Left (ErrBadWire "TGC1 section offset out of bounds")
                  else Right (MkTgcHeader
                    ((flags .&. 1) /= 0)
                    ((flags .&. 2) /= 0)
                    ((flags .&. 4) /= 0)
                    tierB nTok nSt nCls startSt offTr offNm offSyn)

readTgcTokName : Cursor -> TgcHeader -> Int -> String
readTgcTokName tgcBase hdr targetIdx =
  if targetIdx < 0 || targetIdx >= hdr.nTok
    then "token#" ++ show targetIdx
    else case seek hdr.offTokNames tgcBase of
           Left _ => "token#" ++ show targetIdx
           Right cStart =>
             case whilePure 16 (the Int 0, cStart) step of
               Left nm => nm
               Right _ => "token#" ++ show targetIdx
  where
    step : (Int, Cursor) -> Either String (Int, Cursor)
    step (i, c) =
      case readU32 c of
        Left _ => Left ("token#" ++ show targetIdx)
        Right (lenU32, c1) =>
          if i == targetIdx
            then case utf8 lenU32 c1 of
                   Left _        => Left ("token#" ++ show targetIdx)
                   Right (nm, _) => Left nm
            else case seek (position c1 + cast lenU32) tgcBase of
                   Left _   => Left ("token#" ++ show targetIdx)
                   Right c2 => Right (i + 1, c2)

------------------------------------------------------------------------------
-- Flat Zero-AVL `TGC1` Maximal-Munch + Lazy Reps Lexer
------------------------------------------------------------------------------

record PureTok where
  constructor MkPureTok
  tokId     : Int
  startByte : Int
  endByte   : Int
  startCol  : Int

dummyTok : PureTok
dummyTok = MkPureTok (-1) 0 0 0

record ScanInnerSt where
  constructor MkScanInnerSt
  siCur      : Cursor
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

insertRepsPairs : Int -> List (Int, Int) -> IntMap () -> IntMap ()
insertRepsPairs _ [] mp = mp
insertRepsPairs stride ((s, p) :: rest) mp =
  insertRepsPairs stride rest (imInsert (s * stride + p) () mp)

lexTgcToSTVec : Cursor -> TgcHeader -> Cursor -> STVec s PureTok -> ST s (Either KernelErr Int)
lexTgcToSTVec tgcBase hdr inBase tokVec =
  let totalLen = remaining inBase
      stride   = totalLen + 1
  in if totalLen <= 0
       then pure (Right 0)
       else if hdr.dfaStartState < 0
         then pure (Left (ErrLex 0 1 1 (readU8At inBase 0)))
         else do
           r <- whileST 28 (MkScanOuterSt 0 1 1 IMEmpty) (outerStep totalLen stride)
           case r of
             Left err => pure err
             Right _  => do
               cnt <- lenSTVec tokVec
               pure (Right (cast cnt))
  where
    innerStep : Int -> Int -> IntMap () -> ScanInnerSt -> Either ScanInnerSt ScanInnerSt
    innerStep totalLen stride repsFail si =
      if si.siPos >= totalLen
        then Left si
        else case byte si.siCur of
               Left _ => Left si
               Right (b, nextCur) =>
                 let cls : Int = cast (readU8At tgcBase (tgc1ClassLutOff + cast b))
                     pack = readU32At tgcBase (hdr.offTrans + (si.siState * hdr.dfaClasses + cls) * 4)
                 in if pack == tgc1DeadTrans
                      then Left si
                      else
                        let nxt   : Int  = cast (pack .&. 0x7fff)
                            inCyc : Bool = (pack .&. 0x8000) /= 0
                            isAcc : Bool = (pack .&. 0x10000) /= 0
                            isSkp : Bool = (pack .&. 0x20000) /= 0
                            nextPos  = si.siPos + 1
                            nextLine = if b == 10 then si.siLine + 1 else si.siLine
                            nextCol  = if b == 10 then 1 else si.siCol + 1
                        in if hdr.hasNonAccCycle && inCyc && isJust (imLookup (nxt * stride + nextPos) repsFail)
                             then Left si
                             else if isAcc
                               then
                                 let accK : Int = cast (prim__shr_Bits32 pack 18)
                                 in Right (MkScanInnerSt nextCur nxt nextPos nextLine nextCol
                                                         accK isSkp nextPos nextLine nextCol [])
                               else
                                 let vis' = if hdr.hasNonAccCycle && inCyc
                                              then (nxt, nextPos) :: si.siVisCycle
                                              else si.siVisCycle
                                 in Right (MkScanInnerSt nextCur nxt nextPos nextLine nextCol
                                                         si.siAccKind si.siAccSkip
                                                         si.siAccEnd si.siAccLine si.siAccCol vis')

    outerStep : Int -> Int -> ScanOuterSt -> ST s (Either (Either KernelErr Int) ScanOuterSt)
    outerStep totalLen stride so =
      if so.soPos >= totalLen
        then do
          cnt <- lenSTVec tokVec
          pure (Left (Right (cast cnt)))
        else
          let cur0   = case seek so.soPos inBase of Right c => c; Left _ => inBase
              initIn = MkScanInnerSt cur0 hdr.dfaStartState so.soPos so.soLine so.soCol
                                     (-1) False (-1) so.soLine so.soCol []
              doneIn = case whilePure 28 initIn (innerStep totalLen stride so.soRepsFail) of
                         Left r  => r
                         Right r => r
              reps1 = if hdr.hasNonAccCycle && not (isNil doneIn.siVisCycle)
                        then insertRepsPairs stride doneIn.siVisCycle so.soRepsFail
                        else so.soRepsFail
          in if doneIn.siAccKind < 0 || doneIn.siAccEnd <= so.soPos
               then pure (Left (Left (ErrLex (cast so.soPos) (cast so.soLine) (cast so.soCol) (readU8At inBase so.soPos))))
               else do
                 if doneIn.siAccSkip
                   then pure ()
                   else do
                     _ <- pushSTVec tokVec (MkPureTok doneIn.siAccKind so.soPos doneIn.siAccEnd so.soCol)
                     pure ()
                 pure (Right (MkScanOuterSt doneIn.siAccEnd doneIn.siAccLine doneIn.siAccCol reps1))

------------------------------------------------------------------------------
-- Flat Tier 0 LL(1) + Pratt Deterministic Stack VM over `TGC1` + `Linear.ST`
------------------------------------------------------------------------------

record TgcDetHdr where
  constructor MkTgcDetHdr
  nStates       : Int
  nTok          : Int
  stride        : Int
  entryState    : Int
  totalBranches : Int
  maxOrigBranch : Int
  rhsWordCount  : Int
  wideMaskWords : Int
  wideGuardCnt  : Int
  offPredict    : Int
  offLed        : Int
  offIsPratt    : Int
  offRoleParse  : Int
  offStateBase  : Int
  offBrStart    : Int
  offBrTrail    : Int
  offLedLeft    : Int
  offAdmits     : Int
  offOrigTrail  : Int
  offRhs        : Int
  offWideGuards : Int

readTgcDetHdr : Cursor -> TgcHeader -> Either KernelErr TgcDetHdr
readTgcDetHdr base hdr =
  let o = hdr.offSyntax
  in if o + 56 > remaining base
       then Left (ErrBadWire "truncated TGC1 Det header")
       else
         let nSt   : Int = cast (readU32At base o)
             strd  : Int = cast (readU32At base (o + 4))
             ent   : Int = cast (readU32At base (o + 8))
             totBr : Int = cast (readU32At base (o + 12))
             maxOb : Int = cast (readU32At base (o + 16))
             rhsW  : Int = cast (readU32At base (o + 20))
             wMW   : Int = cast (readU32At base (o + 24))
             wGC   : Int = cast (readU32At base (o + 28))
             oPred : Int = cast (readU32At base (o + 32))
             oLed  : Int = cast (readU32At base (o + 36))
             oPrt  : Int = cast (readU32At base (o + 40))
             oMeta : Int = cast (readU32At base (o + 44))
             oRhs  : Int = cast (readU32At base (o + 48))
             oWide : Int = cast (readU32At base (o + 52))
             oRole = oPrt + nSt
             oStB  = oMeta
             oBrS  = oStB + nSt * 4
             oBrT  = oBrS + totBr * 4
             oLedL = oBrT + totBr * 4
             oAdm  = oLedL + totBr * 4
             oOrT  = oAdm + align4 (nSt * maxOb)
         in Right (MkTgcDetHdr nSt hdr.nTok strd ent totBr maxOb rhsW wMW wGC
                               oPred oLed oPrt oRole oStB oBrS oBrT oLedL oAdm oOrT oRhs oWide)

record DetFrame where
  constructor MkDetFrame
  fKind     : Int32
  fPc       : Int
  fState    : Int
  fStartPos : Int
  fGlobalBr : Int
  fSavedL   : Int

record DetVmSt where
  constructor MkDetVmSt
  vmSp          : Int
  vmPos         : Int
  vmLayoutCol   : Int
  vmLastPrattP  : Int
  vmLastPrattSt : Int
  vmLastPrattBr : Int
  vmEvs         : SnocList Bits32

clampByte : Int -> Int -> Int -> Int
clampByte lo hi x = if x < lo then lo else if x > hi then hi else x

stTokAt : STVec s PureTok -> Int -> ST s PureTok
stTokAt toks pos = do
  mt <- readSTVec toks (cast pos)
  pure (fromMaybe dummyTok mt)

stPeekLa : TgcDetHdr -> STVec s PureTok -> Int -> Int -> ST s Int
stPeekLa dh toks tokCount pos =
  if pos < tokCount
    then do
      tk <- stTokAt toks pos
      pure (if tk.tokId >= 0 && tk.tokId < dh.nTok then tk.tokId else dh.nTok)
    else pure dh.nTok

stSpanBytes : STVec s PureTok -> Int -> Int -> Int -> Int -> ST s (Bits32, Bits32)
stSpanBytes toks tokCount textLen startPos endPos =
  if startPos < endPos && startPos >= 0 && endPos <= tokCount
    then do
      t0 <- stTokAt toks startPos
      t1 <- stTokAt toks (endPos - 1)
      let s1 = clampByte 0 textLen t0.startByte
      let e1 = clampByte s1 textLen t1.endByte
      pure (cast s1, cast e1)
    else if startPos < tokCount && startPos >= 0
      then do
        t0 <- stTokAt toks startPos
        let o1 = clampByte 0 textLen t0.startByte
        pure (cast o1, cast o1)
      else do
        let o1 = clampByte 0 textLen textLen
        pure (cast o1, cast o1)

detSyntaxErr : Cursor -> TgcHeader -> STVec s PureTok -> Int -> Int -> Int -> List Bits32 -> ST s KernelErr
detSyntaxErr _ _ toks tokCount textLen pos expected =
  if pos < tokCount && pos >= 0
    then do
      tk <- stTokAt toks pos
      pure (ErrUnexpectedToken (cast tk.startByte) (cast tk.endByte)
                               (cast tk.tokId) (cast pos) expected)
    else pure (ErrParse (cast textLen) (cast textLen) "unexpected end of input" expected)

detExpectedFromPredict : Cursor -> TgcDetHdr -> Int -> List Bits32
detExpectedFromPredict tgcBase dh stId =
  case whilePure 16 (the Int 0, the (SnocList Bits32) [<]) (step (stId * dh.stride)) of
    Left out      => out
    Right (_, sn) => sn <>> []
  where
    step : Int -> (Int, SnocList Bits32) -> Either (List Bits32) (Int, SnocList Bits32)
    step rowOff (t, sn) =
      if t >= dh.nTok then Left (sn <>> [])
      else
        let cell = readI32At tgcBase (dh.offPredict + (rowOff + t) * 4)
        in Right (t + 1, if cell >= 0 then sn :< cast t else sn)

detCheckAdmits : Cursor -> TgcDetHdr -> Int -> Int -> Bool
detCheckAdmits tgcBase dh stId origBr =
  if stId >= 0 && origBr >= 0 && origBr < dh.maxOrigBranch
    then readU8At tgcBase (dh.offAdmits + stId * dh.maxOrigBranch + origBr) /= 0
    else False

detExpectedFromPrattLed : Cursor -> TgcDetHdr -> Int -> Int -> List Bits32
detExpectedFromPrattLed tgcBase dh stId lastOrigBr =
  let rowOff = stId * dh.stride
      base   = readI32At tgcBase (dh.offStateBase + stId * 4)
  in case whilePure 16 (the Int 0, the (SnocList Bits32) [<]) (step rowOff base) of
       Left out      => out
       Right (_, sn) => sn <>> []
  where
    step : Int -> Int -> (Int, SnocList Bits32) -> Either (List Bits32) (Int, SnocList Bits32)
    step rowOff base (t, sn) =
      if t >= dh.nTok then Left (sn <>> [])
      else
        let ledLoc = readI32At tgcBase (dh.offLed + (rowOff + t) * 4)
        in if ledLoc >= 0
             then
               let gBr    = base + ledLoc
                   leftSt = readI32At tgcBase (dh.offLedLeft + gBr * 4)
               in Right (t + 1, if detCheckAdmits tgcBase dh leftSt lastOrigBr then sn :< cast t else sn)
             else Right (t + 1, sn)

detTestWideBit : Cursor -> TgcDetHdr -> Int -> Int -> Bool
detTestWideBit tgcBase dh gIdx tok =
  if tok < 0 || tok >= dh.nTok then False
  else
    let wi = prim__shr_Int tok 6
        bi : Bits64 = cast (prim__and_Int tok 63)
        w  = readU64At tgcBase (dh.offWideGuards + (gIdx * dh.wideMaskWords + wi) * 8)
    in (w .&. prim__shl_Bits64 1 bi) /= 0

detExpectedFromSmallMask : Cursor -> TgcDetHdr -> Bits32 -> Bits32 -> Bool -> List Bits32
detExpectedFromSmallMask tgcBase dh lo hi isPos =
  case whilePure 16 (the Int 0, the (SnocList Bits32) [<]) step of
    Left out      => out
    Right (_, sn) => sn <>> []
  where
    step : (Int, SnocList Bits32) -> Either (List Bits32) (Int, SnocList Bits32)
    step (t, sn) =
      if t >= dh.nTok then Left (sn <>> [])
      else if readU8At tgcBase (dh.offRoleParse + t) == 0
        then Right (t + 1, sn)
        else
          let inM = if t < 32 then (lo .&. prim__shl_Bits32 1 (cast t)) /= 0
                    else if t < 64 then (hi .&. prim__shl_Bits32 1 (cast (t - 32))) /= 0
                    else False
              ok  = if isPos then inM else not inM
          in Right (t + 1, if ok then sn :< cast t else sn)

detExpectedFromWideMask : Cursor -> TgcDetHdr -> Int -> Bool -> List Bits32
detExpectedFromWideMask tgcBase dh gIdx isPos =
  case whilePure 16 (the Int 0, the (SnocList Bits32) [<]) step of
    Left out      => out
    Right (_, sn) => sn <>> []
  where
    step : (Int, SnocList Bits32) -> Either (List Bits32) (Int, SnocList Bits32)
    step (t, sn) =
      if t >= dh.nTok then Left (sn <>> [])
      else if readU8At tgcBase (dh.offRoleParse + t) == 0
        then Right (t + 1, sn)
        else
          let inM = detTestWideBit tgcBase dh gIdx t
              ok  = if isPos then inM else not inM
          in Right (t + 1, if ok then sn :< cast t else sn)

evalDetLayout : STVec s PureTok -> Int -> Int -> Int -> LayoutOp -> ST s (Either (Int, Int) Int)
evalDetLayout toks tokCount pos activeCol op = do
  let atEof = pos >= tokCount
  curCol <- if atEof then pure 0 else do tk <- stTokAt toks pos; pure tk.startCol
  pure $ case op of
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

detLayoutErr : STVec s PureTok -> Int -> Int -> Int -> Int -> Int -> ST s KernelErr
detLayoutErr toks tokCount textLen pos expC actC =
  if pos < tokCount && pos >= 0
    then do
      tk <- stTokAt toks pos
      pure (ErrParse (cast tk.startByte) (cast tk.endByte)
                     ("invalid indentation: expected col " ++ show expC ++ ", got " ++ show actC) [])
    else pure (ErrParse (cast textLen) (cast textLen)
                        ("invalid indentation: expected col " ++ show expC ++ ", got " ++ show actC) [])

detRunTrailingGuards : Cursor -> TgcHeader -> TgcDetHdr -> STVec s PureTok ->
                       Int -> Int -> Int -> Int -> Int -> Int ->
                       ST s (Either KernelErr Int)
detRunTrailingGuards tgcBase hdr dh toks tokCount textLen pos la initLayout startPc =
  if startPc < 0
    then pure (Right initLayout)
    else do
      r <- whileST 16 (startPc, initLayout) $ \(pc, lCol) =>
        let op : Int32 = cast (readU32At tgcBase (dh.offRhs + pc * 4))
        in if op == OP_END
             then pure (Left (Right lCol))
             else if op == OP_COMMIT
               then pure (Right (pc + 1, lCol))
               else if op == OP_FORBID_NEXT
                 then
                   let lo  = readU32At tgcBase (dh.offRhs + (pc + 1) * 4)
                       hi  = readU32At tgcBase (dh.offRhs + (pc + 2) * 4)
                       hit = if la >= dh.nTok then False
                             else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                             else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                             else False
                   in if hit
                        then do
                          err <- detSyntaxErr tgcBase hdr toks tokCount textLen pos
                                              (detExpectedFromSmallMask tgcBase dh lo hi False)
                          pure (Left (Left err))
                        else pure (Right (pc + 3, lCol))
                 else if op == OP_REQUIRE_NEXT
                   then
                     let lo  = readU32At tgcBase (dh.offRhs + (pc + 1) * 4)
                         hi  = readU32At tgcBase (dh.offRhs + (pc + 2) * 4)
                         hit = if la >= dh.nTok then False
                               else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                               else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                               else False
                     in if hit
                          then pure (Right (pc + 3, lCol))
                          else do
                            err <- detSyntaxErr tgcBase hdr toks tokCount textLen pos
                                                (detExpectedFromSmallMask tgcBase dh lo hi True)
                            pure (Left (Left err))
                   else if op == OP_FORBID_NEXT_WIDE
                     then
                       let gIdx = readI32At tgcBase (dh.offRhs + (pc + 1) * 4)
                           hit  = if la >= dh.nTok then False else detTestWideBit tgcBase dh gIdx la
                       in if hit
                            then do
                              err <- detSyntaxErr tgcBase hdr toks tokCount textLen pos
                                                  (detExpectedFromWideMask tgcBase dh gIdx False)
                              pure (Left (Left err))
                            else pure (Right (pc + 2, lCol))
                     else if op == OP_REQUIRE_NEXT_WIDE
                       then
                         let gIdx = readI32At tgcBase (dh.offRhs + (pc + 1) * 4)
                             hit  = if la >= dh.nTok then False else detTestWideBit tgcBase dh gIdx la
                         in if hit
                              then pure (Right (pc + 2, lCol))
                              else do
                                err <- detSyntaxErr tgcBase hdr toks tokCount textLen pos
                                                    (detExpectedFromWideMask tgcBase dh gIdx True)
                                pure (Left (Left err))
                       else if op == OP_LAYOUT_CHECK
                         then do
                           let lCode : Int32 = cast (readU32At tgcBase (dh.offRhs + (pc + 1) * 4))
                           lr <- evalDetLayout toks tokCount pos lCol (int32ToLayoutOp lCode)
                           case lr of
                             Right lCol1       => pure (Right (pc + 2, lCol1))
                             Left (expC, actC) => do
                               err <- detLayoutErr toks tokCount textLen pos expC actC
                               pure (Left (Left err))
                         else pure (Left (Right lCol))
      pure (case r of Left out => out; Right (_, col) => Right col)

detPushCall : Cursor -> TgcHeader -> TgcDetHdr -> STVec s PureTok -> STVec s DetFrame ->
              Int -> Int -> Int -> Int -> Int -> Int ->
              ST s (Either KernelErr Int)
detPushCall tgcBase hdr dh toks stack tokCount textLen targetSt pos la layoutCol =
  let brLoc = readI32At tgcBase (dh.offPredict + (targetSt * dh.stride + la) * 4)
  in if brLoc < 0
       then do
         err <- detSyntaxErr tgcBase hdr toks tokCount textLen pos (detExpectedFromPredict tgcBase dh targetSt)
         pure (Left err)
       else do
         let base  = readI32At tgcBase (dh.offStateBase + targetSt * 4)
         let gBr   = base + brLoc
         let pc0   = readI32At tgcBase (dh.offBrStart + gBr * 4)
         let isP   = readU8At tgcBase (dh.offIsPratt + targetSt) /= 0
         let fKind = if isP then FRAME_PRATT_NUD else FRAME_LL1
         spIdx <- pushSTVec stack (MkDetFrame fKind pc0 targetSt pos gBr layoutCol)
         pure (Right (cast spIdx))

runDetTgcST : Cursor -> TgcHeader -> TgcDetHdr -> STVec s PureTok -> Int -> Int ->
              ST s (Either KernelErr ParsedEvents)
runDetTgcST tgcBase hdr dh toks tokCount textLen = do
  stack <- newSTVec 64
  la0   <- stPeekLa dh toks tokCount 0
  r0    <- detPushCall tgcBase hdr dh toks stack tokCount textLen dh.entryState 0 la0 (-1)
  case r0 of
    Left err => pure (Left err)
    Right sp0 => do
      res <- whileST 29 (MkDetVmSt sp0 0 (-1) (-1) (-1) (-1) [<]) (vmStep stack)
      pure $ case res of
        Left done => done
        Right _   => Left (ErrParse (cast textLen) (cast textLen) "deterministic VM step limit exceeded" [])
  where
    vmStep : STVec s DetFrame -> DetVmSt -> ST s (Either (Either KernelErr ParsedEvents) DetVmSt)
    vmStep stack st =
      if st.vmSp < 0
        then
          if st.vmPos >= tokCount
            then pure (Left (Right (MkParsedEvents hdt1FlagUnambiguous (st.vmEvs <>> []))))
            else do
              let ex = if st.vmLastPrattP == st.vmPos && st.vmLastPrattSt >= 0
                         then detExpectedFromPrattLed tgcBase dh st.vmLastPrattSt st.vmLastPrattBr
                         else []
              err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos ex
              pure (Left (Left err))
        else do
          mFr <- readSTVec stack (cast st.vmSp)
          case mFr of
            Nothing => do
              err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos []
              pure (Left (Left err))
            Just fr =>
              let pc = fr.fPc
                  op : Int32 = cast (readU32At tgcBase (dh.offRhs + pc * 4))
              in if op == OP_TOK
                   then do
                     let wantTok = readI32At tgcBase (dh.offRhs + (pc + 1) * 4)
                     la <- stPeekLa dh toks tokCount st.vmPos
                     if la == wantTok && st.vmPos < tokCount
                       then do
                         _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 2 } fr)
                         tk <- stTokAt toks st.vmPos
                         let s1 : Bits32 = cast (clampByte 0 textLen tk.startByte)
                         let e1 : Bits32 = cast (clampByte (cast s1) textLen tk.endByte)
                         let evs1 = st.vmEvs :< (cast wantTok .&. hdt1IdMask) :< 0 :< s1 :< e1
                         pure (Right ({ vmPos := st.vmPos + 1, vmEvs := evs1 } st))
                       else do
                         err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos [cast wantTok]
                         pure (Left (Left err))
                   else if op == OP_CALL
                     then do
                       let targetSt = readI32At tgcBase (dh.offRhs + (pc + 1) * 4)
                       _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 2 } fr)
                       la <- stPeekLa dh toks tokCount st.vmPos
                       rc <- detPushCall tgcBase hdr dh toks stack tokCount textLen targetSt st.vmPos la st.vmLayoutCol
                       case rc of
                         Left err  => pure (Left (Left err))
                         Right sp1 => pure (Right ({ vmSp := sp1 } st))
                     else if op == OP_REDUCE
                       then do
                         let origRule : Bits32 = readU32At tgcBase (dh.offRhs + (pc + 1) * 4)
                         let origBr   : Bits32 = readU32At tgcBase (dh.offRhs + (pc + 2) * 4)
                         let origBrInt : Int   = cast origBr
                         (sb, eb) <- stSpanBytes toks tokCount textLen fr.fStartPos st.vmPos
                         let evs1 = st.vmEvs :< (hdt1TagMask .|. (origRule .&. hdt1IdMask)) :< origBr :< sb :< eb
                         if fr.fKind == FRAME_LL1
                           then do
                             _ <- popSTVec stack
                             pure (Right ({ vmSp := st.vmSp - 1, vmLayoutCol := fr.fSavedL, vmEvs := evs1 } st))
                           else do
                             la <- stPeekLa dh toks tokCount st.vmPos
                             let ledLoc = readI32At tgcBase (dh.offLed + (fr.fState * dh.stride + la) * 4)
                             let mCont : Maybe (Int, Int) =
                                   if ledLoc < 0 then Nothing
                                   else
                                     let base   = readI32At tgcBase (dh.offStateBase + fr.fState * 4)
                                         ledGBr = base + ledLoc
                                         leftSt = readI32At tgcBase (dh.offLedLeft + ledGBr * 4)
                                     in if detCheckAdmits tgcBase dh leftSt origBrInt
                                          then Just (ledGBr, leftSt)
                                          else Nothing
                             case mCont of
                               Just (ledGBr, leftSt) => do
                                 let leftTrPc = readI32At tgcBase (dh.offOrigTrail + (leftSt * dh.maxOrigBranch + origBrInt) * 4)
                                 tg <- detRunTrailingGuards tgcBase hdr dh toks tokCount textLen st.vmPos la st.vmLayoutCol leftTrPc
                                 case tg of
                                   Left err    => pure (Left (Left err))
                                   Right lCol1 => do
                                     let nextPc = readI32At tgcBase (dh.offBrStart + ledGBr * 4)
                                     _ <- replaceSTVec stack (cast st.vmSp)
                                            ({ fKind := FRAME_PRATT_LED, fPc := nextPc, fGlobalBr := ledGBr } fr)
                                     pure (Right ({ vmLayoutCol := lCol1, vmEvs := evs1 } st))
                               Nothing => do
                                 let trailPc = readI32At tgcBase (dh.offBrTrail + fr.fGlobalBr * 4)
                                 tg <- detRunTrailingGuards tgcBase hdr dh toks tokCount textLen st.vmPos la st.vmLayoutCol trailPc
                                 case tg of
                                   Left err => pure (Left (Left err))
                                   Right _  => do
                                     _ <- popSTVec stack
                                     pure (Right ({ vmSp          := st.vmSp - 1
                                                  , vmLayoutCol   := fr.fSavedL
                                                  , vmLastPrattP  := st.vmPos
                                                  , vmLastPrattSt := fr.fState
                                                  , vmLastPrattBr := origBrInt
                                                  , vmEvs         := evs1
                                                  } st))
                       else if op == OP_FORBID_NEXT
                         then do
                           let lo = readU32At tgcBase (dh.offRhs + (pc + 1) * 4)
                           let hi = readU32At tgcBase (dh.offRhs + (pc + 2) * 4)
                           la <- stPeekLa dh toks tokCount st.vmPos
                           let hit = if la >= dh.nTok then False
                                     else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                                     else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                                     else False
                           if hit
                             then do
                               err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos
                                                   (detExpectedFromSmallMask tgcBase dh lo hi False)
                               pure (Left (Left err))
                             else do
                               _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 3 } fr)
                               pure (Right st)
                         else if op == OP_REQUIRE_NEXT
                           then do
                             let lo = readU32At tgcBase (dh.offRhs + (pc + 1) * 4)
                             let hi = readU32At tgcBase (dh.offRhs + (pc + 2) * 4)
                             la <- stPeekLa dh toks tokCount st.vmPos
                             let hit = if la >= dh.nTok then False
                                       else if la < 32 then (lo .&. prim__shl_Bits32 1 (cast la)) /= 0
                                       else if la < 64 then (hi .&. prim__shl_Bits32 1 (cast (la - 32))) /= 0
                                       else False
                             if hit
                               then do
                                 _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 3 } fr)
                                 pure (Right st)
                               else do
                                 err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos
                                                     (detExpectedFromSmallMask tgcBase dh lo hi True)
                                 pure (Left (Left err))
                           else if op == OP_FORBID_NEXT_WIDE
                             then do
                               let gIdx = readI32At tgcBase (dh.offRhs + (pc + 1) * 4)
                               la <- stPeekLa dh toks tokCount st.vmPos
                               let hit = if la >= dh.nTok then False else detTestWideBit tgcBase dh gIdx la
                               if hit
                                 then do
                                   err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos
                                                       (detExpectedFromWideMask tgcBase dh gIdx False)
                                   pure (Left (Left err))
                                 else do
                                   _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 2 } fr)
                                   pure (Right st)
                             else if op == OP_REQUIRE_NEXT_WIDE
                               then do
                                 let gIdx = readI32At tgcBase (dh.offRhs + (pc + 1) * 4)
                                 la <- stPeekLa dh toks tokCount st.vmPos
                                 let hit = if la >= dh.nTok then False else detTestWideBit tgcBase dh gIdx la
                                 if hit
                                   then do
                                     _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 2 } fr)
                                     pure (Right st)
                                   else do
                                     err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos
                                                         (detExpectedFromWideMask tgcBase dh gIdx True)
                                     pure (Left (Left err))
                               else if op == OP_LAYOUT_CHECK
                                 then do
                                   let lCode : Int32 = cast (readU32At tgcBase (dh.offRhs + (pc + 1) * 4))
                                   lr <- evalDetLayout toks tokCount st.vmPos st.vmLayoutCol (int32ToLayoutOp lCode)
                                   case lr of
                                     Right lCol1 => do
                                       _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 2 } fr)
                                       pure (Right ({ vmLayoutCol := lCol1 } st))
                                     Left (expC, actC) => do
                                       err <- detLayoutErr toks tokCount textLen st.vmPos expC actC
                                       pure (Left (Left err))
                                 else if op == OP_COMMIT
                                   then do
                                     _ <- replaceSTVec stack (cast st.vmSp) ({ fPc := pc + 1 } fr)
                                     pure (Right st)
                                   else do
                                     err <- detSyntaxErr tgcBase hdr toks tokCount textLen st.vmPos []
                                     pure (Left (Left err))

------------------------------------------------------------------------------
-- Pure Tier 1 GLL + Leo + SPPF Walker (for Non-Deterministic Grammars)
------------------------------------------------------------------------------

memberWordsList : Int -> List Bits64 -> Bool
memberWordsList i ws =
  if i < 0 then False
  else go (prim__shr_Int i 6) (prim__and_Int i 63) ws
  where
    go : Int -> Int -> List Bits64 -> Bool
    go _ _ [] = False
    go wIdx bitIdx (w :: rest) =
      if wIdx == 0
        then (w .&. prim__shl_Bits64 1 (cast bitIdx)) /= 0
        else go (wIdx - 1) bitIdx rest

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
  = PLeaf Int Int Int Int
  | PInter Int Int Int Int Int
  | PNonterm Int Int Int Int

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
  = PWDesc Int Int Int Int
  | PWComplete Int Int Int Int Int
  | PWLeo Int Int Int

record PGllCtx where
  constructor MkPGllCtx
  pcTable      : PGllTable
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
  pcGssHere    : IntMap (List (Int, Int))
  pcPoppedHere : IntMap Int
  pcInterHere  : IntMap (List (Int, Int))
  pcSeenHere   : IntMap (List (Int, Int, Int))
  pcFrontier   : IntMap (List PFrontierItem)
  pcWork       : SnocList PWork
  pcNewEdges   : SnocList (Int, PGssEdge)
  pcAccept     : Int
  pcLayoutErr  : Maybe (Int, Int, Int, Int) -- (startByte, endByte, expCol, actCol)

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

pEnqueueDesc : Int -> Int -> Int -> Int -> PGllCtx -> PGllCtx
pEnqueueDesc slotId left gssId lCol ctx =
  let old = fromMaybe [] (imLookup gssId ctx.pcSeenHere)
  in if pSeenContains slotId left lCol old
       then ctx
       else { pcSeenHere := imInsert gssId ((slotId, left, lCol) :: old) ctx.pcSeenHere
            , pcWork := ctx.pcWork :< PWDesc slotId left gssId lCol
            } ctx

pAddFrontier : Int -> PFrontierItem -> PGllCtx -> PGllCtx
pAddFrontier tokId item ctx =
  let old = fromMaybe [] (imLookup tokId ctx.pcFrontier)
  in { pcFrontier := imInsert tokId (item :: old) ctx.pcFrontier } ctx

pLookupPairList : Int -> List (Int, Int) -> Maybe Int
pLookupPairList _ [] = Nothing
pLookupPairList k ((k0, v0) :: rest) = if k0 == k then Just v0 else pLookupPairList k rest

pInternInter : Int -> Int -> Int -> Int -> Int -> Int -> PGllCtx -> (Int, PGllCtx)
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

pPushCont : Int -> Int -> Int -> Int -> Int -> PGllCtx -> PGllCtx
pPushCont nextSlot left parentGss child lCol ctx =
  let sl = pSlotAt ctx.pcTable nextSlot
  in if sl.isEnd
       then { pcWork := ctx.pcWork :< PWComplete sl.origRule sl.origBranch left child parentGss } ctx
       else if sl.synBefore <= 1
         then pEnqueueDesc nextSlot child parentGss lCol ctx
         else
           let (interId, ctx1) = pInternInter nextSlot parentGss sl.origRule sl.origBranch left child ctx
           in pEnqueueDesc nextSlot interId parentGss lCol ctx1

pSeedBranches : Int -> Int -> List PGllBranch -> PGllCtx -> PGllCtx
pSeedBranches _ _ [] ctx = ctx
pSeedBranches gssId lCol (br :: rest) ctx =
  let admit = if not ctx.pcPrune then True
              else if ctx.pcCurTok >= 0 then memberWordsList ctx.pcCurTok br.predictWords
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
                      PSlotEnd       => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                      PSlotCall _    => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                      PSlotGuard _ _ => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
                      PSlotControl _ => pEnqueueDesc br.firstSlot (-1) gssId lCol ctx
  in pSeedBranches gssId lCol rest ctx1

pGssFor : Int -> Int -> PGllCtx -> (Int, Bool, PGllCtx)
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

pProcessDesc : Int -> Int -> Int -> Int -> PGllCtx -> PGllCtx
pProcessDesc slotId left gssId lCol ctx =
  let sl = pSlotAt ctx.pcTable slotId
  in case sl.kind of
       PSlotEnd =>
         { pcWork := ctx.pcWork :< PWComplete sl.origRule sl.origBranch left (-1) gssId } ctx
       PSlotTok t =>
         if not ctx.pcPrune || ctx.pcCurTok == t
           then pAddFrontier t (MkPFrontierItem slotId left gssId lCol) ctx
           else ctx
       PSlotGuard positive ws =>
         let hit = if ctx.pcCurTok >= 0 then memberWordsList ctx.pcCurTok ws else False
             ok  = if positive then hit else not hit
         in if ok then pEnqueueDesc (slotId + 1) left gssId lCol ctx else ctx
       PSlotControl op =>
         case op of
           Layout lop =>
             case evalPureLayout ctx.pcTokMap ctx.pcTokCount ctx.pcPos lCol lop of
               Right lCol1 => pEnqueueDesc (slotId + 1) left gssId lCol1 ctx
               Left (expC, actC) =>
                 let (sb, eb) = case imLookup ctx.pcPos ctx.pcTokMap of
                                  Just tk => (tk.startByte, tk.endByte)
                                  Nothing => (ctx.pcTextLen, ctx.pcTextLen)
                 in { pcLayoutErr := Just (sb, eb, expC, actC) } ctx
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

pPopEdges : Int -> List PGssEdge -> PGllCtx -> PGllCtx
pPopEdges _ [] ctx = ctx
pPopEdges nid (e :: rest) ctx =
  let ctx1 = if e.peLeoTarget >= 0
               then { pcWork := ctx.pcWork :< PWLeo e.peLeoTarget e.peLeoInnerStep nid } ctx
               else pPushCont e.peNextSlot e.peLeftNode e.peParentGss nid e.peLayoutCol ctx
  in pPopEdges nid rest ctx1

pCompleteWith : Int -> Maybe PFam -> Maybe PLeoFam -> PGllCtx -> PGllCtx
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

pRunClosure : PGllCtx -> PGllCtx
pRunClosure ctx0 =
  let q0 = ctx0.pcWork <>> []
      c0 = { pcWork := [<] } ctx0
  in case whilePure 26 (q0, c0) step of
       Left done    => done
       Right (_, c) => c
  where
    step : (List PWork, PGllCtx) -> Either PGllCtx (List PWork, PGllCtx)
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

pFinalizeLeo : List (Int, PGssEdge) -> PGllCtx -> PGllCtx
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

pAdvanceFrontier : Int -> List PFrontierItem -> PGllCtx -> PGllCtx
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

runPureGll : Bool -> Bool -> PGllTable -> IntMap PureTok -> Int -> Int -> (Bool, PGllCtx)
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
    tokenStep : (Int, PGllCtx) -> Either (Bool, PGllCtx) (Int, PGllCtx)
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

data PWalkTask
  = PTaskVisit Int
  | PTaskReduce Int Int Bits32 Bits32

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
pushLeoTasks tokMap tokCount textLen rightPos outerFirst stack = go outerFirst stack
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

walkPureSppfQuads : PGllCtx -> Either KernelErr (List Bits32)
walkPureSppfQuads ctx =
  if ctx.pcAccept < 0
    then Left (ErrParse (cast ctx.pcTextLen) (cast ctx.pcTextLen) "no accepting derivation" [])
    else
      case whilePure 28 ([PTaskVisit ctx.pcAccept], the (SnocList Bits32) [<]) step of
        Left res       => res
        Right (_, acc) => Right (acc <>> [])
  where
    step : (List PWalkTask, SnocList Bits32) ->
           Either (Either KernelErr (List Bits32)) (List PWalkTask, SnocList Bits32)
    step ([], acc) = Left (Right (acc <>> []))
    step (PTaskReduce origR origB sb eb :: stk, acc) =
      Right (stk, acc :< (hdt1TagMask .|. (cast origR .&. hdt1IdMask)) :< cast origB :< sb :< eb)
    step (PTaskVisit nid :: stk, acc) =
      case imLookup nid ctx.pcSppfMap of
        Nothing => Right (stk, acc)
        Just nd =>
          case nd.pnKind of
            PLeaf tokId _ sByte eByte =>
              let s1 = clampByte 0 ctx.pcTextLen sByte
                  e1 = clampByte s1 ctx.pcTextLen eByte
              in Right (stk, acc :< (cast tokId .&. hdt1IdMask) :< 0 :< cast s1 :< cast e1)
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

buildPureParseError : Cursor -> TgcHeader -> PGllTable ->
                      IntMap PureTok -> Int -> Int -> Maybe (Int, Int, Int, Int) -> KernelErr
buildPureParseError _ _ tbl tokMap tokCount textLen mLayoutErr =
  let (_, errCtx) = runPureGll False False tbl tokMap tokCount textLen
      expected = pExpectedFromFrontier errCtx.pcFrontier
  in case errCtx.pcLayoutErr <|> mLayoutErr of
       Just (sb, eb, expC, actC) =>
         ErrParse (cast sb) (cast eb)
                  ("invalid indentation: expected col " ++ show expC ++ ", got " ++ show actC) expected
       Nothing =>
         if errCtx.pcPos < tokCount
           then case imLookup errCtx.pcPos tokMap of
                  Just tk =>
                    ErrUnexpectedToken (cast tk.startByte) (cast tk.endByte)
                                       (cast tk.tokId) (cast errCtx.pcPos) expected
                  Nothing => ErrParse (cast textLen) (cast textLen) "unexpected end of input" expected
           else ErrParse (cast textLen) (cast textLen) "unexpected end of input" expected

------------------------------------------------------------------------------
-- Six Exported Freestanding Wasm64 `idris2ts` Entry Points
------------------------------------------------------------------------------

detErrMsg : DetBuildErr -> String
detErrMsg NotDeterministic = "grammar is not deterministic"
detErrMsg TableTooLarge    = "deterministic dispatch table exceeds bounds"
detErrMsg AllocFailed      = "buffer allocation failed"

export
compileSpec : (spec : Packed) -> Either KernelErr CompiledSpec
compileSpec spec = do
  ds  <- decodeSpec spec
  dfa <- compileDecodedLexer ds
  vg  <- compileDecodedGrammar ds dfa
  let nStDfa : Int = cast dfa.nStates
  let nCls   : Int = cast dfa.nClasses
  let nTokI  : Int = cast ds.nTok
  if nStDfa >= 32767 || nTokI >= 16383
    then Left (ErrGrammar "DFA exceeds TGC1 compact table bounds")
    else do
      let flat  = verifiedFlat vg
      let isDet = verifiedIsDet vg
      let tierB = tierToBits8 (verifiedTier vg)
      let flags : Bits32 = (if isDet then 1 else 0)
                       .|. (if flat.usesLayout then 2 else 0)
                       .|. (if dfa.hasNonAccCycle then 4 else 0)
      let offTr  = tgc1TransOff
      let offNm  = offTr + nStDfa * nCls * 4
      let (nmLen, nmBytes) = encodeTokNames (cursor spec) (toList ds.toks) 0 [<]
      let offSyn = offNm + nmLen
      let hdrBytes =
            pushU32LE (cast offSyn) $
            pushU32LE (cast offNm) $
            pushU32LE (cast offTr) $
            pushI32LE dfa.startState $
            pushU32LE (cast nCls) $
            pushU32LE (cast nStDfa) $
            pushU32LE (cast nTokI) $
            pushU32LE (cast tierB) $
            pushU32LE flags $
            pushU32LE tgc1Magic [<]
      let a1 = encodeClassLut dfa hdrBytes
      let a2 = encodeDfaTrans dfa (toList dfa.trans) a1
      let a3 = pushBytesList (nmBytes <>> []) a2
      synBytes <- if isDet
                    then case compilePureDet vg of
                           Left e     => Left (ErrGrammar (detErrMsg e))
                           Right prog => Right (encodeDetSection offSyn prog a3 <>> [])
                    else
                      let tbl = buildPGllTable vg
                          nMW : Int = cast (wordCount ds.nTok)
                      in Right (encodeGllSection nMW tbl a3 <>> [])
      Right (MkCompiledSpec
        tierB isDet (cast flat.nStates) (cast dfa.nStates) (cast dfa.nClasses)
        dfa.hasNonAccCycle synBytes)

export
analyzeSpec : (spec : Packed) -> (checkAmbig : Bits8) ->
              (maxWitnessLen : Bits32) -> (maxSearchSteps : Bits32) ->
              Either KernelErr AnalyzeResult
analyzeSpec spec checkAmbig maxWitnessLen maxSearchSteps = do
  doCheck <- decodeFlag01 "checkAmbig" checkAmbig
  ds  <- decodeSpec spec
  dfa <- compileDecodedLexer ds
  vg  <- compileDecodedGrammar ds dfa
  let flat  = verifiedFlat vg
      tByte = tierToBits8 (verifiedTier vg)
      isDet = verifiedIsDet vg
      nSt : Bits32 = cast flat.nStates
      dSt : Bits32 = cast dfa.nStates
      dCl : Bits32 = cast dfa.nClasses
  if not doCheck
    then Right (MkAnalyzeResult tByte isDet nSt dSt dCl 3 [] 0 maxWitnessLen maxSearchSteps)
    else case checkAmbiguity vg (cast maxWitnessLen) (cast maxSearchSteps) of
           AmbiguityProvenDet =>
             Right (MkAnalyzeResult tByte isDet nSt dSt dCl 0 [] 0 maxWitnessLen maxSearchSteps)
           AmbiguityFound witness cnt =>
             Right (MkAnalyzeResult tByte isDet nSt dSt dCl 1
                      (map (\t => cast (intOf t)) witness) (cast cnt)
                      maxWitnessLen maxSearchSteps)
           AmbiguityUnproven mLen mSteps =>
             Right (MkAnalyzeResult tByte isDet nSt dSt dCl 2 [] 0 (cast mLen) (cast mSteps))

decodeDialect : Bits8 -> Either KernelErr LarkDialect
decodeDialect 0 = Right OpenAiLark
decodeDialect 1 = Right HadalLark
decodeDialect b = Left (ErrBadWire ("invalid dialect code " ++ show b))

decodeGluingStrategy : Bits8 -> Either KernelErr GluingStrategy
decodeGluingStrategy 0 = Right GluingStrict
decodeGluingStrategy 1 = Right GluingAllowUnsafe
decodeGluingStrategy b = Left (ErrBadWire ("invalid gluingStrategy code " ++ show b))

findTooLarge : List (LarkProblem tok rule) -> Maybe (Nat, Nat)
findTooLarge [] = Nothing
findTooLarge (GrammarTooLarge actual lim :: _) = Just (actual, lim)
findTooLarge (_ :: rest) = findTooLarge rest

export
emitLarkFromSpec : (spec : Packed) -> (dialect : Bits8) -> (compact : Bits8) ->
                   (gluingStrategy : Bits8) -> (maxBytes : Bits32) ->
                   Either KernelErr LarkBundle
emitLarkFromSpec spec dialect compact gluingStrategy maxBytes = do
  dial   <- decodeDialect dialect
  isComp <- decodeFlag01 "compact" compact
  gluing <- decodeGluingStrategy gluingStrategy
  let mMaxBytes : Maybe Nat = if maxBytes == 0 then Nothing else Just (cast maxBytes)
  ds     <- decodeSpec spec
  dfa    <- compileDecodedLexer ds
  vg     <- compileDecodedGrammar ds dfa
  let opts = MkLarkOptions dial isComp Nothing
               (tokNameLookup ds.toks) (ruleNameLookup ds.ruleNames)
               gluing mMaxBytes
  let rxFn : Fin ds.nTok -> Rx = \i => (index i ds.toks).rx
  case emitLarkFin opts vg dfa rxFn of
    Left probs =>
      case findTooLarge probs of
        Just (actual, lim) => Left (ErrLarkTooLarge (cast actual) (cast lim))
        Nothing =>
          let fmtTok : TokId ds.nTok -> String = \t => tokNameLookup ds.toks (finOf t)
              msg = joinStrWith "; " (map (renderLarkProblem fmtTok (ruleNameLookup ds.ruleNames)) probs)
          in Left (ErrLark msg)
    Right cert =>
      let tm = larkTapeMap cert
          g  = larkGuarantees cert
          st = larkStats cert
      in Right (MkLarkBundle
           (larkGrammarText cert)
           (sha256ToHex (larkGrammarHash cert))
           (certifiedExact g)
           g.lexEquiv
           g.syntaxEquiv
           g.tapeBijection
           (cast st.bytes)
           (cast st.rules)
           (cast st.terminals)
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
lexCompiled : (compiled : Packed) -> (input : Packed) -> Either KernelErr (List Bits32)
lexCompiled compiled input = do
  let tgcBase = cursor compiled
  hdr <- readTgcHeader tgcBase
  let inBase = cursor input
  let initCap : Nat = cast (max 32 (prim__shr_Int (remaining inBase) 2))
  runST $ \_ => do
    tokVec <- newSTVec initCap
    res <- lexTgcToSTVec tgcBase hdr inBase tokVec
    case res of
      Left err => pure (Left err)
      Right _  => do
        toks <- toListSTVec tokVec
        pure (Right (flattenLexTriples toks [<]))

export
parseCompiled : (compiled : Packed) -> (input : Packed) -> Either KernelErr ParsedEvents
parseCompiled compiled input = do
  let tgcBase = cursor compiled
  hdr <- readTgcHeader tgcBase
  let inBase  = cursor input
  let textLen = remaining inBase
  let initCap : Nat = cast (max 32 (prim__shr_Int textLen 2))
  if hdr.isDeterministic
    then do
      dh <- readTgcDetHdr tgcBase hdr
      runST $ \_ => do
        tokVec <- newSTVec initCap
        lr <- lexTgcToSTVec tgcBase hdr inBase tokVec
        case lr of
          Left err       => pure (Left err)
          Right tokCount => runDetTgcST tgcBase hdr dh tokVec tokCount textLen
    else do
      synCur <- case seek hdr.offSyntax tgcBase of
                  Left e  => Left (wireErr e)
                  Right c => Right c
      tbl <- decodeGllSection hdr.nTok hdr.usesLayout synCur
      toks <- runST $ \_ => do
                tokVec <- newSTVec initCap
                lr <- lexTgcToSTVec tgcBase hdr inBase tokVec
                case lr of
                  Left err => pure (Left err)
                  Right _  => Right <$> toListSTVec tokVec
      let (tokCount, tokMap) = pIndexToks 0 toks IMEmpty
      let (ok, ctx) = runPureGll True True tbl tokMap tokCount textLen
      if not ok
        then Left (buildPureParseError tgcBase hdr tbl tokMap tokCount textLen ctx.pcLayoutErr)
        else do
          quads <- walkPureSppfQuads ctx
          Right (MkParsedEvents hdt1FlagUnambiguous quads)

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
                    (_, c1)  <- mapLeft tapeErrMap (readU32 c)
                    (_, c2)  <- mapLeft tapeErrMap (readU32 c1)
                    (sb, c3) <- mapLeft tapeErrMap (readU32 c2)
                    (eb, c4) <- mapLeft tapeErrMap (readU32 c3)
                    Right (sb, eb, c4)
              in case rec of
                   Left e => Left (Left e)
                   Right (sb, eb, cNext) =>
                     if sb > eb || eb > txtLen
                       then Left (Left (ErrTape "HDT1 event span out of bounds"))
                       else Right (i + 1, cNext)
