-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Certified single-pass symbolic Lark grammar emitter for OpenAI (`openai-lark`)
||| and Hadal (`hadal-lark`) constrained decoding.
|||
||| Certifies and witnesses three properties before minting an unforgeable
||| `CertifiedLark nTok`:
|||   1. Lexical equivalence: refuses shadowed parse tokens (`ShadowedConflict`),
|||      emits exact `& ~(...)` priority subtractions in topological order, checks
|||      every reachable token adjacency `(t1, t2)` against `CompiledDfa.canMerge`,
|||      and either inserts exact mandatory separators (`ws_req`) when universal
|||      skip separators exist or fails closed with `LexicalMergeConflict`.
|||   2. Syntactic equivalence: emits every reachable specialized `FlatRuleState`
|||      via demand-driven symbolic lowering (zero un-enqueued rule references,
|||      zero dropped branches), with optional brace projection
|||      `{ item (";" item)* }` for layout-sensitive grammars or fail-closed
|||      `LayoutNotProjected`, and fail-closed `UnrepresentableSelect` for `Select`.
|||   3. Hadal `HDT1` tape bijection: builds an aligned `LarkTapeMap` alongside
|||      a pure total FIPS 180-4 SHA-256 digest (`Sha256Digest`) over the exact
|||      UTF-8 bytes of the formatted Lark grammar.
module Typecomb.Lark.Emit

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.String
import Data.Vect
import Decidable.Equality
import Typecomb.Compile.Analyze
import Typecomb.Compile.Graph
import Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Syn
import Typecomb.Hadal.Tape
import Typecomb.Lark.RegexEmit
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx

%default total

--------------------------------------------------------------------------------
-- Public Dialects, Options, TapeMap, Guarantees & Unforgeable Witness
--------------------------------------------------------------------------------

||| Supported constrained-decoding Lark target dialects (hard cutover: only
||| upstream OpenAI `llguidance` Lark and `hadal` Lark).
public export
data LarkDialect
  = OpenAiLark
  | HadalLark

public export
dialectName : LarkDialect -> String
dialectName OpenAiLark = "openai-lark"
dialectName HadalLark  = "hadal-lark"

public export
Eq LarkDialect where
  OpenAiLark == OpenAiLark = True
  OpenAiLark == HadalLark  = False
  HadalLark  == OpenAiLark = False
  HadalLark  == HadalLark  = True

public export
Ord LarkDialect where
  compare OpenAiLark OpenAiLark = EQ
  compare OpenAiLark HadalLark  = LT
  compare HadalLark  OpenAiLark = GT
  compare HadalLark  HadalLark  = EQ

public export
DecEq LarkDialect where
  decEq OpenAiLark OpenAiLark = Yes Refl
  decEq HadalLark  HadalLark  = Yes Refl
  decEq OpenAiLark HadalLark  = No (\case Refl impossible)
  decEq HadalLark  OpenAiLark = No (\case Refl impossible)

public export
Show LarkDialect where
  show = dialectName

public export
Finite LarkDialect where
  card = 2
  toFin OpenAiLark = FZ
  toFin HadalLark  = FS FZ
  fromFin FZ       = OpenAiLark
  fromFin (FS FZ)  = HadalLark
  toFrom FZ        = Refl
  toFrom (FS FZ)   = Refl
  fromTo OpenAiLark = Refl
  fromTo HadalLark  = Refl

||| Lexical gluing certification strategy for Lark emission.
public export
data GluingStrategy
  = GluingStrict
  | GluingAllowUnsafe

public export
Eq GluingStrategy where
  GluingStrict      == GluingStrict      = True
  GluingStrict      == GluingAllowUnsafe = False
  GluingAllowUnsafe == GluingStrict      = False
  GluingAllowUnsafe == GluingAllowUnsafe = True

public export
Ord GluingStrategy where
  compare GluingStrict      GluingStrict      = EQ
  compare GluingStrict      GluingAllowUnsafe = LT
  compare GluingAllowUnsafe GluingStrict      = GT
  compare GluingAllowUnsafe GluingAllowUnsafe = EQ

public export
DecEq GluingStrategy where
  decEq GluingStrict      GluingStrict      = Yes Refl
  decEq GluingAllowUnsafe GluingAllowUnsafe = Yes Refl
  decEq GluingStrict      GluingAllowUnsafe = No (\case Refl impossible)
  decEq GluingAllowUnsafe GluingStrict      = No (\case Refl impossible)

public export
Show GluingStrategy where
  show GluingStrict      = "strict"
  show GluingAllowUnsafe = "allow-unsafe"

public export
Finite GluingStrategy where
  card = 2
  toFin GluingStrict      = FZ
  toFin GluingAllowUnsafe = FS FZ
  fromFin FZ              = GluingStrict
  fromFin (FS FZ)         = GluingAllowUnsafe
  toFrom FZ               = Refl
  toFrom (FS FZ)          = Refl
  fromTo GluingStrict     = Refl
  fromTo GluingAllowUnsafe = Refl

||| Emission configuration for `emitLark` / `emitLarkFin`.
public export
record LarkOptions (nTok : Nat) where
  constructor MkLarkOptions
  dialect               : LarkDialect
  compact               : Bool
  projectLayoutToBraces : Maybe (TokId nTok, TokId nTok, TokId nTok)
  tokenNames            : Fin nTok -> String
  ruleNames             : Nat -> String
  gluingStrategy        : GluingStrategy
  maxBytes              : Maybe Nat

||| Default readable options with synthesized numeric names, strict layout
||| rejection, strict gluing certification, and no byte-size cap.
public export
defaultLarkOptions : {nTok : Nat} -> LarkDialect -> LarkOptions nTok
defaultLarkOptions d =
  MkLarkOptions
    d
    False
    Nothing
    (\i => "tok_" ++ show (finToNat i))
    (\r => "rule_" ++ show r)
    GluingStrict
    Nothing

||| Exact bijection table aligning emitted Lark rules, branches, and terminals
||| with original grammar rule/branch indices and `TokId`s for Hadal `HDT1`
||| derivation-tape evaluation.
public export
record LarkTapeMap where
  constructor MkLarkTapeMap
  ||| Emitted Lark rules in emission order (`index = larkRuleIdx`): `(larkRuleName, origRule)`.
  ruleIdOfName : List (String, Nat)
  ||| Branch bijection entries `(larkRuleIdx, larkBranchIdx, origRule, origBranch)`.
  branchMap    : List (Nat, Nat, Nat, Nat)
  ||| Emitted Lark terminals in emission order (`index = larkTermIdx`): `(larkTermName, tokIdNat)`.
  tokIdOfName  : List (String, Nat)

public export
Eq LarkTapeMap where
  a == b =
    a.ruleIdOfName == b.ruleIdOfName &&
    a.branchMap == b.branchMap &&
    a.tokIdOfName == b.tokIdOfName

public export
Show LarkTapeMap where
  show tm =
    "MkLarkTapeMap { rules = " ++ show (length tm.ruleIdOfName) ++
    ", branches = " ++ show (length tm.branchMap) ++
    ", terminals = " ++ show (length tm.tokIdOfName) ++ " }"

lookupStrNat : String -> List (String, Nat) -> Maybe Nat
lookupStrNat _ [] = Nothing
lookupStrNat key ((k, v) :: rest) = if k == key then Just v else lookupStrNat key rest

lookupBranchGo : Nat -> Nat -> List (Nat, Nat, Nat, Nat) -> Maybe (Nat, Nat)
lookupBranchGo _ _ [] = Nothing
lookupBranchGo rIdx bIdx ((lr, lb, origR, origB) :: rest) =
  if lr == rIdx && lb == bIdx then Just (origR, origB) else lookupBranchGo rIdx bIdx rest

lookupListIdx : Nat -> List (String, Nat) -> Maybe Nat
lookupListIdx _ [] = Nothing
lookupListIdx Z ((_, v) :: _) = Just v
lookupListIdx (S k) (_ :: rest) = lookupListIdx k rest

||| Look up the original grammar rule ID for an emitted Lark rule name.
public export
lookupRuleId : LarkTapeMap -> String -> Maybe Nat
lookupRuleId tm name = lookupStrNat name tm.ruleIdOfName

||| Look up the `TokId` (as `Nat`) for an emitted Lark terminal name.
public export
lookupTokId : LarkTapeMap -> String -> Maybe Nat
lookupTokId tm name = lookupStrNat name tm.tokIdOfName

||| Look up `(origRule, origBranch)` for a Hadal `TapeReduce(larkRuleIdx, larkBranchIdx)` event.
public export
lookupBranch : LarkTapeMap -> (larkRuleIdx : Nat) -> (larkBranchIdx : Nat) -> Maybe (Nat, Nat)
lookupBranch tm rIdx bIdx = lookupBranchGo rIdx bIdx tm.branchMap

||| Look up the `TokId` (as `Nat`) for a Hadal `TapeTok(larkTermIdx, ...)` event.
public export
lookupTokByIndex : LarkTapeMap -> (larkTermIdx : Nat) -> Maybe Nat
lookupTokByIndex tm idx = lookupListIdx idx tm.tokIdOfName

||| Static certification flags witnessed by a `CertifiedLark`.
public export
record LarkGuarantees where
  constructor MkLarkGuarantees
  lexEquiv        : Bool
  syntaxEquiv     : Bool
  tapeBijection   : Bool
  layoutProjected : Bool

public export
Eq LarkGuarantees where
  a == b =
    a.lexEquiv == b.lexEquiv &&
    a.syntaxEquiv == b.syntaxEquiv &&
    a.tapeBijection == b.tapeBijection &&
    a.layoutProjected == b.layoutProjected

public export
Show LarkGuarantees where
  show g =
    "MkLarkGuarantees { lexEquiv = " ++ show g.lexEquiv ++
    ", syntaxEquiv = " ++ show g.syntaxEquiv ++
    ", tapeBijection = " ++ show g.tapeBijection ++
    ", layoutProjected = " ++ show g.layoutProjected ++ " }"

||| True iff lexical equivalence, syntactic equivalence, and Hadal HDT1 tape
||| bijection are all statically certified (`GluingStrict`).
public export
certifiedExact : LarkGuarantees -> Bool
certifiedExact g = g.lexEquiv && g.syntaxEquiv && g.tapeBijection

||| Size and structure metrics for an emitted `CertifiedLark` grammar.
public export
record LarkStats where
  constructor MkLarkStats
  bytes     : Nat
  rules     : Nat
  terminals : Nat

public export
Eq LarkStats where
  a == b =
    a.bytes == b.bytes &&
    a.rules == b.rules &&
    a.terminals == b.terminals

public export
Show LarkStats where
  show s =
    "MkLarkStats { bytes = " ++ show s.bytes ++
    ", rules = " ++ show s.rules ++
    ", terminals = " ++ show s.terminals ++ " }"

||| Unforgeable certified Lark grammar artifact.
||| Constructor is strictly module-private; the only way to obtain a
||| `CertifiedLark` is via `emitLark` or `emitLarkFin`, which statically verify
||| lexical equivalence (under `GluingStrict`), syntactic equivalence, layout
||| handling, size bounds, and SHA-256 / `LarkTapeMap` alignment.
export
data CertifiedLark : (nTok : Nat) -> Type where
  MkCertifiedLark :
    (dialect    : LarkDialect) ->
    (grammar    : String) ->
    (hash       : Sha256Digest) ->
    (tapeMap    : LarkTapeMap) ->
    (guarantees : LarkGuarantees) ->
    (stats      : LarkStats) ->
    CertifiedLark nTok

export
larkDialect : CertifiedLark nTok -> LarkDialect
larkDialect (MkCertifiedLark d _ _ _ _ _) = d

export
larkGrammarText : CertifiedLark nTok -> String
larkGrammarText (MkCertifiedLark _ g _ _ _ _) = g

export
larkGrammarHash : CertifiedLark nTok -> Sha256Digest
larkGrammarHash (MkCertifiedLark _ _ h _ _ _) = h

export
larkTapeMap : CertifiedLark nTok -> LarkTapeMap
larkTapeMap (MkCertifiedLark _ _ _ tm _ _) = tm

export
larkGuarantees : CertifiedLark nTok -> LarkGuarantees
larkGuarantees (MkCertifiedLark _ _ _ _ g _) = g

export
larkStats : CertifiedLark nTok -> LarkStats
larkStats (MkCertifiedLark _ _ _ _ _ st) = st

--------------------------------------------------------------------------------
-- Pure Total FIPS 180-4 SHA-256 (Bit-Exact with `Typecomb.Hadal.Tape`)
--------------------------------------------------------------------------------

record ShaState where
  constructor MkShaState
  h0 : Bits32
  h1 : Bits32
  h2 : Bits32
  h3 : Bits32
  h4 : Bits32
  h5 : Bits32
  h6 : Bits32
  h7 : Bits32

record ShaWindow where
  constructor MkShaWindow
  w00 : Bits32
  w01 : Bits32
  w02 : Bits32
  w03 : Bits32
  w04 : Bits32
  w05 : Bits32
  w06 : Bits32
  w07 : Bits32
  w08 : Bits32
  w09 : Bits32
  w10 : Bits32
  w11 : Bits32
  w12 : Bits32
  w13 : Bits32
  w14 : Bits32
  w15 : Bits32

rotr32 : Bits32 -> Bits32 -> Bits32
rotr32 x n = prim__or_Bits32 (prim__shr_Bits32 x n) (prim__shl_Bits32 x (32 - n))

not32 : Bits32 -> Bits32
not32 x = prim__xor_Bits32 x 0xffffffff

sig0 : Bits32 -> Bits32
sig0 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 7) (rotr32 x 18)) (prim__shr_Bits32 x 3)

sig1 : Bits32 -> Bits32
sig1 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 17) (rotr32 x 19)) (prim__shr_Bits32 x 10)

capSig0 : Bits32 -> Bits32
capSig0 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 2) (rotr32 x 13)) (rotr32 x 22)

capSig1 : Bits32 -> Bits32
capSig1 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 6) (rotr32 x 11)) (rotr32 x 25)

shaCh : Bits32 -> Bits32 -> Bits32 -> Bits32
shaCh x y z = prim__xor_Bits32 (prim__and_Bits32 x y) (prim__and_Bits32 (not32 x) z)

shaMaj : Bits32 -> Bits32 -> Bits32 -> Bits32
shaMaj x y z =
  prim__xor_Bits32
    (prim__xor_Bits32 (prim__and_Bits32 x y) (prim__and_Bits32 x z))
    (prim__and_Bits32 y z)

-- Compute exact fractional 32-bit root constants mathematically via integer
-- binary search directly from the first 64 primes.
fracSqrt32 : Integer -> Bits32
fracSqrt32 p =
  -- floor(sqrt(p) * 2^32) mod 2^32 = floor(sqrt(p * 2^64)) mod 2^32
  let scaled : Integer = p * 18446744073709551616
      root = isqrtInt 40 scaled 0 34359738368
  in cast (root `mod` 4294967296)
  where
    isqrtInt : Nat -> Integer -> Integer -> Integer -> Integer
    isqrtInt Z _ lo _ = lo
    isqrtInt (S k) target lo hi =
      if lo >= hi then lo
      else
        let mid = (lo + hi + 1) `div` 2
        in if mid * mid <= target
             then isqrtInt k target mid hi
             else isqrtInt k target lo (mid - 1)

fracCbrt32 : Integer -> Bits32
fracCbrt32 p =
  -- floor(cbrt(p) * 2^32) mod 2^32 = floor(cbrt(p * 2^96)) mod 2^32
  let scaled : Integer = p * 79228162514264337593543950336
      root = icbrtInt 40 scaled 0 34359738368
  in cast (root `mod` 4294967296)
  where
    icbrtInt : Nat -> Integer -> Integer -> Integer -> Integer
    icbrtInt Z _ lo _ = lo
    icbrtInt (S k) target lo hi =
      if lo >= hi then lo
      else
        let mid = (lo + hi + 1) `div` 2
        in if mid * mid * mid <= target
             then icbrtInt k target mid hi
             else icbrtInt k target lo (mid - 1)

first64Primes : List Integer
first64Primes =
  [   2,   3,   5,   7,  11,  13,  17,  19
  ,  23,  29,  31,  37,  41,  43,  47,  53
  ,  59,  61,  67,  71,  73,  79,  83,  89
  ,  97, 101, 103, 107, 109, 113, 127, 131
  , 137, 139, 149, 151, 157, 163, 167, 173
  , 179, 181, 191, 193, 197, 199, 211, 223
  , 227, 229, 233, 239, 241, 251, 257, 263
  , 269, 271, 277, 281, 283, 293, 307, 311
  ]

sha256Init : ShaState
sha256Init =
  MkShaState
    (fracSqrt32 2) (fracSqrt32 3) (fracSqrt32 5) (fracSqrt32 7)
    (fracSqrt32 11) (fracSqrt32 13) (fracSqrt32 17) (fracSqrt32 19)

sha256RoundConsts : List Bits32
sha256RoundConsts = map fracCbrt32 first64Primes

sha256Rounds : List Bits32 -> ShaWindow -> ShaState -> ShaState
sha256Rounds [] _ st = st
sha256Rounds (k :: ks) win st =
  let w = win.w00
      t1 = st.h7 + capSig1 st.h4 + shaCh st.h4 st.h5 st.h6 + k + w
      t2 = capSig0 st.h0 + shaMaj st.h0 st.h1 st.h2
      st' = MkShaState (t1 + t2) st.h0 st.h1 st.h2 (st.h3 + t1) st.h4 st.h5 st.h6
      wNext = sig1 win.w14 + win.w09 + sig0 win.w01 + win.w00
      win' = MkShaWindow
               win.w01 win.w02 win.w03 win.w04
               win.w05 win.w06 win.w07 win.w08
               win.w09 win.w10 win.w11 win.w12
               win.w13 win.w14 win.w15 wNext
  in sha256Rounds ks win' st'

compressBlock : List Bits32 -> ShaState -> ShaWindow -> ShaState
compressBlock ks st win =
  let res = sha256Rounds ks win st
  in MkShaState
       (st.h0 + res.h0) (st.h1 + res.h1) (st.h2 + res.h2) (st.h3 + res.h3)
       (st.h4 + res.h4) (st.h5 + res.h5) (st.h6 + res.h6) (st.h7 + res.h7)

packBe32 : Bits8 -> Bits8 -> Bits8 -> Bits8 -> Bits32
packBe32 b0 b1 b2 b3 =
  prim__shl_Bits32 (cast b0) 24
  .|. prim__shl_Bits32 (cast b1) 16
  .|. prim__shl_Bits32 (cast b2) 8
  .|. cast b3

peelWord32 : List Bits8 -> (Bits32, List Bits8)
peelWord32 (b0 :: b1 :: b2 :: b3 :: rest) = (packBe32 b0 b1 b2 b3, rest)
peelWord32 (b0 :: b1 :: b2 :: [])         = (packBe32 b0 b1 b2 0, [])
peelWord32 (b0 :: b1 :: [])               = (packBe32 b0 b1 0 0, [])
peelWord32 (b0 :: [])                     = (packBe32 b0 0 0 0, [])
peelWord32 []                             = (0, [])

compressBlocksGo : List Bits32 -> Nat -> ShaState -> List Bits8 -> ShaState
compressBlocksGo _ Z st _ = st
compressBlocksGo _ _ st [] = st
compressBlocksGo ks (S fuel) st bs =
  let (w00, r01) = peelWord32 bs
      (w01, r02) = peelWord32 r01
      (w02, r03) = peelWord32 r02
      (w03, r04) = peelWord32 r03
      (w04, r05) = peelWord32 r04
      (w05, r06) = peelWord32 r05
      (w06, r07) = peelWord32 r06
      (w07, r08) = peelWord32 r07
      (w08, r09) = peelWord32 r08
      (w09, r10) = peelWord32 r09
      (w10, r11) = peelWord32 r10
      (w11, r12) = peelWord32 r11
      (w12, r13) = peelWord32 r12
      (w13, r14) = peelWord32 r13
      (w14, r15) = peelWord32 r14
      (w15, rem) = peelWord32 r15
      win = MkShaWindow w00 w01 w02 w03 w04 w05 w06 w07
                        w08 w09 w10 w11 w12 w13 w14 w15
  in compressBlocksGo ks fuel (compressBlock ks st win) rem

padSha256Bytes : List Bits8 -> (Nat, List Bits8)
padSha256Bytes raw =
  let byteLen = length raw
      bitLen : Bits64 = cast byteLen * 8
      rem = modNatNZ (S byteLen) 64 ItIsSucc
      zeroCount = if rem <= 56 then minus 56 rem else minus 120 rem
      lenBytes : List Bits8 =
        [ cast (prim__shr_Bits64 bitLen 56 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 48 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 40 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 32 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 24 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 16 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 8  .&. 0xff)
        , cast (bitLen .&. 0xff)
        ]
      padded = raw ++ (0x80 :: Data.List.replicate zeroCount (the Bits8 0)) ++ lenBytes
      nBlocks = S (divNatNZ (S (byteLen + zeroCount + 8)) 64 ItIsSucc)
  in (nBlocks, padded)

packBePairToLe64 : Bits32 -> Bits32 -> Bits64
packBePairToLe64 hi lo =
  let b0 : Bits64 = cast (prim__shr_Bits32 hi 24 .&. 0xff)
      b1 : Bits64 = cast (prim__shr_Bits32 hi 16 .&. 0xff)
      b2 : Bits64 = cast (prim__shr_Bits32 hi 8  .&. 0xff)
      b3 : Bits64 = cast (hi .&. 0xff)
      b4 : Bits64 = cast (prim__shr_Bits32 lo 24 .&. 0xff)
      b5 : Bits64 = cast (prim__shr_Bits32 lo 16 .&. 0xff)
      b6 : Bits64 = cast (prim__shr_Bits32 lo 8  .&. 0xff)
      b7 : Bits64 = cast (lo .&. 0xff)
  in b0
     .|. prim__shl_Bits64 b1 8
     .|. prim__shl_Bits64 b2 16
     .|. prim__shl_Bits64 b3 24
     .|. prim__shl_Bits64 b4 32
     .|. prim__shl_Bits64 b5 40
     .|. prim__shl_Bits64 b6 48
     .|. prim__shl_Bits64 b7 56

||| Pure total FIPS 180-4 SHA-256 over raw bytes, returning `Sha256Digest` in
||| exact `HDT1` 32-byte header layout (four little-endian `Bits64` words).
public export
sha256Bytes : List Bits8 -> Sha256Digest
sha256Bytes raw =
  let (nBlocks, padded) = padSha256Bytes raw
      finalSt = compressBlocksGo sha256RoundConsts nBlocks sha256Init padded
  in MkSha256
       (packBePairToLe64 finalSt.h0 finalSt.h1)
       (packBePairToLe64 finalSt.h2 finalSt.h3)
       (packBePairToLe64 finalSt.h4 finalSt.h5)
       (packBePairToLe64 finalSt.h6 finalSt.h7)

||| Pure total FIPS 180-4 SHA-256 over the exact UTF-8 byte sequence of `s`.
public export
sha256String : String -> Sha256Digest
sha256String s = sha256Bytes (encodeStringUtf8 s)

--------------------------------------------------------------------------------
-- Boolean `RxAnd`/`RxNot` DFA-to-Regex State Elimination Fallback
--------------------------------------------------------------------------------

record RawDfaBuild where
  constructor MkRawDfaBuild
  nextId : Nat
  seen   : List (Rx, Nat)
  states : SnocList (Nat, Bool, List (ByteSet, Nat))
  queue  : List (Nat, Rx)

lookupRxId : Rx -> List (Rx, Nat) -> Maybe Nat
lookupRxId _ [] = Nothing
lookupRxId r ((k, idx) :: rest) = if r == k then Just idx else lookupRxId r rest

stepDfaClasses : List (ByteSet, Bits8) -> Rx -> RawDfaBuild ->
                 SnocList (ByteSet, Nat) -> (List (ByteSet, Nat), RawDfaBuild)
stepDfaClasses [] _ st acc = (acc <>> [], st)
stepDfaClasses ((bs, rep) :: rest) curRx st acc =
  let dr = deriv rep curRx
  in if isDefinitelyEmpty dr
       then stepDfaClasses rest curRx st acc
       else case lookupRxId dr st.seen of
              Just tid =>
                stepDfaClasses rest curRx st (acc :< (bs, tid))
              Nothing =>
                let tid = st.nextId
                    st' = MkRawDfaBuild (S tid) ((dr, tid) :: st.seen) st.states (st.queue ++ [(tid, dr)])
                in stepDfaClasses rest curRx st' (acc :< (bs, tid))

buildRawDfaLoop : Nat -> List (ByteSet, Bits8) -> RawDfaBuild -> Maybe RawDfaBuild
buildRawDfaLoop Z _ st = case st.queue of
  [] => Just st
  (_ :: _) => Nothing
buildRawDfaLoop (S fuel) clsPairs st =
  case st.queue of
    [] => Just st
    ((sid, curRx) :: qRest) =>
      let st0 = MkRawDfaBuild st.nextId st.seen st.states qRest
          (edges, st1) = stepDfaClasses clsPairs curRx st0 [<]
          st2 = MkRawDfaBuild st1.nextId st1.seen (st1.states :< (sid, nullable curRx, edges)) st1.queue
      in buildRawDfaLoop fuel clsPairs st2

natElem : Nat -> List Nat -> Bool
natElem _ [] = False
natElem x (y :: ys) = if x == y then True else natElem x ys

natInsertUnique : Nat -> List Nat -> List Nat
natInsertUnique x xs = if natElem x xs then xs else x :: xs

collectLiveRev : List (Nat, Bool, List (ByteSet, Nat)) -> List Nat -> List Nat
collectLiveRev [] live = live
collectLiveRev ((sid, _, edges) :: rest) live =
  let hits = any (\(_, dst) => natElem dst live) edges
      live' = if hits then natInsertUnique sid live else live
  in collectLiveRev rest live'

fixpointCoReach : Nat -> List (Nat, Bool, List (ByteSet, Nat)) -> List Nat -> List Nat
fixpointCoReach Z _ live = live
fixpointCoReach (S fuel) sts live =
  let nextLive = collectLiveRev sts live
  in if length nextLive == length live then live else fixpointCoReach fuel sts nextLive

-- Sparse GNFA edge table: list of `(src, dst, Rx)` with unique `(src, dst)` pairs.
addGnfaEdge : Nat -> Nat -> Rx -> List (Nat, Nat, Rx) -> List (Nat, Nat, Rx)
addGnfaEdge src dst r edges =
  if isDefinitelyEmpty r then edges
  else go edges
  where
    go : List (Nat, Nat, Rx) -> List (Nat, Nat, Rx)
    go [] = [(src, dst, r)]
    go ((s, d, cur) :: rest) =
      if s == src && d == dst then (s, d, mkAlt cur r) :: rest
      else (s, d, cur) :: go rest

lookupGnfaEdge : Nat -> Nat -> List (Nat, Nat, Rx) -> Rx
lookupGnfaEdge _ _ [] = RxEmpty
lookupGnfaEdge src dst ((s, d, r) :: rest) =
  if s == src && d == dst then r else lookupGnfaEdge src dst rest

partitionNodeEdges : Nat -> List (Nat, Nat, Rx) ->
                     (Rx, List (Nat, Rx), List (Nat, Rx), List (Nat, Nat, Rx))
partitionNodeEdges k edges = go edges RxEmpty [<] [<] [<]
  where
    go : List (Nat, Nat, Rx) -> Rx -> SnocList (Nat, Rx) -> SnocList (Nat, Rx) ->
         SnocList (Nat, Nat, Rx) -> (Rx, List (Nat, Rx), List (Nat, Rx), List (Nat, Nat, Rx))
    go [] loopRx ins outs kept = (loopRx, ins <>> [], outs <>> [], kept <>> [])
    go ((s, d, r) :: rest) loopRx ins outs kept =
      if s == k && d == k then go rest (mkAlt loopRx r) ins outs kept
      else if d == k then go rest loopRx (ins :< (s, r)) outs kept
      else if s == k then go rest loopRx ins (outs :< (d, r)) kept
      else go rest loopRx ins outs (kept :< (s, d, r))

elimScore : Nat -> List (Nat, Nat, Rx) -> (Nat, Nat)
elimScore k edges = go edges 0 0 0
  where
    go : List (Nat, Nat, Rx) -> Nat -> Nat -> Nat -> (Nat, Nat)
    go [] hasLoop inD outD = (hasLoop, inD * outD)
    go ((s, d, _) :: rest) hasLoop inD outD =
      if s == k && d == k then go rest 1 inD outD
      else if d == k then go rest hasLoop (S inD) outD
      else if s == k then go rest hasLoop inD (S outD)
      else go rest hasLoop inD outD

scoreLt : (Nat, Nat) -> (Nat, Nat) -> Bool
scoreLt (l1, p1) (l2, p2) = l1 < l2 || (l1 == l2 && p1 < p2)

pickBestNode : List Nat -> List (Nat, Nat, Rx) -> Maybe (Nat, List Nat)
pickBestNode [] _ = Nothing
pickBestNode (x :: xs) edges =
  let (best, rest) = go x (elimScore x edges) xs [<]
  in Just (best, rest)
  where
    go : Nat -> (Nat, Nat) -> List Nat -> SnocList Nat -> (Nat, List Nat)
    go curBest _ [] acc = (curBest, acc <>> [])
    go curBest curSc (y :: ys) acc =
      let ySc = elimScore y edges
      in if scoreLt ySc curSc
           then go y ySc ys (acc :< curBest)
           else go curBest curSc ys (acc :< y)

utf8ContRangeBS : ByteSet
utf8ContRangeBS = rangeBS 0x80 0xbf

isContOnlyBS : ByteSet -> Bool
isContOnlyBS bs = not (isEmptyBS bs) && isEmptyBS (diffBS bs utf8ContRangeBS)

startsWithContRx : Rx -> Bool
startsWithContRx RxEmpty       = False
startsWithContRx RxEps         = False
startsWithContRx (RxBytes bs)  = isContOnlyBS bs
startsWithContRx (RxSeq a _)   = startsWithContRx a
startsWithContRx (RxAlt a b)   = startsWithContRx a || startsWithContRx b
startsWithContRx (RxStar _)    = False
startsWithContRx (RxAnd _ _)   = False
startsWithContRx (RxNot _)     = False

distSeqUtf8 : Nat -> Rx -> Rx -> Rx
distSeqUtf8 Z a b = mkSeq a b
distSeqUtf8 (S fuel) (RxAlt a1 a2) b =
  if startsWithContRx b
    then mkAlt (distSeqUtf8 fuel a1 b) (distSeqUtf8 fuel a2 b)
    else mkSeq (RxAlt a1 a2) b
distSeqUtf8 (S fuel) a (RxAlt b1 b2) =
  if startsWithContRx (RxAlt b1 b2)
    then mkAlt (distSeqUtf8 fuel a b1) (distSeqUtf8 fuel a b2)
    else mkSeq a (RxAlt b1 b2)
distSeqUtf8 (S fuel) (RxSeq a1 a2) b =
  if startsWithContRx b
    then distSeqUtf8 fuel a1 (distSeqUtf8 fuel a2 b)
    else mkSeq (RxSeq a1 a2) b
distSeqUtf8 _ a b = mkSeq a b

applyCrossEdges : Rx -> List (Nat, Rx) -> List (Nat, Rx) ->
                  List (Nat, Nat, Rx) -> List (Nat, Nat, Rx)
applyCrossEdges _ [] _ acc = acc
applyCrossEdges loopStar ((src, inR) :: restIn) outs acc =
  let stepEdge : List (Nat, Nat, Rx) -> (Nat, Rx) -> List (Nat, Nat, Rx)
      stepEdge e (dst, outR) =
        let combined =
              case loopStar of
                RxEps       => distSeqUtf8 16 inR outR
                RxEmpty     => mkSeq inR (mkSeq loopStar outR)
                RxBytes _   => mkSeq inR (mkSeq loopStar outR)
                RxSeq _ _   => mkSeq inR (mkSeq loopStar outR)
                RxAlt _ _   => mkSeq inR (mkSeq loopStar outR)
                RxStar _    => mkSeq inR (mkSeq loopStar outR)
                RxAnd _ _   => mkSeq inR (mkSeq loopStar outR)
                RxNot _     => mkSeq inR (mkSeq loopStar outR)
        in addGnfaEdge src dst combined e
      acc1 = foldl stepEdge acc outs
  in applyCrossEdges loopStar restIn outs acc1

eliminateAllNodes : Nat -> List Nat -> List (Nat, Nat, Rx) -> List (Nat, Nat, Rx)
eliminateAllNodes Z _ edges = edges
eliminateAllNodes (S fuel) nodes edges =
  case pickBestNode nodes edges of
    Nothing => edges
    Just (k, restNodes) =>
      let (loopRx, ins, outs, kept) = partitionNodeEdges k edges
          loopStar = mkStar loopRx
          edges' = applyCrossEdges loopStar ins outs kept
      in eliminateAllNodes fuel restNodes edges'

seedGnfaEdges : Nat -> Nat -> List Nat -> List (Nat, Bool, List (ByteSet, Nat)) ->
                List (Nat, Nat, Rx)
seedGnfaEdges startNode acceptNode liveIds sts =
  let e0 = if natElem 0 liveIds then [(startNode, 0, RxEps)] else []
  in foldl (\acc, (sid, isAcc, edges) =>
              if not (natElem sid liveIds) then acc
              else
                let acc1 = if isAcc then addGnfaEdge sid acceptNode RxEps acc else acc
                in foldl (\e, (bs, dst) =>
                            if natElem dst liveIds
                              then addGnfaEdge sid dst (mkBytes bs) e
                              else e)
                         acc1 edges)
           e0 sts

||| Convert any `Rx` (including Boolean `RxAnd`/`RxNot`) into an equivalent pure
||| Boolean-free `Rx` via Brzozowski derivative DFA construction and Delgado-Morais
||| GNFA state elimination.
public export
eliminateBooleanRx : Rx -> Maybe Rx
eliminateBooleanRx r =
  let part = partitionRx [r]
      clsPairs = map (\bs => (bs, fromMaybe 0 (lowestByteBS bs))) part.classes
      initBuild = MkRawDfaBuild 1 [(r, 0)] [<] [(0, r)]
  in case buildRawDfaLoop 512 clsPairs initBuild of
       Nothing => Nothing
       Just done =>
         let sts = done.states <>> []
             accIds = mapMaybe (\(sid, isAcc, _) => if isAcc then Just sid else Nothing) sts
             liveIds = fixpointCoReach (S done.nextId) sts accIds
         in if not (natElem 0 liveIds)
              then Just RxEmpty
              else
                let startNode = done.nextId
                    acceptNode = S done.nextId
                    initEdges = seedGnfaEdges startNode acceptNode liveIds sts
                    finalEdges = eliminateAllNodes (S (length liveIds)) liveIds initEdges
                in Just (lookupGnfaEdge startNode acceptNode finalEdges)

||| Emit an `Rx` as an OpenAI / Hadal Lark literal or `/.../` regex, automatically
||| running DFA state-elimination fallback when `RegexEmit.emitLarkToken` encounters
||| Boolean `RxAnd` or `RxNot`.
public export
emitRxWithDfaFallback : Rx -> Either RegexEmitErr String
emitRxWithDfaFallback r =
  case emitLarkToken r of
    Right s => Right s
    Left ErrEmptyLanguage => Left ErrEmptyLanguage
    Left (ErrInvalidUtf8Bytes bs) => Left (ErrInvalidUtf8Bytes bs)
    Left ErrBooleanAnd =>
      case eliminateBooleanRx r of
        Nothing => Left ErrBooleanAnd
        Just pureRx => emitLarkToken pureRx
    Left ErrBooleanNot =>
      case eliminateBooleanRx r of
        Nothing => Left ErrBooleanNot
        Just pureRx => emitLarkToken pureRx

--------------------------------------------------------------------------------
-- Layout-to-Braces Projection (`Block`/`BlockAfter`/`NonEmptyBlock` -> `{...}`)
--------------------------------------------------------------------------------

symIsLayoutOp : FlatSym nTok nSt -> Bool
symIsLayoutOp (SymTok _)                    = False
symIsLayoutOp (SymCall _)                   = False
symIsLayoutOp (SymGuard _ _)                = False
symIsLayoutOp (SymControl Commit)           = False
symIsLayoutOp (SymControl (Layout _))       = True
symIsLayoutOp (SymControl (WithFlag _ _))   = False
symIsLayoutOp (SymControl (Label _))        = False
symIsLayoutOp (SymControl Hide)             = False
symIsLayoutOp (SymControl (EmitSide _))     = False

symIsCheckContinue : FlatSym nTok nSt -> Bool
symIsCheckContinue (SymTok _)                                = False
symIsCheckContinue (SymCall _)                               = False
symIsCheckContinue (SymGuard _ _)                            = False
symIsCheckContinue (SymControl Commit)                       = False
symIsCheckContinue (SymControl (Layout Block))               = False
symIsCheckContinue (SymControl (Layout BlockAfter))          = False
symIsCheckContinue (SymControl (Layout NonEmptyBlock))       = False
symIsCheckContinue (SymControl (Layout NonEmptyBlockAfter))  = False
symIsCheckContinue (SymControl (Layout CheckAtEnd))          = False
symIsCheckContinue (SymControl (Layout CheckContinue))       = True
symIsCheckContinue (SymControl (Layout MustContinue))        = False
symIsCheckContinue (SymControl (WithFlag _ _))               = False
symIsCheckContinue (SymControl (Label _))                    = False
symIsCheckContinue (SymControl Hide)                         = False
symIsCheckContinue (SymControl (EmitSide _))                 = False

grammarHasExplicitContinue : FlatGrammar nTok -> Bool
grammarHasExplicitContinue g =
  any (\st => any (\br => any symIsCheckContinue br.rhs) st.branches) g.states

grammarHasReachableLayout : (g : FlatGrammar nTok) -> BitMask g.nStates -> Bool
grammarHasReachableLayout g reachMask =
  g.usesLayout ||
  any (\s => member s reachMask &&
             ((index s g.states).usesLayout ||
              any (\br => any symIsLayoutOp br.rhs) (index s g.states).branches))
      (allFinsList g.nStates)

-- Raw untyped-state-count FlatSym for synthesizing layout helper states cleanly.
data ProjSym : (nTok : Nat) -> Type where
  PSymTok  : TokId nTok -> ProjSym nTok
  PSymCall : Nat -> ProjSym nTok

record ProjBranch (nTok : Nat) where
  constructor MkProjBranch
  branchIdx  : Nat
  origRule   : Nat
  origBranch : Nat
  rhs        : List (ProjSym nTok)
  precInfo   : Maybe (Nat, Assoc)

record ProjState (nTok : Nat) where
  constructor MkProjState
  stateIdx : Nat
  origRule : Nat
  branches : List (ProjBranch nTok)

record ProjBuild (nTok : Nat) where
  constructor MkProjBuild
  nextState : Nat
  extraSts  : SnocList (ProjState nTok)

allocProjState : Nat -> List (ProjBranch nTok) -> ProjBuild nTok -> (Nat, ProjBuild nTok)
allocProjState origR brs pb =
  let sid = pb.nextState
      st  = MkProjState sid origR brs
  in (sid, MkProjBuild (S sid) (pb.extraSts :< st))

-- Detect canonical `FoldMany` helper state (`R -> item ++ [R] | []`) to avoid
-- double-nullable `{ (item*) (";" (item*))* }` when projecting `block (many item)`.
extractFoldManyItem : FlatRuleState nTok nSt -> Maybe (List (FlatSym nTok nSt))
extractFoldManyItem st =
  let selfId = st.stateId
  in case st.branches of
       [b1, b2] =>
         case (b1.rhs, b2.rhs) of
           ([], r2) => stripTrailingSelf selfId r2
           (r1, []) => stripTrailingSelf selfId r1
           (_ :: _, _ :: _) => Nothing
       _ => Nothing
  where
    stripTrailingSelf : StateId nSt -> List (FlatSym nTok nSt) -> Maybe (List (FlatSym nTok nSt))
    stripTrailingSelf target syms =
      case reverse syms of
        [] => Nothing
        (SymTok _ :: _) => Nothing
        (SymGuard _ _ :: _) => Nothing
        (SymControl _ :: _) => Nothing
        (SymCall c :: revPrefix) =>
          if c == target && not (isNil revPrefix)
            then Just (reverse revPrefix)
            else Nothing

projectRhsLayout : {nTok : Nat} -> (fuel : Nat) -> (g : FlatGrammar nTok) -> Bool ->
                   (TokId nTok, TokId nTok, TokId nTok) ->
                   Nat -> List (FlatSym nTok g.nStates) -> ProjBuild nTok ->
                   (List (ProjSym nTok), ProjBuild nTok)
projectRhsLayout Z _ _ _ _ _ pb = ([], pb)
projectRhsLayout _ _ _ _ _ [] pb = ([], pb)
projectRhsLayout (S fuel) g hasCont braces@(lbrace, semi, rbrace) synOrig (sym :: rest) pb =
  case sym of
    SymTok t =>
      let (tailP, pb1) = projectRhsLayout fuel g hasCont braces synOrig rest pb
      in (PSymTok t :: tailP, pb1)
    SymCall s =>
      let (tailP, pb1) = projectRhsLayout fuel g hasCont braces synOrig rest pb
      in (PSymCall (finToNat (finOf s)) :: tailP, pb1)
    SymGuard _ _ =>
      projectRhsLayout fuel g hasCont braces synOrig rest pb
    SymControl op =>
      case op of
        Commit => projectRhsLayout fuel g hasCont braces synOrig rest pb
        WithFlag _ _ => projectRhsLayout fuel g hasCont braces synOrig rest pb
        Label _ => projectRhsLayout fuel g hasCont braces synOrig rest pb
        Hide => projectRhsLayout fuel g hasCont braces synOrig rest pb
        EmitSide _ => projectRhsLayout fuel g hasCont braces synOrig rest pb
        Layout lop =>
          case lop of
            CheckContinue =>
              let (tailP, pb1) = projectRhsLayout fuel g hasCont braces synOrig rest pb
              in if hasCont
                   then (PSymTok semi :: tailP, pb1)
                   else (tailP, pb1)
            CheckAtEnd => projectRhsLayout fuel g hasCont braces synOrig rest pb
            MustContinue => projectRhsLayout fuel g hasCont braces synOrig rest pb
            Block => emitBraceBlock True rest pb
            BlockAfter => emitBraceBlock True rest pb
            NonEmptyBlock => emitBraceBlock False rest pb
            NonEmptyBlockAfter => emitBraceBlock False rest pb
  where
    emitBraceBlock : Bool -> List (FlatSym nTok g.nStates) -> ProjBuild nTok ->
                     (List (ProjSym nTok), ProjBuild nTok)
    emitBraceBlock allowEmpty bodyRaw pb0 =
      if hasCont then
        let (bodyProj, pb1) = projectRhsLayout fuel g hasCont braces synOrig bodyRaw pb0
        in (PSymTok lbrace :: bodyProj ++ [PSymTok rbrace], pb1)
      else
        let effBodyRaw : List (FlatSym nTok g.nStates) =
              case bodyRaw of
                [SymCall cs] =>
                  case extractFoldManyItem (index (finOf cs) g.states) of
                    Just itemSyms => itemSyms
                    Nothing => bodyRaw
                [SymTok _] => bodyRaw
                [SymGuard _ _] => bodyRaw
                [SymControl _] => bodyRaw
                [] => bodyRaw
                (_ :: _ :: _) => bodyRaw
            (itemProj, pb1) = projectRhsLayout fuel g hasCont braces synOrig effBodyRaw pb0
        in case itemProj of
             [] => ([PSymTok lbrace, PSymTok rbrace], pb1)
             (_ :: _) =>
               -- Synthesize `tail -> semi item tail | ε`
               let tailId = pb1.nextState
                   tailBr0 = MkProjBranch 0 synOrig 0 (PSymTok semi :: itemProj ++ [PSymCall tailId]) Nothing
                   tailBr1 = MkProjBranch 1 synOrig 1 [] Nothing
                   (_, pb2) = allocProjState synOrig [tailBr0, tailBr1] pb1
               in if allowEmpty then
                    -- Synthesize `opt -> item tail | ε`
                    let optBr0 = MkProjBranch 0 synOrig 0 (itemProj ++ [PSymCall tailId]) Nothing
                        optBr1 = MkProjBranch 1 synOrig 1 [] Nothing
                        (optId, pb3) = allocProjState synOrig [optBr0, optBr1] pb2
                    in ([PSymTok lbrace, PSymCall optId, PSymTok rbrace], pb3)
                  else
                    ([PSymTok lbrace] ++ itemProj ++ [PSymCall tailId, PSymTok rbrace], pb2)

projectStateBranches : {nTok : Nat} -> (g : FlatGrammar nTok) -> Bool ->
                       (TokId nTok, TokId nTok, TokId nTok) -> Nat ->
                       List (FlatBranch nTok g.nStates) -> ProjBuild nTok ->
                       (List (ProjBranch nTok), ProjBuild nTok)
projectStateBranches _ _ _ _ [] pb = ([], pb)
projectStateBranches g hasCont braces synOrig (br :: rest) pb =
  let fuel = S (g.nStates + length br.rhs + 8)
      (rhsP, pb1) = projectRhsLayout fuel g hasCont braces synOrig br.rhs pb
      (restP, pb2) = projectStateBranches g hasCont braces synOrig rest pb1
  in (MkProjBranch br.branchIdx br.origRule br.origBranch rhsP br.precInfo :: restP, pb2)

projectAllStates : {nTok : Nat} -> (g : FlatGrammar nTok) -> Bool ->
                   (TokId nTok, TokId nTok, TokId nTok) -> Nat ->
                   List (Fin g.nStates) -> ProjBuild nTok ->
                   (List (ProjState nTok), ProjBuild nTok)
projectAllStates _ _ _ _ [] pb = ([], pb)
projectAllStates g hasCont braces synOrig (s :: ss) pb =
  let st = index s g.states
      (brsP, pb1) = projectStateBranches g hasCont braces synOrig st.branches pb
      (restP, pb2) = projectAllStates g hasCont braces synOrig ss pb1
  in (MkProjState (finToNat s) st.origRule brsP :: restP, pb2)

finBounded : (k : Nat) -> Nat -> Fin (S k)
finBounded k idx = case natToFin idx (S k) of
  Just f  => f
  Nothing => FZ

finalizeProjSym : (k : Nat) -> ProjSym nTok -> FlatSym nTok (S k)
finalizeProjSym _ (PSymTok t)  = SymTok t
finalizeProjSym k (PSymCall i) = SymCall (MkStateId (finBounded k i))

finalizeProjBranch : (k : Nat) -> ProjBranch nTok -> FlatBranch nTok (S k)
finalizeProjBranch k br =
  MkFlatBranch br.branchIdx br.origRule br.origBranch (map (finalizeProjSym k) br.rhs) br.precInfo False

finalizeProjState : (k : Nat) -> ProjState nTok -> FlatRuleState nTok (S k)
finalizeProjState k st =
  MkFlatRuleState (MkStateId (finBounded k st.stateIdx)) st.origRule
                  (map (finalizeProjBranch k) st.branches) False False

buildProjFlat : {nTok : Nat} -> (k : Nat) -> (origCnt : Nat) -> (entryIdx : Nat) ->
                (Fin nTok -> TokRole) -> Bool -> Vect (S k) (ProjState nTok) -> FlatGrammar nTok
buildProjFlat k origCnt entryIdx roleOf usesSel rawVec =
  let stVect = map (finalizeProjState k) rawVec
      entryId = MkStateId (finBounded k entryIdx)
      rawG = MkFlatGrammar (S k) origCnt entryId stVect roleOf False usesSel
  in populateBranchNullability rawG

projectLayoutGrammar : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                       (TokId nTok, TokId nTok, TokId nTok) -> FlatGrammar nTok
projectLayoutGrammar g braces =
  let hasCont = grammarHasExplicitContinue g
      synOrig = g.origRuleCount + g.nStates
      pb0 = MkProjBuild g.nStates [<]
      (baseSts, pbFinal) = projectAllStates g hasCont braces synOrig (allFinsList g.nStates) pb0
      allSts = baseSts ++ (pbFinal.extraSts <>> [])
  in case allSts of
       [] => g
       (s0 :: sRest) =>
         buildProjFlat (length sRest) g.origRuleCount (finToNat (finOf g.entryState))
                       g.roleOf g.usesSelect (s0 :: fromList sRest)

--------------------------------------------------------------------------------
-- Reachability, `LAST` & `hasNonEmpty` Fixpoints on `FlatGrammar`
--------------------------------------------------------------------------------

stateCallTargetsEmit : FlatRuleState nTok nSt -> List (Fin nSt)
stateCallTargetsEmit st = concatMap (\br => go br.rhs [<]) st.branches
  where
    go : List (FlatSym nTok nSt) -> SnocList (Fin nSt) -> List (Fin nSt)
    go [] acc = acc <>> []
    go (SymTok _ :: rs) acc = go rs acc
    go (SymCall s :: rs) acc = go rs (acc :< finOf s)
    go (SymGuard _ _ :: rs) acc = go rs acc
    go (SymControl _ :: rs) acc = go rs acc

-- Deterministic BFS ordering of reachable states starting from `entryState`.
bfsOrderReachable : {nSt : Nat} -> (Fin nSt -> List (Fin nSt)) -> Fin nSt -> List (Fin nSt)
bfsOrderReachable {nSt} adj entry =
  go (S nSt) [entry] (singleton entry) [<]
  where
    enqueueList : List (Fin nSt) -> BitMask nSt -> SnocList (Fin nSt) ->
                  (BitMask nSt, List (Fin nSt))
    enqueueList [] vis acc = (vis, acc <>> [])
    enqueueList (x :: xs) vis acc =
      if member x vis
        then enqueueList xs vis acc
        else enqueueList xs (union vis (singleton x)) (acc :< x)

    go : Nat -> List (Fin nSt) -> BitMask nSt -> SnocList (Fin nSt) -> List (Fin nSt)
    go Z _ _ done = done <>> []
    go (S fuel) [] _ done = done <>> []
    go (S fuel) wave vis done =
      let done' = foldl (:<) done wave
          nbrs  = concatMap adj wave
          (vis', nextWave) = enqueueList nbrs vis [<]
      in go fuel nextWave vis' done'

collectUsedParseToks : {nTok : Nat} -> (g : FlatGrammar nTok) -> List (Fin g.nStates) -> BitMask nTok
collectUsedParseToks g reachList =
  foldl (\acc, s =>
          foldl (\a1, br => walkRhs br.rhs a1) acc (index s g.states).branches)
        emptyMask reachList
  where
    walkRhs : List (FlatSym nTok g.nStates) -> BitMask nTok -> BitMask nTok
    walkRhs [] acc = acc
    walkRhs (SymTok t :: rs) acc = walkRhs rs (union acc (singleton (finOf t)))
    walkRhs (SymCall _ :: rs) acc = walkRhs rs acc
    walkRhs (SymGuard _ _ :: rs) acc = walkRhs rs acc
    walkRhs (SymControl _ :: rs) acc = walkRhs rs acc

walkLastRhs : {nTok, nSt : Nat} -> Vect nSt Bool -> Fin nSt ->
              List (FlatSym nTok nSt) ->
              (SnocList (Fin nSt, BitMask nTok), SnocList (Fin nSt, Fin nSt)) ->
              (SnocList (Fin nSt, BitMask nTok), SnocList (Fin nSt, Fin nSt))
walkLastRhs _ _ [] acc = acc
walkLastRhs nVec st (sym :: rest) (seeds, flows) =
  case sym of
    SymTok tok => (seeds :< (st, singleton (finOf tok)), flows)
    SymCall target =>
      let tFin = finOf target
          flows1 = flows :< (tFin, st)
      in if index tFin nVec
           then walkLastRhs nVec st rest (seeds, flows1)
           else (seeds, flows1)
    SymGuard _ _ => walkLastRhs nVec st rest (seeds, flows)
    SymControl _ => walkLastRhs nVec st rest (seeds, flows)

computeLastVecEmit : {nTok : Nat} -> (g : FlatGrammar nTok) -> Vect g.nStates Bool ->
                     Vect g.nStates (BitMask nTok)
computeLastVecEmit {nTok} g nVec =
  let (seeds, flows) =
        foldl (\a, st =>
                foldl (\a1, br => walkLastRhs nVec st (reverse br.rhs) a1)
                      a (index st g.states).branches)
              (the (SnocList (Fin g.nStates, BitMask nTok)) [<],
               the (SnocList (Fin g.nStates, Fin g.nStates)) [<])
              (allFinsList g.nStates)
  in fixpointBitSetsVect g.nStates nTok (seeds <>> []) (flows <>> [])

branchCanBeNonEmpty : Vect nSt Bool -> FlatBranch nTok nSt -> Bool
branchCanBeNonEmpty neVec br = go br.rhs
  where
    go : List (FlatSym nTok nSt) -> Bool
    go [] = False
    go (SymTok _ :: _) = True
    go (SymCall s :: rs) = index (finOf s) neVec || go rs
    go (SymGuard _ _ :: rs) = go rs
    go (SymControl _ :: rs) = go rs

computeHasNonEmpty : (g : FlatGrammar nTok) -> Vect g.nStates Bool
computeHasNonEmpty g = loop (S g.nStates) (replicate g.nStates False)
  where
    loop : Nat -> Vect g.nStates Bool -> Vect g.nStates Bool
    loop Z cur = cur
    loop (S fuel) cur =
      let next = map (\st => any (branchCanBeNonEmpty cur) st.branches) g.states
      in if next == cur then cur else loop fuel next

--------------------------------------------------------------------------------
-- Theorem 1: Static Lexical Equivalence Certification
--------------------------------------------------------------------------------

record LexCert (nTok : Nat) where
  constructor MkLexCert
  useIgnoreDirective : Bool
  explicitSepMode    : Bool
  emittedToks        : List (Fin nTok)
  subtractToks       : Vect nTok (BitMask nTok)
  allSkipToks        : List (Fin nTok)
  universalSepToks   : List (Fin nTok)
  leftSafeSkipToks   : List (Fin nTok)
  rightSafeSkipToks  : List (Fin nTok)
  gluingMat          : Vect nTok (BitMask nTok)

computeSubtractMatrix : {nTok : Nat} -> (d : CompiledDfa nTok) -> Vect nTok (BitMask nTok)
computeSubtractMatrix {nTok} d =
  foldl stepState (replicate nTok (emptyMask {n = nTok})) (allFinsList d.nStates)
  where
    stepState : Vect nTok (BitMask nTok) -> Fin d.nStates -> Vect nTok (BitMask nTok)
    stepState acc s =
      let winInt = index s d.acceptKind
      in if winInt < 0 then acc
         else case natToFin (cast (the Int (cast winInt))) nTok of
                Nothing => acc
                Just winFin =>
                  let losers = diff (index s d.acceptMask) (singleton winFin)
                  in foldSetBits (\m, loser => updateAt loser (\cur => union cur (singleton winFin)) m)
                                 acc losers

closeNeededToks : {nTok : Nat} -> Vect nTok (BitMask nTok) -> BitMask nTok -> BitMask nTok
closeNeededToks {nTok} subMat initMask = loop (S nTok) initMask
  where
    loop : Nat -> BitMask nTok -> BitMask nTok
    loop Z cur = cur
    loop (S fuel) cur =
      let next = foldSetBits (\acc, t => union acc (index t subMat)) cur cur
      in if next == cur then cur else loop fuel next

topoOrderEmittedToks : {nTok : Nat} -> Vect nTok (BitMask nTok) -> BitMask nTok -> List (Fin nTok)
topoOrderEmittedToks {nTok} subMat neededMask =
  -- `loser -> winner` edges so `tarjanScc` (sinks first) emits higher-priority
  -- winners BEFORE any lower-priority terminal that subtracts them.
  let adj : Fin nTok -> List (Fin nTok) =
        \t => if member t neededMask then toFins (intersect (index t subMat) neededMask) else []
      sccs = tarjanScc nTok adj
  in filter (\t => member t neededMask) (concat sccs)

certifyLexEquiv : {nTok : Nat} ->
                  GluingStrategy ->
                  (g : FlatGrammar nTok) ->
                  CompiledDfa nTok ->
                  Vect nTok (BitMask nTok) ->
                  BitMask nTok ->
                  Either (List (LarkProblem (TokId nTok) Nat)) (LexCert nTok)
certifyLexEquiv {nTok} strategy g dfa adjMat usedParseToks =
  let shadowedProbs : List (LarkProblem (TokId nTok) Nat) =
        mapMaybe (\(sh, by) =>
                   case g.roleOf sh of
                     Parse => Just (ShadowedConflict (MkTokId sh) (MkTokId by))
                     Skip  => Nothing)
                 dfa.shadowed
      shadowedMask : BitMask nTok = fromList (map fst dfa.shadowed)
      allSkips : List (Fin nTok) =
        filter (\t => case g.roleOf t of
                        Parse => False
                        Skip  => not (member t shadowedMask))
               (allFinsList nTok)
      subMat = computeSubtractMatrix dfa
      neededMask = closeNeededToks subMat (union usedParseToks (fromList allSkips))
      emittedToks = topoOrderEmittedToks subMat neededMask
      emptyGlue : Vect nTok (BitMask nTok) = replicate nTok (emptyMask {n = nTok})
  in case shadowedProbs of
       (_ :: _) => Left shadowedProbs
       [] =>
         case strategy of
           GluingAllowUnsafe =>
             -- Compact %ignore mode: bypasses gluing-class splitting; guarantees report lexEquiv=False.
             Right (MkLexCert (not (isNil allSkips)) False emittedToks subMat allSkips [] [] [] emptyGlue)
           GluingStrict =>
             let mergingPairs : List (Fin nTok, Fin nTok) =
                   concatMap (\t1 =>
                               case g.roleOf t1 of
                                 Skip => []
                                 Parse =>
                                   mapMaybe (\t2 =>
                                              case g.roleOf t2 of
                                                Skip => Nothing
                                                Parse =>
                                                  if tokensCanMerge dfa t1 t2
                                                    then Just (t1, t2)
                                                    else Nothing)
                                            (toFins (index t1 adjMat)))
                             (allFinsList nTok)
                 gluingMat : Vect nTok (BitMask nTok) =
                   foldl (\m, (t1, t2) => updateAt t1 (\cur => union cur (singleton t2)) m)
                         emptyGlue
                         mergingPairs
             in case mergingPairs of
                  [] =>
                    Right (MkLexCert (not (isNil allSkips)) False emittedToks subMat allSkips [] [] [] gluingMat)
                  (_ :: _) =>
                    -- Check Universal Separator Theorem over live skip tokens.
                    let leftSafe =
                          filter (\sk => all (\(t1, _) => not (tokensCanMerge dfa t1 sk)) mergingPairs) allSkips
                        rightSafe =
                          filter (\sk => all (\(_, t2) => not (tokensCanMerge dfa sk t2)) mergingPairs) allSkips
                        universal =
                          filter (\sk => all (\(t1, t2) => not (tokensCanMerge dfa t1 sk) &&
                                                           not (tokensCanMerge dfa sk t2)) mergingPairs) allSkips
                    in case universal of
                         (_ :: _) =>
                           Right (MkLexCert False True emittedToks subMat allSkips universal leftSafe rightSafe gluingMat)
                         [] =>
                           Left (map (\(t1, t2) => LexicalMergeConflict (MkTokId t1) (MkTokId t2)) mergingPairs)

--------------------------------------------------------------------------------
-- Pure Binary-Split Loop & Persistent AVL Map for O(N log N) Lowering/Dedup
--------------------------------------------------------------------------------

whilePureEmit : (bits : Nat) -> st -> (st -> Either res st) -> Either res st
whilePureEmit Z st step = step st
whilePureEmit (S b) st step =
  case whilePureEmit b st step of
    Left done => Left done
    Right st1 => whilePureEmit b st1 step

data EmitMap : Type -> Type where
  EMEmpty : EmitMap a
  EMNode  : (h : Int) -> (key : Int) -> (val : a) -> (left : EmitMap a) -> (right : EmitMap a) -> EmitMap a

emHeight : EmitMap a -> Int
emHeight EMEmpty = 0
emHeight (EMNode h _ _ _ _) = h

emMkNode : Int -> a -> EmitMap a -> EmitMap a -> EmitMap a
emMkNode k v l r =
  let hl = emHeight l
      hr = emHeight r
      h  = 1 + (if hl >= hr then hl else hr)
  in EMNode h k v l r

emRotRight : EmitMap a -> EmitMap a
emRotRight (EMNode _ k v (EMNode _ lk lv ll lr) r) =
  emMkNode lk lv ll (emMkNode k v lr r)
emRotRight t = t

emRotLeft : EmitMap a -> EmitMap a
emRotLeft (EMNode _ k v l (EMNode _ rk rv rl rr)) =
  emMkNode rk rv (emMkNode k v l rl) rr
emRotLeft t = t

emBalance : Int -> a -> EmitMap a -> EmitMap a -> EmitMap a
emBalance k v l r =
  let bf = emHeight l - emHeight r
  in if bf > 1
       then case l of
              EMNode _ lk lv ll lr =>
                if emHeight ll >= emHeight lr
                  then emRotRight (emMkNode k v l r)
                  else emRotRight (emMkNode k v (emRotLeft l) r)
              EMEmpty => emMkNode k v l r
       else if bf < -1
         then case r of
                EMNode _ rk rv rl rr =>
                  if emHeight rr >= emHeight rl
                    then emRotLeft (emMkNode k v l r)
                    else emRotLeft (emMkNode k v l (emRotRight r))
                EMEmpty => emMkNode k v l r
         else emMkNode k v l r

emLookup : Int -> EmitMap a -> Maybe a
emLookup _ EMEmpty = Nothing
emLookup target (EMNode _ k v l r) =
  if target < k then emLookup target l
  else if target > k then emLookup target r
  else Just v

emInsert : Int -> a -> EmitMap a -> EmitMap a
emInsert k v EMEmpty = EMNode 1 k v EMEmpty EMEmpty
emInsert k v (EMNode _ nk nv l r) =
  if k < nk then emBalance nk nv (emInsert k v l) r
  else if k > nk then emBalance nk nv l (emInsert k v r)
  else emMkNode k v l r

--------------------------------------------------------------------------------
-- Symbolic Lark Grammar IR (`SymExpr`, `LarkDoc`, Factoring & Exact Rule Dedup)
--------------------------------------------------------------------------------

data SymRuleKind
  = KindStart
  | KindWsOpt
  | KindWsReq
  | KindRule

Eq SymRuleKind where
  KindStart == other = case other of
    KindStart => True
    KindWsOpt => False
    KindWsReq => False
    KindRule  => False
  KindWsOpt == other = case other of
    KindWsOpt => True
    KindStart => False
    KindWsReq => False
    KindRule  => False
  KindWsReq == other = case other of
    KindWsReq => True
    KindStart => False
    KindWsOpt => False
    KindRule  => False
  KindRule == other = case other of
    KindRule  => True
    KindStart => False
    KindWsOpt => False
    KindWsReq => False

data SymExpr : (nTok : Nat) -> Type where
  SEmpty  : SymExpr nTok
  SRule   : Nat -> SymExpr nTok
  STerm   : Fin nTok -> SymExpr nTok
  SWsOpt  : SymExpr nTok
  SWsReq  : SymExpr nTok
  SSeq    : List (SymExpr nTok) -> SymExpr nTok
  SAlt    : List (SymExpr nTok) -> SymExpr nTok
  SStar   : SymExpr nTok -> SymExpr nTok
  SPlus   : SymExpr nTok -> SymExpr nTok
  SOpt    : SymExpr nTok -> SymExpr nTok

mutual
  eqSymList : List (SymExpr nTok) -> List (SymExpr nTok) -> Bool
  eqSymList [] [] = True
  eqSymList [] (_ :: _) = False
  eqSymList (_ :: _) [] = False
  eqSymList (x :: xs) (y :: ys) = eqSymExpr x y && eqSymList xs ys

  eqSymExpr : SymExpr nTok -> SymExpr nTok -> Bool
  eqSymExpr SEmpty other = case other of
    SEmpty    => True
    SRule _   => False
    STerm _   => False
    SWsOpt    => False
    SWsReq    => False
    SSeq _    => False
    SAlt _    => False
    SStar _   => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr (SRule a) other = case other of
    SRule b   => a == b
    SEmpty    => False
    STerm _   => False
    SWsOpt    => False
    SWsReq    => False
    SSeq _    => False
    SAlt _    => False
    SStar _   => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr (STerm a) other = case other of
    STerm b   => a == b
    SEmpty    => False
    SRule _   => False
    SWsOpt    => False
    SWsReq    => False
    SSeq _    => False
    SAlt _    => False
    SStar _   => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr SWsOpt other = case other of
    SWsOpt    => True
    SEmpty    => False
    SRule _   => False
    STerm _   => False
    SWsReq    => False
    SSeq _    => False
    SAlt _    => False
    SStar _   => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr SWsReq other = case other of
    SWsReq    => True
    SEmpty    => False
    SRule _   => False
    STerm _   => False
    SWsOpt    => False
    SSeq _    => False
    SAlt _    => False
    SStar _   => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr (SSeq a) other = case other of
    SSeq b    => eqSymList a b
    SEmpty    => False
    SRule _   => False
    STerm _   => False
    SWsOpt    => False
    SWsReq    => False
    SAlt _    => False
    SStar _   => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr (SAlt a) other = case other of
    SAlt b    => eqSymList a b
    SEmpty    => False
    SRule _   => False
    STerm _   => False
    SWsOpt    => False
    SWsReq    => False
    SSeq _    => False
    SStar _   => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr (SStar a) other = case other of
    SStar b   => eqSymExpr a b
    SEmpty    => False
    SRule _   => False
    STerm _   => False
    SWsOpt    => False
    SWsReq    => False
    SSeq _    => False
    SAlt _    => False
    SPlus _   => False
    SOpt _    => False
  eqSymExpr (SPlus a) other = case other of
    SPlus b   => eqSymExpr a b
    SEmpty    => False
    SRule _   => False
    STerm _   => False
    SWsOpt    => False
    SWsReq    => False
    SSeq _    => False
    SAlt _    => False
    SStar _   => False
    SOpt _    => False
  eqSymExpr (SOpt a) other = case other of
    SOpt b    => eqSymExpr a b
    SEmpty    => False
    SRule _   => False
    STerm _   => False
    SWsOpt    => False
    SWsReq    => False
    SSeq _    => False
    SAlt _    => False
    SStar _   => False
    SPlus _   => False

Eq (SymExpr nTok) where
  (==) = eqSymExpr

mutual
  pushFlatExpr : SymExpr nTok -> SnocList (SymExpr nTok) -> SnocList (SymExpr nTok)
  pushFlatExpr SEmpty acc = acc
  pushFlatExpr (SSeq sub) acc = pushFlatList sub acc
  pushFlatExpr x@(SRule _) acc = acc :< x
  pushFlatExpr x@(STerm _) acc = acc :< x
  pushFlatExpr x@SWsOpt acc = acc :< x
  pushFlatExpr x@SWsReq acc = acc :< x
  pushFlatExpr x@(SAlt _) acc = acc :< x
  pushFlatExpr x@(SStar _) acc = acc :< x
  pushFlatExpr x@(SPlus _) acc = acc :< x
  pushFlatExpr x@(SOpt _) acc = acc :< x

  pushFlatList : List (SymExpr nTok) -> SnocList (SymExpr nTok) -> SnocList (SymExpr nTok)
  pushFlatList [] acc = acc
  pushFlatList (x :: xs) acc = pushFlatList xs (pushFlatExpr x acc)

symSeq : List (SymExpr nTok) -> SymExpr nTok
symSeq parts =
  case pushFlatList parts [<] <>> [] of
    []  => SEmpty
    [x] => x
    xs  => SSeq xs

symAlt : List (SymExpr nTok) -> SymExpr nTok
symAlt []  = SEmpty
symAlt [x] = x
symAlt xs  = SAlt xs

asSeqList : SymExpr nTok -> List (SymExpr nTok)
asSeqList SEmpty      = []
asSeqList (SSeq xs)   = xs
asSeqList x@(SRule _) = [x]
asSeqList x@(STerm _) = [x]
asSeqList x@SWsOpt    = [x]
asSeqList x@SWsReq    = [x]
asSeqList x@(SAlt _)  = [x]
asSeqList x@(SStar _) = [x]
asSeqList x@(SPlus _) = [x]
asSeqList x@(SOpt _)  = [x]

dedupExprs : List (SymExpr nTok) -> SnocList (SymExpr nTok) -> List (SymExpr nTok)
dedupExprs [] acc = acc <>> []
dedupExprs (e :: es) acc =
  if any (\x => eqSymExpr x e) (acc <>> [])
    then dedupExprs es acc
    else dedupExprs es (acc :< e)

commonPrefixTwo : List (SymExpr nTok) -> List (SymExpr nTok) -> List (SymExpr nTok)
commonPrefixTwo [] _ = []
commonPrefixTwo _ [] = []
commonPrefixTwo (x :: xs) (y :: ys) =
  if eqSymExpr x y then x :: commonPrefixTwo xs ys else []

commonPrefixAll : List (List (SymExpr nTok)) -> List (SymExpr nTok)
commonPrefixAll [] = []
commonPrefixAll (x :: xs) = foldl commonPrefixTwo x xs

dropN : Nat -> List a -> List a
dropN Z xs = xs
dropN _ [] = []
dropN (S k) (_ :: xs) = dropN k xs

insertHeadGroup : SymExpr nTok -> List (SymExpr nTok) ->
                  List (SymExpr nTok, List (List (SymExpr nTok))) ->
                  List (SymExpr nTok, List (List (SymExpr nTok)))
insertHeadGroup hd tl [] = [(hd, [tl])]
insertHeadGroup hd tl ((k, tls) :: rest) =
  if eqSymExpr k hd
    then (k, tls ++ [tl]) :: rest
    else (k, tls) :: insertHeadGroup hd tl rest

groupByHead : List (List (SymExpr nTok)) ->
              List (SymExpr nTok, List (List (SymExpr nTok))) ->
              List (SymExpr nTok, List (List (SymExpr nTok)))
groupByHead [] acc = acc
groupByHead ([] :: rest) acc = groupByHead rest acc
groupByHead ((h :: tl) :: rest) acc = groupByHead rest (insertHeadGroup h tl acc)

factorSeqs : Nat -> List (List (SymExpr nTok)) -> SymExpr nTok
factorSeqs _ [] = SEmpty
factorSeqs _ [s] = symSeq s
factorSeqs Z seqs = symAlt (map symSeq seqs)
factorSeqs (S fuel) seqs =
  let pref = commonPrefixAll seqs
      prefLen = length pref
      rems = map (dropN prefLen) seqs
      revRems = map reverse rems
      revSuf = commonPrefixAll revRems
      sufLen = length revSuf
      suf = reverse revSuf
      mids = map (reverse . dropN sufLen) revRems
      hasEmpty = any isNil mids
      neMids = filter (not . isNil) mids
      groups = groupByHead neMids []
      groupExprs = map (\(hd, tls) =>
                          case tls of
                            [t] => symSeq (hd :: t)
                            _   => symSeq [hd, factorSeqs fuel tls])
                       groups
      -- Pull any common suffix that emerged after head-grouping (e.g. `T_MID (ws R1 | sp R2)`).
      (midExpr, postSuf) =
        case groupExprs of
          [] => (SEmpty, the (List (SymExpr nTok)) [])
          [g0] => (if hasEmpty then SOpt g0 else g0, [])
          (_ :: _ :: _) =>
            let gSeqs = map asSeqList groupExprs
                revGs = map reverse gSeqs
                revPS = commonPrefixAll revGs
                psLen = length revPS
            in if psLen == 0 then
                 (if hasEmpty then SOpt (symAlt groupExprs) else symAlt groupExprs, [])
               else
                 let ps = reverse revPS
                     trimmed = map (\r => symSeq (reverse (dropN psLen r))) revGs
                     trHasEmp = hasEmpty || any (\e => eqSymExpr e SEmpty) trimmed
                     trNe = filter (\e => not (eqSymExpr e SEmpty)) trimmed
                     core = case trNe of
                              [] => SEmpty
                              (_ :: _) => if trHasEmp then SOpt (symAlt trNe) else symAlt trNe
                 in (core, ps)
  in symSeq (pref ++ (midExpr :: postSuf) ++ suf)

||| Factor common prefix, common suffix, and leading groups across multiple
||| gluing-split expansions of a single `FlatBranch` into one compact `SymExpr`.
factorExprs : List (SymExpr nTok) -> SymExpr nTok
factorExprs raw =
  case dedupExprs raw [<] of
    []  => SEmpty
    [e] => e
    es  =>
      let seqs = map asSeqList es
          maxL = foldl (\m, s => max m (length s)) 0 seqs
      in factorSeqs (S (S maxL)) seqs

record SymBranch (nTok : Nat) where
  constructor MkSymBranch
  expr       : SymExpr nTok
  origTarget : Maybe (Nat, Nat) -- Just (origRule, origBranch) for real grammar branches

Eq (SymBranch nTok) where
  a == b = eqSymExpr a.expr b.expr && a.origTarget == b.origTarget

record SymRuleDef (nTok : Nat) where
  constructor MkSymRuleDef
  id           : Nat
  kind         : SymRuleKind
  origRule     : Nat
  stateSuffix  : Maybe Nat
  tagSuffix    : String
  branches     : List (SymBranch nTok)

mutual
  rewriteSymList : (Nat -> Nat) -> List (SymExpr nTok) -> List (SymExpr nTok)
  rewriteSymList _ [] = []
  rewriteSymList f (x :: xs) = rewriteSymExpr f x :: rewriteSymList f xs

  rewriteSymExpr : (Nat -> Nat) -> SymExpr nTok -> SymExpr nTok
  rewriteSymExpr _ SEmpty      = SEmpty
  rewriteSymExpr f (SRule rid) = SRule (f rid)
  rewriteSymExpr _ (STerm t)   = STerm t
  rewriteSymExpr _ SWsOpt      = SWsOpt
  rewriteSymExpr _ SWsReq      = SWsReq
  rewriteSymExpr f (SSeq xs)   = SSeq (rewriteSymList f xs)
  rewriteSymExpr f (SAlt xs)   = SAlt (rewriteSymList f xs)
  rewriteSymExpr f (SStar x)   = SStar (rewriteSymExpr f x)
  rewriteSymExpr f (SPlus x)   = SPlus (rewriteSymExpr f x)
  rewriteSymExpr f (SOpt x)    = SOpt (rewriteSymExpr f x)

hashStep : Int -> Int -> Int
hashStep h x = prim__and_Int (prim__xor_Int (h * 16777619) x) 0x7fffffff

mutual
  hashSymList : Int -> List (SymExpr nTok) -> Int
  hashSymList h [] = h
  hashSymList h (x :: xs) = hashSymList (hashSymExpr h x) xs

  hashSymExpr : Int -> SymExpr nTok -> Int
  hashSymExpr h SEmpty      = hashStep h 1
  hashSymExpr h (SRule rid) = hashStep (hashStep h 2) (cast rid)
  hashSymExpr h (STerm t)   = hashStep (hashStep h 3) (cast (finToNat t))
  hashSymExpr h SWsOpt      = hashStep h 4
  hashSymExpr h SWsReq      = hashStep h 5
  hashSymExpr h (SSeq xs)   = hashSymList (hashStep h 6) xs
  hashSymExpr h (SAlt xs)   = hashSymList (hashStep h 7) xs
  hashSymExpr h (SStar x)   = hashSymExpr (hashStep h 8) x
  hashSymExpr h (SPlus x)   = hashSymExpr (hashStep h 9) x
  hashSymExpr h (SOpt x)    = hashSymExpr (hashStep h 10) x

hashSymBranches : Int -> List (SymBranch nTok) -> Int
hashSymBranches h [] = h
hashSymBranches h (b :: bs) =
  let h1 = hashSymExpr (hashStep h 17) b.expr
      h2 = case b.origTarget of
             Nothing       => hashStep h1 19
             Just (r, br)  => hashStep (hashStep (hashStep h1 23) (cast r)) (cast br)
  in hashSymBranches h2 bs

data RulePartKey : (nTok : Nat) -> Type where
  RPKSpecial : Nat -> RulePartKey nTok
  RPKRule    : (oldCls : Nat) -> (origRule : Nat) -> (branches : List (SymBranch nTok)) -> RulePartKey nTok

Eq (RulePartKey nTok) where
  RPKSpecial a == other = case other of
    RPKSpecial b => a == b
    RPKRule _ _ _ => False
  RPKRule c1 r1 b1 == other = case other of
    RPKRule c2 r2 b2 => c1 == c2 && r1 == r2 && b1 == b2
    RPKSpecial _ => False

hashRulePartKey : RulePartKey nTok -> Int
hashRulePartKey (RPKSpecial rid) = hashStep 216613626 (cast rid)
hashRulePartKey (RPKRule c r brs) =
  hashSymBranches (hashStep (hashStep 5381 (cast c)) (cast r)) brs

lookupPartBucket : RulePartKey nTok -> List (RulePartKey nTok, Nat) -> Maybe Nat
lookupPartBucket _ [] = Nothing
lookupPartBucket k ((k0, cid) :: rest) = if k == k0 then Just cid else lookupPartBucket k rest

||| Exact Moore partition-refinement deduplication of bisimilar `KindRule`
||| definitions preserving `(origRule, origTarget)` on every branch and 100%
||| exact `LarkTapeMap` derivation bijection.
dedupSymRules : List (SymRuleDef nTok) -> List (SymRuleDef nTok)
dedupSymRules rules =
  let (initMap, initCnt) = initPartition rules EMEmpty 1
      finalClsMap = case whilePureEmit 14 (initMap, initCnt) refineStep of
                      Left m       => m
                      Right (m, _) => m
      canonByClass = buildCanonByClass rules finalClsMap EMEmpty
      remapId : Nat -> Nat = \rid =>
        case emLookup (cast rid) finalClsMap of
          Nothing => rid
          Just cid => fromMaybe rid (emLookup (cast cid) canonByClass)
  in mapMaybe (keepAndRewrite finalClsMap canonByClass remapId) rules
  where
    initPartition : List (SymRuleDef nTok) -> EmitMap Nat -> Nat -> (EmitMap Nat, Nat)
    initPartition [] mp nextC = (mp, nextC)
    initPartition (r :: rs) mp nextC =
      case r.kind of
        KindRule  => initPartition rs (emInsert (cast r.id) 0 mp) nextC
        KindStart => initPartition rs (emInsert (cast r.id) nextC mp) (S nextC)
        KindWsOpt => initPartition rs (emInsert (cast r.id) nextC mp) (S nextC)
        KindWsReq => initPartition rs (emInsert (cast r.id) nextC mp) (S nextC)

    assignClasses : EmitMap Nat ->
                    List (SymRuleDef nTok) ->
                    EmitMap (List (RulePartKey nTok, Nat)) ->
                    EmitMap Nat ->
                    Nat ->
                    (EmitMap Nat, Nat)
    assignClasses _ [] _ newMap nextC = (newMap, nextC)
    assignClasses oldMap (r :: rs) buckets newMap nextC =
      let oldCls = fromMaybe 0 (emLookup (cast r.id) oldMap)
          key : RulePartKey nTok =
            case r.kind of
              KindStart => RPKSpecial r.id
              KindWsOpt => RPKSpecial r.id
              KindWsReq => RPKSpecial r.id
              KindRule  =>
                let clsOf : Nat -> Nat = \rid => fromMaybe 0 (emLookup (cast rid) oldMap)
                    rewBrs = map (\b => MkSymBranch (rewriteSymExpr clsOf b.expr) b.origTarget) r.branches
                in RPKRule oldCls r.origRule rewBrs
          h = hashRulePartKey key
          bList = fromMaybe [] (emLookup h buckets)
      in case lookupPartBucket key bList of
           Just cid =>
             assignClasses oldMap rs buckets (emInsert (cast r.id) cid newMap) nextC
           Nothing =>
             let buckets1 = emInsert h ((key, nextC) :: bList) buckets
                 newMap1  = emInsert (cast r.id) nextC newMap
             in assignClasses oldMap rs buckets1 newMap1 (S nextC)

    refineStep : (EmitMap Nat, Nat) -> Either (EmitMap Nat) (EmitMap Nat, Nat)
    refineStep (oldMap, oldCnt) =
      let (newMap, newCnt) = assignClasses oldMap rules EMEmpty EMEmpty 0
      in if newCnt == oldCnt then Left newMap else Right (newMap, newCnt)

    buildCanonByClass : List (SymRuleDef nTok) -> EmitMap Nat -> EmitMap Nat -> EmitMap Nat
    buildCanonByClass [] _ acc = acc
    buildCanonByClass (r :: rs) clsMap acc =
      let cid = fromMaybe 0 (emLookup (cast r.id) clsMap)
      in case emLookup (cast cid) acc of
           Just _  => buildCanonByClass rs clsMap acc
           Nothing => buildCanonByClass rs clsMap (emInsert (cast cid) r.id acc)

    keepAndRewrite : EmitMap Nat -> EmitMap Nat -> (Nat -> Nat) ->
                     SymRuleDef nTok -> Maybe (SymRuleDef nTok)
    keepAndRewrite clsMap canonByClass remapId r =
      let cid = fromMaybe 0 (emLookup (cast r.id) clsMap)
          canonId = fromMaybe r.id (emLookup (cast cid) canonByClass)
      in if r.id /= canonId
           then Nothing
           else
             let brs1 = map (\b => MkSymBranch (rewriteSymExpr remapId b.expr) b.origTarget) r.branches
             in Just (MkSymRuleDef r.id r.kind r.origRule r.stateSuffix r.tagSuffix brs1)

record SymTermDef (nTok : Nat) where
  constructor MkSymTermDef
  tokId        : Fin nTok
  baseText     : String
  subtractToks : List (Fin nTok)

record LarkDoc (nTok : Nat) where
  constructor MkLarkDoc
  rules           : List (SymRuleDef nTok)
  terms           : List (SymTermDef nTok)
  ignoreToks      : List (Fin nTok)
  explicitSepMode : Bool

--------------------------------------------------------------------------------
-- Subset-Mask Gluing-Class Specialization Table (Exact when <= 7 Classes/Side)
--------------------------------------------------------------------------------

clsBit : Nat -> Bits8
clsBit c = prim__shl_Bits8 1 (cast c)

hasClsBit : Bits8 -> Nat -> Bool
hasClsBit m c = prim__and_Bits8 m (clsBit c) /= 0

maskAllows : Bits8 -> Nat -> Bool
maskAllows m c = m == 0 || hasClsBit m c

record GlueTable (nTok, nSt : Nat) where
  constructor MkGlueTable
  numLeft   : Nat
  numRight  : Nat
  leftCls   : Vect nTok Nat
  rightCls  : Vect nTok Nat
  clsGlues  : List (Nat, Nat)
  pairMask  : Vect nSt Bits64

findMaskClass : BitMask nTok -> List (BitMask nTok, Nat) -> Maybe Nat
findMaskClass _ [] = Nothing
findMaskClass m ((sig, cid) :: rest) = if m == sig then Just cid else findMaskClass m rest

buildSideClasses : {nTok : Nat} -> Vect nTok (BitMask nTok) ->
                   Maybe (Nat, Vect nTok Nat)
buildSideClasses {nTok} sigs = go (allFinsList nTok) 0 [] (replicate nTok 0)
  where
    go : List (Fin nTok) -> Nat -> List (BitMask nTok, Nat) -> Vect nTok Nat ->
         Maybe (Nat, Vect nTok Nat)
    go [] cnt _ clsV = Just (cnt, clsV)
    go (t :: ts) cnt table clsV =
      let sig = index t sigs
      in if isEmpty sig
           then go ts cnt table clsV
           else case findMaskClass sig table of
                  Just cid => go ts cnt table (replaceAt t cid clsV)
                  Nothing =>
                    let nextC = S cnt
                    in if nextC > 7 then Nothing
                       else go ts nextC ((sig, nextC) :: table) (replaceAt t nextC clsV)

transposeMasks : {nTok : Nat} -> Vect nTok (BitMask nTok) -> Vect nTok (BitMask nTok)
transposeMasks {nTok} mat =
  foldl (\cols, r =>
          foldSetBits (\cAcc, c => updateAt c (\cur => union cur (singleton r)) cAcc)
                      cols (index r mat))
        (replicate nTok (emptyMask {n = nTok}))
        (allFinsList nTok)

glueBit : Nat -> Nat -> Nat -> Bits64
glueBit lStride f l = prim__shl_Bits64 1 (cast (f * lStride + l))

glueMaskHas : Nat -> Bits64 -> Nat -> Nat -> Bool
glueMaskHas lStride m f l = prim__and_Bits64 m (glueBit lStride f l) /= 0

combinePairMasks : Nat -> Nat -> Bits64 -> Bits64 -> Bits64
combinePairMasks rStride lStride m1 m2 =
  if m1 == 0 || m2 == 0 then 0
  else
    let fList = filter (\f => any (\l => glueMaskHas lStride m1 f l) (natRange lStride)) (natRange rStride)
        lList = filter (\l => any (\f => glueMaskHas lStride m2 f l) (natRange rStride)) (natRange lStride)
    in foldl (\acc, f => foldl (\a1, l => prim__or_Bits64 a1 (glueBit lStride f l)) acc lList) 0 fList
  where
    natRange : Nat -> List Nat
    natRange Z = []
    natRange (S k) = go 0 (S k) [<]
      where
        go : Nat -> Nat -> SnocList Nat -> List Nat
        go _ Z acc = acc <>> []
        go i (S rem) acc = go (S i) rem (acc :< i)

buildGlueTable : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                 Vect g.nStates Bool ->
                 Vect nTok (BitMask nTok) ->
                 Maybe (GlueTable nTok g.nStates)
buildGlueTable {nTok} g nullVec gluingMat =
  case buildSideClasses gluingMat of
    Nothing => Nothing
    Just (nLeft, leftCls) =>
      case buildSideClasses (transposeMasks gluingMat) of
        Nothing => Nothing
        Just (nRight, rightCls) =>
          if nLeft == 0 || nRight == 0 then Nothing
          else
            let lStride = S nLeft
                rStride = S nRight
                clsGlues =
                  foldl (\acc, a =>
                          let cL = index a leftCls
                          in if cL == 0 then acc
                             else foldSetBits (\a1, b =>
                                                let pair = (cL, index b rightCls)
                                                in if elem pair a1 then a1 else pair :: a1)
                                              acc (index a gluingMat))
                        [] (allFinsList nTok)
                pmFinal = fixPairMask (S (g.nStates * 64)) lStride rStride leftCls rightCls (replicate g.nStates 0)
            in Just (MkGlueTable nLeft nRight leftCls rightCls clsGlues pmFinal)
  where
    stepRhs : Nat -> Nat -> Vect nTok Nat -> Vect nTok Nat -> Vect g.nStates Bits64 ->
              List (FlatSym nTok g.nStates) -> (Bool, Bits64) -> (Bool, Bits64)
    stepRhs _ _ _ _ _ [] acc = acc
    stepRhs lStride rStride leftCls rightCls pm (sym :: rest) (prefEmp, prefNe) =
      case sym of
        SymGuard _ _ => stepRhs lStride rStride leftCls rightCls pm rest (prefEmp, prefNe)
        SymControl _ => stepRhs lStride rStride leftCls rightCls pm rest (prefEmp, prefNe)
        SymTok tok =>
          let t = finOf tok
              itNe = glueBit lStride (index t rightCls) (index t leftCls)
              nextNe = (if prefEmp then itNe else 0) .|. combinePairMasks rStride lStride prefNe itNe
          in stepRhs lStride rStride leftCls rightCls pm rest (False, nextNe)
        SymCall tgt =>
          let s = finOf tgt
              itEmp = index s nullVec
              itNe = index s pm
              n1 = if itEmp then prefNe else 0
              n2 = if prefEmp then itNe else 0
              n3 = combinePairMasks rStride lStride prefNe itNe
              nextNe = n1 .|. n2 .|. n3
          in stepRhs lStride rStride leftCls rightCls pm rest (prefEmp && itEmp, nextNe)

    stepState : Nat -> Nat -> Vect nTok Nat -> Vect nTok Nat -> Vect g.nStates Bits64 ->
                FlatRuleState nTok g.nStates -> Bits64
    stepState lStride rStride leftCls rightCls pm st =
      foldl (\acc, br =>
              let (_, brMask) = stepRhs lStride rStride leftCls rightCls pm br.rhs (True, 0)
              in acc .|. brMask)
            (index (finOf st.stateId) pm) st.branches

    fixPairMask : Nat -> Nat -> Nat -> Vect nTok Nat -> Vect nTok Nat ->
                  Vect g.nStates Bits64 -> Vect g.nStates Bits64
    fixPairMask Z _ _ _ _ cur = cur
    fixPairMask (S fuel) lStride rStride leftCls rightCls cur =
      let next = map (stepState lStride rStride leftCls rightCls cur) g.states
      in if next == cur then cur else fixPairMask fuel lStride rStride leftCls rightCls next

--------------------------------------------------------------------------------
-- Theorem 2: Single-Pass Symbolic Grammar Lowering (Zero Un-Enqueued Refs)
--------------------------------------------------------------------------------

makeTermGroup : List (Fin nTok) -> SymExpr nTok
makeTermGroup ts = symAlt (map STerm ts)

buildWsReqExpr : {nTok : Nat} -> LexCert nTok -> SymExpr nTok
buildWsReqExpr cert =
  let uAtom = makeTermGroup cert.universalSepToks
  in if length cert.allSkipToks == length cert.universalSepToks then
       SPlus uAtom
     else
       let uMask = fromList cert.universalSepToks
           lOnly = filter (\t => not (member t uMask)) cert.leftSafeSkipToks
           rOnly = filter (\t => not (member t uMask)) cert.rightSafeSkipToks
       in if not (isNil lOnly) && isNil rOnly &&
             length cert.universalSepToks + length lOnly == length cert.allSkipToks then
            let lAtom = makeTermGroup lOnly
            in symSeq [SStar (symSeq [SOpt uAtom, SPlus lAtom]), uAtom]
          else if not (isNil rOnly) && isNil lOnly &&
                  length cert.universalSepToks + length rOnly == length cert.allSkipToks then
            let rAtom = makeTermGroup rOnly
            in symSeq [uAtom, SStar (symSeq [SPlus rAtom, SOpt uAtom])]
          else
            let leftAll  = makeTermGroup cert.leftSafeSkipToks
                rightAll = makeTermGroup cert.rightSafeSkipToks
                anyAll   = makeTermGroup cert.allSkipToks
            in symAlt [symSeq [leftAll, SStar anyAll, rightAll], uAtom]

-- Count how many reachable states share each `origRule` (for readable `__sN` suffixes).
countStatesPerOrig : List (FlatRuleState nTok nSt) -> List (Nat, Nat)
countStatesPerOrig = foldl addOne []
  where
    addOne : List (Nat, Nat) -> FlatRuleState nTok nSt -> List (Nat, Nat)
    addOne [] st = [(st.origRule, 1)]
    addOne ((r, c) :: rest) st =
      if r == st.origRule then (r, S c) :: rest else (r, c) :: addOne rest st

origRuleHasMultiple : Nat -> List (Nat, Nat) -> Bool
origRuleHasMultiple _ [] = False
origRuleHasMultiple r ((k, c) :: rest) =
  if k == r then c > 1 else origRuleHasMultiple r rest

-- Simple `%ignore` / no-skip builder: exact 1-to-1 per reachable `FlatRuleState`.
buildSimpleSymRules : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                      List (Fin g.nStates) -> List (SymRuleDef nTok)
buildSimpleSymRules g reachOrder =
  let reachStates = map (\s => index s g.states) reachOrder
      origCounts  = countStatesPerOrig reachStates
      -- Rule 0 is `start`; reachable states get IDs `1 .. k`.
      stateToRuleId : List (Fin g.nStates, Nat) =
        zipIdx 1 reachOrder
      lookupSymId : Fin g.nStates -> Nat =
        \s => findFinNat s stateToRuleId
      entrySymId = lookupSymId (finOf g.entryState)
      startDef = MkSymRuleDef 0 KindStart (index (finOf g.entryState) g.states).origRule
                              Nothing "" [MkSymBranch (SRule entrySymId) Nothing]
      ruleDefs = map (buildOneState origCounts lookupSymId) stateToRuleId
  in startDef :: ruleDefs
  where
    zipIdx : Nat -> List (Fin g.nStates) -> List (Fin g.nStates, Nat)
    zipIdx _ [] = []
    zipIdx idx (s :: ss) = (s, idx) :: zipIdx (S idx) ss

    findFinNat : Fin g.nStates -> List (Fin g.nStates, Nat) -> Nat
    findFinNat _ [] = 0
    findFinNat s ((k, v) :: rest) = if s == k then v else findFinNat s rest

    lowerSimpleRhs : (Fin g.nStates -> Nat) -> List (FlatSym nTok g.nStates) -> SymExpr nTok
    lowerSimpleRhs lookupId syms = symSeq (go syms [<])
      where
        go : List (FlatSym nTok g.nStates) -> SnocList (SymExpr nTok) -> List (SymExpr nTok)
        go [] acc = acc <>> []
        go (SymTok t :: rs) acc = go rs (acc :< STerm (finOf t))
        go (SymCall s :: rs) acc = go rs (acc :< SRule (lookupId (finOf s)))
        go (SymGuard _ _ :: rs) acc = go rs acc
        go (SymControl _ :: rs) acc = go rs acc

    buildOneState : List (Nat, Nat) -> (Fin g.nStates -> Nat) ->
                    (Fin g.nStates, Nat) -> SymRuleDef nTok
    buildOneState origCounts lookupId (s, symId) =
      let st = index s g.states
          suf = if origRuleHasMultiple st.origRule origCounts then Just (finToNat s) else Nothing
          brs = map (\br => MkSymBranch (lowerSimpleRhs lookupId br.rhs)
                                        (Just (br.origRule, br.origBranch)))
                    st.branches
      in MkSymRuleDef symId KindRule st.origRule suf "" brs

-- Explicit-separator demand-driven BFS builder (exact subset-mask gluing classes).
-- `reqF == 0` / `reqL == 0` represent unconstrained first/last gluing classes;
-- non-zero bitmasks restrict to the exact subset of gluing classes required.
data SpecKey : (nSt : Nat) -> Type where
  SpecNE  : (st : Fin nSt) -> (reqF : Bits8) -> (reqL : Bits8) -> SpecKey nSt
  SpecEps : (st : Fin nSt) -> SpecKey nSt

Eq (SpecKey nSt) where
  SpecNE s1 f1 l1 == other = case other of
    SpecNE s2 f2 l2 => s1 == s2 && f1 == f2 && l1 == l2
    SpecEps _       => False
  SpecEps s1 == other = case other of
    SpecEps s2      => s1 == s2
    SpecNE _ _ _    => False

specKeyBucket : SpecKey nSt -> Int
specKeyBucket (SpecNE s _ _) = cast (finToNat s) * 2
specKeyBucket (SpecEps s)    = cast (finToNat s) * 2 + 1

data CleanSym : (nTok, nSt : Nat) -> Type where
  CTok  : Fin nTok -> CleanSym nTok nSt
  CCall : Fin nSt -> CleanSym nTok nSt

cleanBranchSyms : List (FlatSym nTok nSt) -> List (CleanSym nTok nSt)
cleanBranchSyms [] = []
cleanBranchSyms (SymTok t :: rs)     = CTok (finOf t) :: cleanBranchSyms rs
cleanBranchSyms (SymCall s :: rs)    = CCall (finOf s) :: cleanBranchSyms rs
cleanBranchSyms (SymGuard _ _ :: rs) = cleanBranchSyms rs
cleanBranchSyms (SymControl _ :: rs) = cleanBranchSyms rs

record SpecTable (nTok, nSt : Nat) where
  constructor MkSpecTable
  nextId       : Nat
  keyMap       : EmitMap (List (SpecKey nSt, Nat))
  pendingFront : List (Nat, SpecKey nSt)
  pendingBack  : SnocList (Nat, SpecKey nSt)
  defined      : SnocList (SymRuleDef nTok)

lookupSpecId : SpecKey nSt -> List (SpecKey nSt, Nat) -> Maybe Nat
lookupSpecId _ [] = Nothing
lookupSpecId k ((k0, sid) :: rest) = if k == k0 then Just sid else lookupSpecId k rest

internSpec : SpecKey nSt -> SpecTable nTok nSt -> (Nat, SpecTable nTok nSt)
internSpec key tbl =
  let bIdx = specKeyBucket key
      bucket = fromMaybe [] (emLookup bIdx tbl.keyMap)
  in case lookupSpecId key bucket of
       Just sid => (sid, tbl)
       Nothing =>
         let sid = tbl.nextId
             km1 = emInsert bIdx ((key, sid) :: bucket) tbl.keyMap
             tbl' = MkSpecTable (S sid) km1 tbl.pendingFront (tbl.pendingBack :< (sid, key)) tbl.defined
         in (sid, tbl')

popSpecPending : SpecTable nTok nSt -> Maybe ((Nat, SpecKey nSt), SpecTable nTok nSt)
popSpecPending tbl =
  case tbl.pendingFront of
    (x :: xs) =>
      Just (x, MkSpecTable tbl.nextId tbl.keyMap xs tbl.pendingBack tbl.defined)
    [] =>
      case tbl.pendingBack <>> [] of
        [] => Nothing
        (x :: xs) =>
          Just (x, MkSpecTable tbl.nextId tbl.keyMap xs [<] tbl.defined)

maskPairMatches : Nat -> Nat -> Bits64 -> Bits8 -> Bits8 -> Bool
maskPairMatches lStride rStride m reqF reqL =
  if m == 0 then False
  else if reqF == 0 && reqL == 0 then True
  else any (\f => maskAllows reqF f &&
                  any (\l => maskAllows reqL l && glueMaskHas lStride m f l) (natList lStride))
           (natList rStride)
  where
    natList : Nat -> List Nat
    natList Z = []
    natList (S k) = go 0 (S k) [<]
      where
        go : Nat -> Nat -> SnocList Nat -> List Nat
        go _ Z acc = acc <>> []
        go i (S rem) acc = go (S i) rem (acc :< i)

pairMasksGlue : {nTok : Nat} -> Vect nTok (BitMask nTok) -> BitMask nTok -> BitMask nTok -> Bool
pairMasksGlue gluingMat leftM rightM =
  any (\a => not (isDisjoint (index a gluingMat) rightM)) (toFins leftM)

symLastMask : {nTok : Nat} -> Vect nSt (BitMask nTok) -> CleanSym nTok nSt -> BitMask nTok
symLastMask _ (CTok t) = singleton t
symLastMask lastV (CCall s) = index s lastV

symFirstMask : {nTok : Nat} -> Vect nTok (BitMask nTok) -> Vect nSt (BitMask nTok) ->
               CleanSym nTok nSt -> BitMask nTok
symFirstMask _ _ (CTok t) = singleton t
symFirstMask _ firstV (CCall s) = index s firstV

record NonEmptySlot (nTok, nSt : Nat) where
  constructor MkSlot
  item       : CleanSym nTok nSt
  leadingEps : List (SymExpr nTok)

record SlotPlan (nTok, nSt : Nat) where
  constructor MkSlotPlan
  slots       : List (NonEmptySlot nTok nSt)
  trailingEps : List (SymExpr nTok)

buildExplicitSymRules : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                        List (Fin g.nStates) ->
                        Vect g.nStates Bool ->
                        Vect g.nStates Bool ->
                        Vect g.nStates (BitMask nTok) ->
                        Vect g.nStates (BitMask nTok) ->
                        LexCert nTok ->
                        List (SymRuleDef nTok)
buildExplicitSymRules {nTok} g reachOrder nullVec hasNE firstVec lastVec cert =
  let mGlue = buildGlueTable g nullVec cert.gluingMat
      lStride = case mGlue of
                  Nothing => 1
                  Just gt => S gt.numLeft
      rStride = case mGlue of
                  Nothing => 1
                  Just gt => S gt.numRight
      reachStates = map (\s => index s g.states) reachOrder
      origCounts  = countStatesPerOrig reachStates
      entryFin = finOf g.entryState
      entryNull = index entryFin nullVec
      entryNE   = index entryFin hasNE
      -- Seed start rule (id = 0) and enqueue initial entry spec(s).
      tbl0 : SpecTable nTok g.nStates = MkSpecTable 1 EMEmpty [] [<] [<]
      startPair : (List (SymBranch nTok), SpecTable nTok g.nStates)
      startPair =
        if entryNull && entryNE then
          let (neExpr, t1) = requestSpec mGlue lStride rStride entryFin 0 0 tbl0
              (epExpr, t2) = requestEps entryFin t1
          in (the (List (SymBranch nTok))
                [ MkSymBranch (symSeq [SWsOpt, neExpr, SWsOpt]) Nothing
                , MkSymBranch (symSeq [SWsOpt, epExpr]) Nothing
                ], t2)
        else if entryNull then
          let (epExpr, t1) = requestEps entryFin tbl0
          in (the (List (SymBranch nTok)) [MkSymBranch (symSeq [SWsOpt, epExpr]) Nothing], t1)
        else
          let (neExpr, t1) = requestSpec mGlue lStride rStride entryFin 0 0 tbl0
          in (the (List (SymBranch nTok)) [MkSymBranch (symSeq [SWsOpt, neExpr, SWsOpt]) Nothing], t1)
      startAlts = fst startPair
      tbl1      = snd startPair
      startDef = MkSymRuleDef 0 KindStart (index entryFin g.states).origRule Nothing "" startAlts
      tblFinal = case whilePureEmit 20 tbl1 (drainStep mGlue lStride rStride origCounts) of
                   Left done => done
                   Right cur => cur
      wsOptId = tblFinal.nextId
      wsReqId = S wsOptId
      wsOptDef = MkSymRuleDef wsOptId KindWsOpt g.origRuleCount Nothing ""
                   [MkSymBranch (SStar (makeTermGroup cert.allSkipToks)) Nothing]
      wsReqDef = MkSymRuleDef wsReqId KindWsReq (S g.origRuleCount) Nothing ""
                   [MkSymBranch (buildWsReqExpr cert) Nothing]
  in startDef :: (tblFinal.defined <>> [wsOptDef, wsReqDef])
  where
    isMixed : Fin g.nStates -> Bool
    isMixed s = index s nullVec && index s hasNE

    natListE : Nat -> List Nat
    natListE Z = []
    natListE (S k) = go 0 (S k) [<]
      where
        go : Nat -> Nat -> SnocList Nat -> List Nat
        go _ Z acc = acc <>> []
        go i (S rem) acc = go (S i) rem (acc :< i)

    isProdSpec : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                 Fin g.nStates -> Bits8 -> Bits8 -> Bool
    isProdSpec Nothing _ _ s _ _ = index s hasNE
    isProdSpec (Just gt) lSt rSt s mF mL = maskPairMatches lSt rSt (index s gt.pairMask) mF mL

    reachFirstMask : Nat -> Nat -> Bits64 -> Bits8 -> Bits8
    reachFirstMask lSt rSt m lMask =
      foldl (\acc, f =>
              if any (\l => maskAllows lMask l && glueMaskHas lSt m f l) (natListE lSt)
                then prim__or_Bits8 acc (clsBit f)
                else acc)
            0 (natListE rSt)

    reachLastMask : Nat -> Nat -> Bits64 -> Bits8 -> Bits8
    reachLastMask lSt rSt m fMask =
      foldl (\acc, l =>
              if any (\f => maskAllows fMask f && glueMaskHas lSt m f l) (natListE rSt)
                then prim__or_Bits8 acc (clsBit l)
                else acc)
            0 (natListE lSt)

    canonSpec : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                Fin g.nStates -> Bits8 -> Bits8 -> (Bits8, Bits8)
    canonSpec Nothing _ _ _ _ _ = (0, 0)
    canonSpec (Just gt) lSt rSt s f0 l0 =
      let m = index s gt.pairMask
          rF1 = reachFirstMask lSt rSt m l0
          eF1 = if f0 == 0 then rF1 else prim__and_Bits8 f0 rF1
          f1  = if eF1 == rF1 then 0 else eF1
          rL1 = reachLastMask lSt rSt m f1
          eL1 = if l0 == 0 then rL1 else prim__and_Bits8 l0 rL1
          l1  = if eL1 == rL1 then 0 else eL1
          rF2 = reachFirstMask lSt rSt m l1
          eF2 = if f1 == 0 then rF2 else prim__and_Bits8 f1 rF2
          f2  = if eF2 == rF2 then 0 else eF2
      in (f2, l1)

    requestEps : Fin g.nStates -> SpecTable nTok g.nStates -> (SymExpr nTok, SpecTable nTok g.nStates)
    requestEps s tbl =
      let (sid, tbl1) = internSpec (SpecEps s) tbl
      in (SRule sid, tbl1)

    requestSpec : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                  Fin g.nStates -> Bits8 -> Bits8 ->
                  SpecTable nTok g.nStates -> (SymExpr nTok, SpecTable nTok g.nStates)
    requestSpec mGlue lSt rSt s fIn lIn tbl =
      let (fC, lC) = canonSpec mGlue lSt rSt s fIn lIn
          (sid, tbl1) = internSpec (SpecNE s fC lC) tbl
      in (SRule sid, tbl1)

    renderItemSpec : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                     CleanSym nTok g.nStates -> Bits8 -> Bits8 ->
                     SpecTable nTok g.nStates -> (Maybe (SymExpr nTok), SpecTable nTok g.nStates)
    renderItemSpec mGlue lSt rSt (CTok t) mF mL tbl =
      case mGlue of
        Nothing => (Just (STerm t), tbl)
        Just gt =>
          let rc = index t gt.rightCls
              lc = index t gt.leftCls
          in if maskAllows mF rc && maskAllows mL lc
               then (Just (STerm t), tbl)
               else (Nothing, tbl)
    renderItemSpec mGlue lSt rSt (CCall s) mF mL tbl =
      if not (isProdSpec mGlue lSt rSt s mF mL)
        then (Nothing, tbl)
        else let (e, tbl1) = requestSpec mGlue lSt rSt s mF mL tbl
             in (Just e, tbl1)

    availClasses : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                   CleanSym nTok g.nStates -> Bool -> Bits8 -> List Nat
    availClasses Nothing _ _ _ _ _ = [0]
    availClasses (Just gt) lSt rSt (CTok t) wantLast fixedOther =
      let rc = index t gt.rightCls
          lc = index t gt.leftCls
      in if wantLast then
           if maskAllows fixedOther rc then [lc] else []
         else
           if maskAllows fixedOther lc then [rc] else []
    availClasses (Just gt) lSt rSt (CCall s) wantLast fixedOther =
      let m = index s gt.pairMask
      in if wantLast
           then filter (\li => maskPairMatches lSt rSt m fixedOther (clsBit li)) (natListE lSt)
           else filter (\fi => maskPairMatches lSt rSt m (clsBit fi) fixedOther) (natListE rSt)

    classPairGlues : GlueTable nTok g.nStates -> Nat -> Nat -> Bool
    classPairGlues gt cL cR = elem (cL, cR) gt.clsGlues

    -- Partition `availL` into disjoint `(lGroupMask, glueRMask, nonGlueRMask)`
    -- equivalence groups so classes with identical gluing behavior on `availR`
    -- share a single rule and at most two branches (`ws` vs `sp`).
    groupLeftByGlue : GlueTable nTok g.nStates -> List Nat -> List Nat -> List (Bits8, Bits8, Bits8)
    groupLeftByGlue gt availL availR = go availL []
      where
        addToGroup : Bits8 -> Bits8 -> Bits8 -> List (Bits8, Bits8, Bits8) -> List (Bits8, Bits8, Bits8)
        addToGroup lBit gM ngM [] = [(lBit, gM, ngM)]
        addToGroup lBit gM ngM ((lm, gm, ngm) :: rest) =
          if gm == gM && ngm == ngM
            then (prim__or_Bits8 lm lBit, gm, ngm) :: rest
            else (lm, gm, ngm) :: addToGroup lBit gM ngM rest

        go : List Nat -> List (Bits8, Bits8, Bits8) -> List (Bits8, Bits8, Bits8)
        go [] acc = acc
        go (cL :: ls) acc =
          let gM = foldl (\a, cR => if classPairGlues gt cL cR then prim__or_Bits8 a (clsBit cR) else a) 0 availR
              ngM = foldl (\a, cR => if not (classPairGlues gt cL cR) then prim__or_Bits8 a (clsBit cR) else a) 0 availR
          in go ls (addToGroup (clsBit cL) gM ngM acc)

    itemNullable : CleanSym nTok g.nStates -> Bool
    itemNullable (CTok _)  = False
    itemNullable (CCall s) = index s nullVec

    itemHasNE : CleanSym nTok g.nStates -> Bool
    itemHasNE (CTok _)  = True
    itemHasNE (CCall s) = index s hasNE

    -- Linear/quadratic conservative fallback (zero un-enqueued refs, zero dropped branches).
    expandConservative : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                         List (CleanSym nTok g.nStates) -> Bits8 -> Bits8 ->
                         SpecTable nTok g.nStates -> (List (SymExpr nTok), SpecTable nTok g.nStates)
    expandConservative mGlue lSt rSt items targetF targetL tbl0 =
      let n = length items
      in if n == 0 then ([], tbl0)
         else
           let indexed = zipNat 0 items
               firstNonNull = findFirstNonNull indexed n
               lastNonNull  = findLastNonNull indexed 0
               maxFirst     = if firstNonNull < n then firstNonNull else minus n 1
           in if targetL == 0
                then foldFirstOnly (S maxFirst) indexed 0 [<] tbl0
                else foldFirstLast (S maxFirst) indexed lastNonNull 0 [<] tbl0
      where
        zipNat : Nat -> List a -> List (Nat, a)
        zipNat _ [] = []
        zipNat i (x :: xs) = (i, x) :: zipNat (S i) xs

        findFirstNonNull : List (Nat, CleanSym nTok g.nStates) -> Nat -> Nat
        findFirstNonNull [] def = def
        findFirstNonNull ((i, it) :: rs) def =
          if not (itemNullable it) then i else findFirstNonNull rs def

        findLastNonNull : List (Nat, CleanSym nTok g.nStates) -> Nat -> Nat
        findLastNonNull [] cur = cur
        findLastNonNull ((i, it) :: rs) cur =
          if not (itemNullable it) then findLastNonNull rs i else findLastNonNull rs cur

        itemAt : Nat -> List (Nat, CleanSym nTok g.nStates) -> Maybe (CleanSym nTok g.nStates)
        itemAt _ [] = Nothing
        itemAt idx ((i, it) :: rs) = if i == idx then Just it else itemAt idx rs

        sepBefore : List (Nat, CleanSym nTok g.nStates) -> Nat -> Nat -> SymExpr nTok
        sepBefore indexed toIdx minLeftIdx =
          case itemAt toIdx indexed of
            Nothing => SWsOpt
            Just rIt =>
              let rFirst = symFirstMask cert.gluingMat firstVec rIt
                  lefts = reverse (filter (\(i, _) => i >= minLeftIdx && i < toIdx) indexed)
              in checkLefts lefts rFirst
          where
            checkLefts : List (Nat, CleanSym nTok g.nStates) -> BitMask nTok -> SymExpr nTok
            checkLefts [] _ = SWsOpt
            checkLefts ((_, lIt) :: ls) rFirst =
              let hits = itemHasNE lIt && pairMasksGlue cert.gluingMat (symLastMask lastVec lIt) rFirst
              in if hits then SWsReq
                 else if not (itemNullable lIt) then SWsOpt
                 else checkLefts ls rFirst

        epsRange : List (Nat, CleanSym nTok g.nStates) -> Nat -> Nat ->
                   SpecTable nTok g.nStates -> (List (SymExpr nTok), SpecTable nTok g.nStates)
        epsRange indexed lo hi tbl =
          let slice = filter (\(i, _) => i >= lo && i < hi) indexed
          in go slice [<] tbl
          where
            go : List (Nat, CleanSym nTok g.nStates) -> SnocList (SymExpr nTok) ->
                 SpecTable nTok g.nStates -> (List (SymExpr nTok), SpecTable nTok g.nStates)
            go [] acc t = (acc <>> [], t)
            go ((_, CTok _) :: rs) acc t = go rs acc t
            go ((_, CCall s) :: rs) acc t =
              let (e, t1) = requestEps s t
              in go rs (acc :< e) t1

        renderMiddleRange : List (Nat, CleanSym nTok g.nStates) -> Nat -> Nat -> Nat ->
                            SpecTable nTok g.nStates -> (Maybe (List (SymExpr nTok)), SpecTable nTok g.nStates)
        renderMiddleRange indexed minLeft lo hi tbl =
          let slice = filter (\(i, _) => i >= lo && i < hi) indexed
          in go slice [<] tbl
          where
            go : List (Nat, CleanSym nTok g.nStates) -> SnocList (SymExpr nTok) ->
                 SpecTable nTok g.nStates -> (Maybe (List (SymExpr nTok)), SpecTable nTok g.nStates)
            go [] acc t = (Just (acc <>> []), t)
            go ((idx, CTok tk) :: rs) acc t =
              let sep = sepBefore indexed idx minLeft
              in go rs (acc :< symSeq [sep, STerm tk]) t
            go ((idx, CCall s) :: rs) acc t =
              let cNull = index s nullVec
                  cNE   = index s hasNE
              in if not cNull then
                   if not cNE then (Nothing, t)
                   else
                     let sep = sepBefore indexed idx minLeft
                         (neE, t1) = requestSpec mGlue lSt rSt s 0 0 t
                     in go rs (acc :< symSeq [sep, neE]) t1
                 else if not cNE then
                   let (epE, t1) = requestEps s t
                   in go rs (acc :< epE) t1
                 else
                   let sep = sepBefore indexed idx minLeft
                       (neE, t1) = requestSpec mGlue lSt rSt s 0 0 t
                       (epE, t2) = requestEps s t1
                   in go rs (acc :< symAlt [symSeq [sep, neE], epE]) t2

        foldFirstOnly : Nat -> List (Nat, CleanSym nTok g.nStates) -> Nat ->
                        SnocList (SymExpr nTok) -> SpecTable nTok g.nStates ->
                        (List (SymExpr nTok), SpecTable nTok g.nStates)
        foldFirstOnly Z _ _ acc tbl = (acc <>> [], tbl)
        foldFirstOnly (S rem) indexed pos acc tbl =
          let (acc1, tbl1) =
                case itemAt pos indexed of
                  Nothing => (acc, tbl)
                  Just fIt =>
                    if not (itemHasNE fIt) then (acc, tbl)
                    else
                      let (mFirstE, t1) = renderItemSpec mGlue lSt rSt fIt targetF 0 tbl
                      in case mFirstE of
                           Nothing => (acc, t1)
                           Just firstE =>
                             let (preEps, t2) = epsRange indexed 0 pos t1
                                 (mMid, t3)   = renderMiddleRange indexed pos (S pos) (length indexed) t2
                             in case mMid of
                                  Nothing => (acc, t3)
                                  Just mids => (acc :< symSeq (preEps ++ (firstE :: mids)), t3)
          in foldFirstOnly rem indexed (S pos) acc1 tbl1

        foldLastLoop : Nat -> List (Nat, CleanSym nTok g.nStates) -> Nat -> CleanSym nTok g.nStates ->
                       Nat -> Nat -> SnocList (SymExpr nTok) -> SpecTable nTok g.nStates ->
                       (SnocList (SymExpr nTok), SpecTable nTok g.nStates)
        foldLastLoop Z _ _ _ _ _ acc tbl = (acc, tbl)
        foldLastLoop (S rem) indexed firstPos fIt len lastPos acc tbl =
          let (acc1, tbl1) =
                case itemAt lastPos indexed of
                  Nothing => (acc, tbl)
                  Just lIt =>
                    if not (itemHasNE lIt) then (acc, tbl)
                    else if firstPos == lastPos then
                      let (mSole, t1) = renderItemSpec mGlue lSt rSt fIt targetF targetL tbl
                      in case mSole of
                           Nothing => (acc, t1)
                           Just soleE =>
                             let (preEps, t2)  = epsRange indexed 0 firstPos t1
                                 (postEps, t3) = epsRange indexed (S firstPos) len t2
                             in (acc :< symSeq (preEps ++ (soleE :: postEps)), t3)
                    else
                      let (mFirstE, t1) = renderItemSpec mGlue lSt rSt fIt targetF 0 tbl
                          (mLastE, t2)  = renderItemSpec mGlue lSt rSt lIt 0 targetL t1
                      in case (mFirstE, mLastE) of
                           (Just firstE, Just lastE) =>
                             let (preEps, t3)  = epsRange indexed 0 firstPos t2
                                 (mMid, t4)    = renderMiddleRange indexed firstPos (S firstPos) lastPos t3
                                 (postEps, t5) = epsRange indexed (S lastPos) len t4
                             in case mMid of
                                  Nothing => (acc, t5)
                                  Just mids =>
                                    let sepLast = sepBefore indexed lastPos firstPos
                                    in (acc :< symSeq (preEps ++ (firstE :: mids) ++ (sepLast :: lastE :: postEps)), t5)
                           (Nothing, _) => (acc, t2)
                           (Just _, Nothing) => (acc, t2)
          in foldLastLoop rem indexed firstPos fIt len (S lastPos) acc1 tbl1

        foldFirstLast : Nat -> List (Nat, CleanSym nTok g.nStates) -> Nat -> Nat ->
                        SnocList (SymExpr nTok) -> SpecTable nTok g.nStates ->
                        (List (SymExpr nTok), SpecTable nTok g.nStates)
        foldFirstLast Z _ _ _ acc tbl = (acc <>> [], tbl)
        foldFirstLast (S rem) indexed lastNonNull firstPos acc tbl =
          let (acc1, tbl1) =
                case itemAt firstPos indexed of
                  Nothing => (acc, tbl)
                  Just fIt =>
                    if not (itemHasNE fIt) then (acc, tbl)
                    else
                      let len = length indexed
                          minLast = max lastNonNull firstPos
                      in foldLastLoop (minus len minLast) indexed firstPos fIt len minLast acc tbl
          in foldFirstLast rem indexed lastNonNull (S firstPos) acc1 tbl1

    -- Exact subset-mask slot expansion over gluing classes (capped at 48 alternatives -> fallback).
    expandSlotsExact : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                       SlotPlan nTok g.nStates -> Bits8 -> Bits8 ->
                       SpecTable nTok g.nStates -> (Maybe (List (SymExpr nTok)), SpecTable nTok g.nStates)
    expandSlotsExact mGlue lSt rSt plan targetF targetL tbl0 =
      case plan.slots of
        [] => (Just [], tbl0)
        [s0] =>
          let (mR, tbl1) = renderItemSpec mGlue lSt rSt s0.item targetF targetL tbl0
          in case mR of
               Nothing => (Just [], tbl1)
               Just r  => (Just [symSeq (s0.leadingEps ++ (r :: plan.trailingEps))], tbl1)
        (s0 :: sRest@(_ :: _)) =>
          case mGlue of
            Nothing => expandUnspecialized s0 sRest tbl0
            Just gt =>
              let (ok, outSnoc, tbl1) = dfsExact (S (length sRest)) gt s0 sRest targetF s0.leadingEps [<] tbl0
              in if ok then (Just (outSnoc <>> []), tbl1) else (Nothing, tbl1)
      where
        expandUnspecialized : NonEmptySlot nTok g.nStates -> List (NonEmptySlot nTok g.nStates) ->
                              SpecTable nTok g.nStates -> (Maybe (List (SymExpr nTok)), SpecTable nTok g.nStates)
        expandUnspecialized firstSlot restSlots tbl =
          let (mR0, t1) = renderItemSpec Nothing lSt rSt firstSlot.item 0 0 tbl
          in case mR0 of
               Nothing => (Just [], t1)
               Just r0 => go firstSlot.item restSlots (firstSlot.leadingEps ++ [r0]) t1
          where
            go : CleanSym nTok g.nStates -> List (NonEmptySlot nTok g.nStates) ->
                 List (SymExpr nTok) -> SpecTable nTok g.nStates ->
                 (Maybe (List (SymExpr nTok)), SpecTable nTok g.nStates)
            go _ [] parts t = (Just [symSeq (parts ++ plan.trailingEps)], t)
            go prevItem (cur :: more) parts t =
              let sep = if pairMasksGlue cert.gluingMat (symLastMask lastVec prevItem)
                                         (symFirstMask cert.gluingMat firstVec cur.item)
                          then SWsReq else SWsOpt
                  (mR, t1) = renderItemSpec Nothing lSt rSt cur.item 0 0 t
              in case mR of
                   Nothing => (Just [], t1)
                   Just r  => go cur.item more (parts ++ (sep :: cur.leadingEps) ++ [r]) t1

        dfsExact : Nat ->
                   GlueTable nTok g.nStates ->
                   NonEmptySlot nTok g.nStates ->
                   List (NonEmptySlot nTok g.nStates) ->
                   Bits8 ->
                   List (SymExpr nTok) ->
                   SnocList (SymExpr nTok) ->
                   SpecTable nTok g.nStates ->
                   (Bool, SnocList (SymExpr nTok), SpecTable nTok g.nStates)
        dfsExact Z _ _ _ _ _ out tbl = (False, out, tbl)
        dfsExact (S _) gt cur [] fixedF accParts out tbl =
          let (mR, t1) = renderItemSpec (Just gt) lSt rSt cur.item fixedF targetL tbl
          in case mR of
               Nothing => (True, out, t1)
               Just r  =>
                 let out1 = out :< symSeq (accParts ++ (r :: plan.trailingEps))
                 in if length out1 > 48 then (False, out1, t1) else (True, out1, t1)
        dfsExact (S fuel) gt cur (nxt :: afterNxt) fixedF accParts out tbl =
          let nextFixedL = case afterNxt of
                             []       => targetL
                             (_ :: _) => 0
              availL = availClasses (Just gt) lSt rSt cur.item True fixedF
              availR = availClasses (Just gt) lSt rSt nxt.item False nextFixedL
          in if isNil availL || isNil availR then (True, out, tbl)
             else
               let groups = groupLeftByGlue gt availL availR
               in case groups of
                    [] => (True, out, tbl)
                    [(_, gMask, ngMask)] =>
                      -- All reachable last-classes of `cur` share identical gluing against `nxt`:
                      -- zero left-splitting on `cur`!
                      emitGroup 0 gMask ngMask out tbl
                    (_ :: _ :: _) =>
                      loopGroups groups out tbl
          where
            emitGroup : Bits8 -> Bits8 -> Bits8 ->
                        SnocList (SymExpr nTok) -> SpecTable nTok g.nStates ->
                        (Bool, SnocList (SymExpr nTok), SpecTable nTok g.nStates)
            emitGroup reqL gMask ngMask o t =
              let (mR, t1) = renderItemSpec (Just gt) lSt rSt cur.item fixedF reqL t
              in case mR of
                   Nothing => (True, o, t1)
                   Just r  =>
                     if gMask == 0 then
                       dfsExact fuel gt nxt afterNxt 0 (accParts ++ (r :: SWsOpt :: nxt.leadingEps)) o t1
                     else if ngMask == 0 then
                       dfsExact fuel gt nxt afterNxt 0 (accParts ++ (r :: SWsReq :: nxt.leadingEps)) o t1
                     else
                       let (ok1, o1, t2) = dfsExact fuel gt nxt afterNxt ngMask (accParts ++ (r :: SWsOpt :: nxt.leadingEps)) o t1
                       in if not ok1 then (False, o1, t2)
                          else dfsExact fuel gt nxt afterNxt gMask (accParts ++ (r :: SWsReq :: nxt.leadingEps)) o1 t2

            loopGroups : List (Bits8, Bits8, Bits8) ->
                         SnocList (SymExpr nTok) -> SpecTable nTok g.nStates ->
                         (Bool, SnocList (SymExpr nTok), SpecTable nTok g.nStates)
            loopGroups [] o t = (True, o, t)
            loopGroups ((lGrp, gMask, ngMask) :: gs) o t =
              let (ok, o1, t1) = emitGroup lGrp gMask ngMask o t
              in if not ok then (False, o1, t1) else loopGroups gs o1 t1

    collectSlotPlans : List (CleanSym nTok g.nStates) ->
                       SnocList (NonEmptySlot nTok g.nStates) ->
                       SnocList (SymExpr nTok) ->
                       SpecTable nTok g.nStates ->
                       (List (SlotPlan nTok g.nStates), SpecTable nTok g.nStates)
    collectSlotPlans [] slots pendingEps tbl =
      case slots <>> [] of
        [] => ([], tbl)
        sl => ([MkSlotPlan sl (pendingEps <>> [])], tbl)
    collectSlotPlans (CTok tk :: rest) slots pendingEps tbl =
      collectSlotPlans rest (slots :< MkSlot (CTok tk) (pendingEps <>> [])) [<] tbl
    collectSlotPlans (CCall s :: rest) slots pendingEps tbl =
      let (plans1, t1) =
            if index s hasNE
              then collectSlotPlans rest (slots :< MkSlot (CCall s) (pendingEps <>> [])) [<] tbl
              else ([], tbl)
          (plans2, t2) =
            if index s nullVec
              then let (epE, t1a) = requestEps s t1
                   in collectSlotPlans rest slots (pendingEps :< epE) t1a
              else ([], t1)
      in (plans1 ++ plans2, t2)

    expandBranchNE : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                     List (CleanSym nTok g.nStates) -> Bits8 -> Bits8 ->
                     SpecTable nTok g.nStates -> (List (SymExpr nTok), SpecTable nTok g.nStates)
    expandBranchNE mGlue lSt rSt items targetF targetL tbl =
      let mixedCnt = length (filter (\it => itemNullable it && itemHasNE it) items)
      in if mixedCnt > 4 then
           expandConservative mGlue lSt rSt items targetF targetL tbl
         else
           let (plans, t1) = collectSlotPlans items [<] [<] tbl
           in runPlans plans [<] t1
      where
        runPlans : List (SlotPlan nTok g.nStates) -> SnocList (SymExpr nTok) ->
                   SpecTable nTok g.nStates -> (List (SymExpr nTok), SpecTable nTok g.nStates)
        runPlans [] acc t = (acc <>> [], t)
        runPlans (p :: ps) acc t =
          let (mExp, t1) = expandSlotsExact mGlue lSt rSt p targetF targetL t
          in case mExp of
               Nothing => expandConservative mGlue lSt rSt items targetF targetL tbl
               Just es => runPlans ps (foldl (:<) acc es) t1

    expandBranchEps : List (CleanSym nTok g.nStates) ->
                      SpecTable nTok g.nStates -> (Maybe (SymExpr nTok), SpecTable nTok g.nStates)
    expandBranchEps items tbl = go items [<] tbl
      where
        go : List (CleanSym nTok g.nStates) -> SnocList (SymExpr nTok) ->
             SpecTable nTok g.nStates -> (Maybe (SymExpr nTok), SpecTable nTok g.nStates)
        go [] acc t = (Just (symSeq (acc <>> [])), t)
        go (CTok _ :: _) _ t = (Nothing, t)
        go (CCall s :: rs) acc t =
          if not (index s nullVec) then (Nothing, t)
          else let (epE, t1) = requestEps s t
               in go rs (acc :< epE) t1

    expandStateNE : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                    List (FlatBranch nTok g.nStates) -> Bits8 -> Bits8 ->
                    SnocList (SymBranch nTok) -> SpecTable nTok g.nStates ->
                    (List (SymBranch nTok), SpecTable nTok g.nStates)
    expandStateNE _ _ _ [] _ _ acc tbl = (acc <>> [], tbl)
    expandStateNE mGlue lSt rSt (br :: brs) mF mL acc tbl =
      let (exprs, t1) = expandBranchNE mGlue lSt rSt (cleanBranchSyms br.rhs) mF mL tbl
          acc1 = case exprs of
                   [] => acc
                   es@(_ :: _) => acc :< MkSymBranch (factorExprs es) (Just (br.origRule, br.origBranch))
      in expandStateNE mGlue lSt rSt brs mF mL acc1 t1

    expandStateEps : List (FlatBranch nTok g.nStates) ->
                     SnocList (SymBranch nTok) -> SpecTable nTok g.nStates ->
                     (List (SymBranch nTok), SpecTable nTok g.nStates)
    expandStateEps [] acc tbl = (acc <>> [], tbl)
    expandStateEps (br :: brs) acc tbl =
      let (mE, t1) = expandBranchEps (cleanBranchSyms br.rhs) tbl
          acc1 = case mE of
                   Nothing => acc
                   Just e  => acc :< MkSymBranch e (Just (br.origRule, br.origBranch))
      in expandStateEps brs acc1 t1

    tagOfSpec : Fin g.nStates -> Bits8 -> Bits8 -> String
    tagOfSpec s mF mL =
      let base  = if isMixed s then "_n" else ""
          fPart = if mF == 0 then "" else "_f" ++ show (cast {to = Nat} mF)
          lPart = if mL == 0 then "" else "_l" ++ show (cast {to = Nat} mL)
      in base ++ fPart ++ lPart

    drainStep : Maybe (GlueTable nTok g.nStates) -> Nat -> Nat ->
                List (Nat, Nat) -> SpecTable nTok g.nStates ->
                Either (SpecTable nTok g.nStates) (SpecTable nTok g.nStates)
    drainStep mGlue lSt rSt origCounts tbl =
      case popSpecPending tbl of
        Nothing => Left tbl
        Just ((symId, key), tbl0) =>
          case key of
            SpecNE s mF mL =>
              let st = index s g.states
                  (brs, tbl1) = expandStateNE mGlue lSt rSt st.branches mF mL [<] tbl0
                  suf = if origRuleHasMultiple st.origRule origCounts then Just (finToNat s) else Nothing
                  def = MkSymRuleDef symId KindRule st.origRule suf (tagOfSpec s mF mL) brs
                  tbl2 = MkSpecTable tbl1.nextId tbl1.keyMap tbl1.pendingFront tbl1.pendingBack (tbl1.defined :< def)
              in Right tbl2
            SpecEps s =>
              let st = index s g.states
                  (brs, tbl1) = expandStateEps st.branches [<] tbl0
                  suf = if origRuleHasMultiple st.origRule origCounts then Just (finToNat s) else Nothing
                  tag = if isMixed s then "_e" else ""
                  def = MkSymRuleDef symId KindRule st.origRule suf tag brs
                  tbl2 = MkSpecTable tbl1.nextId tbl1.keyMap tbl1.pendingFront tbl1.pendingBack (tbl1.defined :< def)
              in Right tbl2

--------------------------------------------------------------------------------
-- Single O(N) Final Formatting Pass (Compact or Readable + Exact `LarkTapeMap`)
--------------------------------------------------------------------------------

isAsciiAlphaNum : Char -> Bool
isAsciiAlphaNum c =
  let o = ord c
  in (o >= 0x30 && o <= 0x39) || (o >= 0x41 && o <= 0x5a) || (o >= 0x61 && o <= 0x7a)

toAsciiUpperChar : Char -> Char
toAsciiUpperChar c =
  let o = ord c
  in if o >= 0x61 && o <= 0x7a then chr (o - 32) else c

toAsciiLowerChar : Char -> Char
toAsciiLowerChar c =
  let o = ord c
  in if o >= 0x41 && o <= 0x5a then chr (o + 32) else c

sanitizeIdent : Bool -> String -> String
sanitizeIdent upper raw =
  let cs = map (\c => if isAsciiAlphaNum c then (if upper then toAsciiUpperChar c else toAsciiLowerChar c) else '_') (unpack raw)
  in case cs of
       [] => if upper then "TOK" else "rule"
       (_ :: _) => pack cs

strElem : String -> List String -> Bool
strElem _ [] = False
strElem s (x :: xs) = if s == x then True else strElem s xs

allocUniqueIdent : String -> List String -> (String, List String)
allocUniqueIdent base used =
  if not (strElem base used) then (base, base :: used)
  else go (S (length used)) 2
  where
    go : Nat -> Nat -> (String, List String)
    go Z n = let cand = base ++ "_" ++ show n in (cand, cand :: used)
    go (S fuel) n =
      let cand = base ++ "_" ++ show n
      in if not (strElem cand used) then (cand, cand :: used) else go fuel (S n)

needsRepeatParens : SymExpr nTok -> Bool
needsRepeatParens (SSeq _)  = True
needsRepeatParens (SStar _) = True
needsRepeatParens (SPlus _) = True
needsRepeatParens (SOpt _)  = True
needsRepeatParens SEmpty    = True
needsRepeatParens (SRule _) = False
needsRepeatParens (STerm _) = False
needsRepeatParens SWsOpt    = False
needsRepeatParens SWsReq    = False
needsRepeatParens (SAlt _)  = False

joinNonEmptySep : String -> List String -> String
joinNonEmptySep _ [] = ""
joinNonEmptySep sep (x :: xs) =
  if x == "" then joinNonEmptySep sep xs
  else
    let rest = joinNonEmptySep sep xs
    in if rest == "" then x else x ++ sep ++ rest

joinPipeSep : String -> List String -> String
joinPipeSep _ [] = ""
joinPipeSep _ [x] = x
joinPipeSep sep (x :: xs) = x ++ sep ++ joinPipeSep sep xs

mutual
  formatSymList : Bool -> (Nat -> String) -> (Fin nTok -> String) -> String -> String ->
                  List (SymExpr nTok) -> List String
  formatSymList _ _ _ _ _ [] = []
  formatSymList c rN tN wO wR (e :: es) =
    formatSymExpr c rN tN wO wR e :: formatSymList c rN tN wO wR es

  formatSymExpr : Bool -> (Nat -> String) -> (Fin nTok -> String) -> String -> String ->
                  SymExpr nTok -> String
  formatSymExpr _ _ _ _ _ SEmpty = ""
  formatSymExpr _ ruleNameOf _ _ _ (SRule rid) = ruleNameOf rid
  formatSymExpr _ _ termNameOf _ _ (STerm tid) = termNameOf tid
  formatSymExpr _ _ _ wsOptName _ SWsOpt = wsOptName
  formatSymExpr _ _ _ _ wsReqName SWsReq = wsReqName
  formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName (SSeq parts) =
    joinNonEmptySep " " (formatSymList c ruleNameOf termNameOf wsOptName wsReqName parts)
  formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName (SAlt opts) =
    case opts of
      []  => ""
      [x] => formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName x
      xs  =>
        let sep = if c then "|" else " | "
        in "(" ++ joinPipeSep sep (formatSymList c ruleNameOf termNameOf wsOptName wsReqName xs) ++ ")"
  formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName (SStar inner) =
    let s = formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName inner
    in (if needsRepeatParens inner then "(" ++ s ++ ")" else s) ++ "*"
  formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName (SPlus inner) =
    let s = formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName inner
    in (if needsRepeatParens inner then "(" ++ s ++ ")" else s) ++ "+"
  formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName (SOpt inner) =
    let s = formatSymExpr c ruleNameOf termNameOf wsOptName wsReqName inner
    in (if needsRepeatParens inner then "(" ++ s ++ ")" else s) ++ "?"

joinLines : List String -> String
joinLines [] = ""
joinLines [x] = x ++ "\n"
joinLines (x :: xs) = x ++ "\n" ++ joinLines xs

joinWithSep : String -> List String -> String
joinWithSep _ [] = ""
joinWithSep _ [x] = x
joinWithSep sep (x :: xs) = x ++ sep ++ joinWithSep sep xs

trimTrailingSpace : String -> String
trimTrailingSpace s = pack (reverse (dropSpace (reverse (unpack s))))
  where
    dropSpace : List Char -> List Char
    dropSpace (' ' :: cs) = dropSpace cs
    dropSpace cs = cs

isAsciiLower : Char -> Bool
isAsciiLower c = let o = ord c in o >= 0x61 && o <= 0x7a

isAsciiUpper : Char -> Bool
isAsciiUpper c = let o = ord c in o >= 0x41 && o <= 0x5a

ensureCasePrefix : Bool -> String -> String
ensureCasePrefix upper s =
  case unpack s of
    (c :: _) =>
      if upper then
        if isAsciiUpper c then s else "T_" ++ s
      else
        if isAsciiLower c then s else "r_" ++ s
    [] => if upper then "TOK" else "rule"

assignTermNames : {nTok : Nat} -> Bool -> (Fin nTok -> String) ->
                  List (SymTermDef nTok) ->
                  (Vect nTok String, List (String, Nat))
assignTermNames {nTok} compact tokNameFn terms =
  go 0 terms [] (replicate nTok "T_UNKNOWN") [<]
  where
    go : Nat -> List (SymTermDef nTok) -> List String -> Vect nTok String ->
         SnocList (String, Nat) -> (Vect nTok String, List (String, Nat))
    go _ [] _ vec acc = (vec, acc <>> [])
    go idx (td :: rest) used vec acc =
      let base = if compact then "T" ++ show idx else ensureCasePrefix True (sanitizeIdent True (tokNameFn td.tokId))
          (nm, used1) = allocUniqueIdent base used
      in go (S idx) rest used1 (replaceAt td.tokId nm vec) (acc :< (nm, finToNat td.tokId))

assignRuleNames : Bool -> (Nat -> String) -> Bool -> List (SymRuleDef nTok) ->
                  (EmitMap String, String, String, List (String, Nat))
assignRuleNames compact ruleNameFn explicitSep rules =
  let used0 : List String = ["start"]
      (wsOptName, used1) =
        if explicitSep then allocUniqueIdent (if compact then "w0" else "ws") used0
        else ("", used0)
      (wsReqName, used2) =
        if explicitSep then allocUniqueIdent (if compact then "w1" else "sp") used1
        else ("", used1)
  in go 0 rules used2 wsOptName wsReqName EMEmpty [<]
  where
    go : Nat -> List (SymRuleDef nTok) -> List String -> String -> String ->
         EmitMap String -> SnocList (String, Nat) ->
         (EmitMap String, String, String, List (String, Nat))
    go _ [] _ wsOpt wsReq idMap tapePairs =
      (idMap, wsOpt, wsReq, tapePairs <>> [])
    go cIdx (r :: rs) used wsOpt wsReq idMap tapePairs =
      case r.kind of
        KindStart =>
          go cIdx rs used wsOpt wsReq (emInsert (cast r.id) "start" idMap) (tapePairs :< ("start", r.origRule))
        KindWsOpt =>
          go cIdx rs used wsOpt wsReq (emInsert (cast r.id) wsOpt idMap) (tapePairs :< (wsOpt, r.origRule))
        KindWsReq =>
          go cIdx rs used wsOpt wsReq (emInsert (cast r.id) wsReq idMap) (tapePairs :< (wsReq, r.origRule))
        KindRule =>
          let (nm, used1, nextC) =
                if compact then
                  let (cn, u1) = allocUniqueIdent ("r" ++ show cIdx) used
                  in (cn, u1, S cIdx)
                else
                  let stSuf = case r.stateSuffix of
                                Nothing => ""
                                Just s  => "_s" ++ show s
                      base = ensureCasePrefix False (sanitizeIdent False (ruleNameFn r.origRule)) ++ stSuf ++ r.tagSuffix
                      (rn, u1) = allocUniqueIdent base used
                  in (rn, u1, cIdx)
          in go nextC rs used1 wsOpt wsReq (emInsert (cast r.id) nm idMap) (tapePairs :< (nm, r.origRule))

collectBranchMap : Nat -> List (SymRuleDef nTok) -> SnocList (Nat, Nat, Nat, Nat) ->
                   List (Nat, Nat, Nat, Nat)
collectBranchMap _ [] acc = acc <>> []
collectBranchMap rIdx (r :: rs) acc =
  let acc1 = goBrs 0 r.branches acc
  in collectBranchMap (S rIdx) rs acc1
  where
    goBrs : Nat -> List (SymBranch nTok) -> SnocList (Nat, Nat, Nat, Nat) ->
            SnocList (Nat, Nat, Nat, Nat)
    goBrs _ [] a = a
    goBrs bIdx (b :: bs) a =
      let a1 = case b.origTarget of
                 Nothing => a
                 Just (origR, origB) => a :< (rIdx, bIdx, origR, origB)
      in goBrs (S bIdx) bs a1

renderLarkDoc : {nTok : Nat} -> LarkOptions nTok -> LarkDoc nTok -> (String, LarkTapeMap)
renderLarkDoc opts doc =
  let (termVec, tokIdPairs) = assignTermNames opts.compact opts.tokenNames doc.terms
      (ruleIdMap, wsOptName, wsReqName, ruleNamePairs) =
        assignRuleNames opts.compact opts.ruleNames doc.explicitSepMode doc.rules
      ruleNameOf : Nat -> String = \rid => fromMaybe "r_unknown" (emLookup (cast rid) ruleIdMap)
      termNameOf : Fin nTok -> String = \tid => index tid termVec
      fmtExpr = formatSymExpr opts.compact ruleNameOf termNameOf wsOptName wsReqName
      ruleLines = concatMap (renderRule opts.compact ruleNameOf fmtExpr) doc.rules
      termLines = map (renderTerm opts.compact termNameOf) doc.terms
      ignoreLines =
        case doc.ignoreToks of
          [] => []
          ts@(_ :: _) =>
            let sep = if opts.compact then "|" else " | "
            in ["%ignore " ++ joinWithSep sep (map termNameOf ts)]
      sep1 = if not opts.compact && not (isNil termLines) then [""] else []
      sep2 = if not opts.compact && not (isNil ignoreLines) then [""] else []
      allLines = ruleLines ++ sep1 ++ termLines ++ sep2 ++ ignoreLines
      text = joinLines allLines
      brMap = collectBranchMap 0 doc.rules [<]
      tapeMap = MkLarkTapeMap ruleNamePairs brMap tokIdPairs
  in (text, tapeMap)
  where
    renderRule : Bool -> (Nat -> String) -> (SymExpr nTok -> String) ->
                 SymRuleDef nTok -> List String
    renderRule compact rNameOf fmtExpr r =
      let nm = rNameOf r.id
          alts = map (\b => fmtExpr b.expr) r.branches
      in case alts of
           [] => [nm ++ ":"]
           [a0] =>
             if a0 == "" then [nm ++ ":"]
             else if compact then [nm ++ ":" ++ a0]
             else [nm ++ ": " ++ a0]
           (a0 :: aRest@(_ :: _)) =>
             if compact then
               [trimTrailingSpace (nm ++ ":" ++ joinWithSep "|" (a0 :: aRest))]
             else
               let oneLine = trimTrailingSpace (nm ++ ": " ++ joinWithSep " | " (a0 :: aRest))
               in if strLength oneLine <= 96 then [oneLine]
                  else
                    let headLine = if a0 == "" then nm ++ ":" else nm ++ ": " ++ a0
                        tailLines = map (\a => if a == "" then "  |" else "  | " ++ a) aRest
                    in headLine :: tailLines

    renderTerm : Bool -> (Fin nTok -> String) -> SymTermDef nTok -> String
    renderTerm compact tNameOf td =
      let nm = tNameOf td.tokId
      in case td.subtractToks of
           [] => if compact then nm ++ ":" ++ td.baseText else nm ++ ": " ++ td.baseText
           subs@(_ :: _) =>
             let subNames = map tNameOf subs
             in if compact
                  then nm ++ ":" ++ td.baseText ++ "&~(" ++ joinWithSep "|" subNames ++ ")"
                  else nm ++ ": " ++ td.baseText ++ " & ~(" ++ joinWithSep " | " subNames ++ ")"

--------------------------------------------------------------------------------
-- Emitting Terminal Regex Definitions (with Boolean DFA State Elimination)
--------------------------------------------------------------------------------

buildSymTerms : {nTok : Nat} -> LexCert nTok -> (Fin nTok -> Rx) ->
                Either (List (LarkProblem (TokId nTok) Nat)) (List (SymTermDef nTok))
buildSymTerms cert rxOf = go cert.emittedToks [<] [<]
  where
    go : List (Fin nTok) -> SnocList (SymTermDef nTok) ->
         SnocList (LarkProblem (TokId nTok) Nat) ->
         Either (List (LarkProblem (TokId nTok) Nat)) (List (SymTermDef nTok))
    go [] terms probs =
      case probs <>> [] of
        [] => Right (terms <>> [])
        ps => Left ps
    go (tid :: rest) terms probs =
      case emitRxWithDfaFallback (rxOf tid) of
        Left ErrEmptyLanguage =>
          go rest terms (probs :< ShadowedConflict (MkTokId tid) (MkTokId tid))
        Left ErrBooleanAnd =>
          go rest terms (probs :< ShadowedConflict (MkTokId tid) (MkTokId tid))
        Left ErrBooleanNot =>
          go rest terms (probs :< ShadowedConflict (MkTokId tid) (MkTokId tid))
        Left (ErrInvalidUtf8Bytes _) =>
          go rest terms (probs :< ShadowedConflict (MkTokId tid) (MkTokId tid))
        Right baseText =>
          let subs = toFins (index tid cert.subtractToks)
          in go rest (terms :< MkSymTermDef tid baseText subs) probs

--------------------------------------------------------------------------------
-- Top-Level Certified Smart Constructors (`emitLarkFin` & `emitLark`)
--------------------------------------------------------------------------------

emitFromFlat : {nTok : Nat} ->
               LarkOptions nTok ->
               (g : FlatGrammar nTok) ->
               AnalysisResult nTok g.nStates ->
               CompiledDfa nTok ->
               (Fin nTok -> Rx) ->
               Bool ->
               Either (List (LarkProblem (TokId nTok) Nat)) (CertifiedLark nTok)
emitFromFlat opts g analysis dfa rxOf layoutProjected =
  let reachOrder = bfsOrderReachable (\s => stateCallTargetsEmit (index s g.states)) (finOf g.entryState)
      usedParse  = collectUsedParseToks g reachOrder
  in case certifyLexEquiv opts.gluingStrategy g dfa analysis.adjMatrix usedParse of
       Left probs => Left probs
       Right cert =>
         case buildSymTerms cert rxOf of
           Left probs => Left probs
           Right terms =>
             let rawRules =
                   if not cert.explicitSepMode then
                     buildSimpleSymRules g reachOrder
                   else
                     let hasNE   = computeHasNonEmpty g
                         lastVec = computeLastVecEmit g analysis.nullableState
                     in buildExplicitSymRules g reachOrder analysis.nullableState hasNE
                                              analysis.firstState lastVec cert
                 symRules = dedupSymRules rawRules
                 ignoreToks = if cert.useIgnoreDirective then cert.allSkipToks else []
                 doc = MkLarkDoc symRules terms ignoreToks cert.explicitSepMode
                 (grammarText, tapeMap) = renderLarkDoc opts doc
                 rawBytes = encodeStringUtf8 grammarText
                 actualBytes = length rawBytes
                 buildArt : Either (List (LarkProblem (TokId nTok) Nat)) (CertifiedLark nTok)
                 buildArt =
                   let digest = sha256Bytes rawBytes
                       guarantees =
                         case opts.gluingStrategy of
                           GluingStrict      => MkLarkGuarantees True  True True  layoutProjected
                           GluingAllowUnsafe => MkLarkGuarantees False True False layoutProjected
                       stats = MkLarkStats actualBytes (length tapeMap.ruleIdOfName) (length tapeMap.tokIdOfName)
                   in Right (MkCertifiedLark opts.dialect grammarText digest tapeMap guarantees stats)
             in case opts.maxBytes of
                  Nothing => buildArt
                  Just lim =>
                    if actualBytes > lim
                      then Left [GrammarTooLarge actualBytes lim]
                      else buildArt

||| Certify and emit a `Fin`-indexed `VerifiedGrammar` into an unforgeable
||| `CertifiedLark` for `OpenAiLark` or `HadalLark`.
export
emitLarkFin : {nTok : Nat} ->
              LarkOptions nTok ->
              VerifiedGrammar nTok ->
              CompiledDfa nTok ->
              (Fin nTok -> Rx) ->
              Either (List (LarkProblem (TokId nTok) Nat)) (CertifiedLark nTok)
emitLarkFin opts vg dfa rxOf =
  withVerifiedGrammar vg $ \flat, _, analysis, _ =>
    if flat.usesSelect then
      Left [UnrepresentableSelect]
    else
      let reachMask = reachableBfs flat.nStates [finOf flat.entryState]
                        (\s => stateCallTargetsEmit (index s flat.states))
          needsLayout = grammarHasReachableLayout flat reachMask
      in if needsLayout then
           case opts.projectLayoutToBraces of
             Nothing => Left [LayoutNotProjected]
             Just braces =>
               let projFlat = projectLayoutGrammar flat braces
                   projAnalysis = analyzeGrammar projFlat dfa.coAccept
               in emitFromFlat opts projFlat projAnalysis dfa rxOf True
         else
           emitFromFlat opts flat analysis dfa rxOf False

finFromEq : {0 m, n : Nat} -> (0 eq : m = n) -> Fin n -> Fin m
finFromEq eq i = rewrite eq in i

mapLarkProblemTok : {0 tok : Type} -> Finite tok => {0 nTok : Nat} ->
                    (0 eq : card {t = tok} = nTok) ->
                    LarkProblem (TokId nTok) Nat -> LarkProblem tok Nat
mapLarkProblemTok _ LayoutNotProjected = LayoutNotProjected
mapLarkProblemTok {tok} eq (LexicalMergeConflict (MkTokId a) (MkTokId b)) =
  LexicalMergeConflict (fromFin {t = tok} (finFromEq eq a)) (fromFin {t = tok} (finFromEq eq b))
mapLarkProblemTok {tok} eq (ShadowedConflict (MkTokId a) (MkTokId b)) =
  ShadowedConflict (fromFin {t = tok} (finFromEq eq a)) (fromFin {t = tok} (finFromEq eq b))
mapLarkProblemTok _ UnrepresentableSelect = UnrepresentableSelect
mapLarkProblemTok _ (GrammarTooLarge actual limit) = GrammarTooLarge actual limit

||| Certify and emit a `VerifiedGrammar` over any closed `Finite tok` vocabulary
||| into an unforgeable `CertifiedLark` for `OpenAiLark` or `HadalLark`.
export
emitLark : {0 tok : Type} -> Finite tok => {nTok : Nat} ->
           (0 eq : card {t = tok} = nTok) ->
           LarkOptions nTok ->
           VerifiedGrammar nTok ->
           CompiledDfa nTok ->
           (Fin nTok -> Rx) ->
           Either (List (LarkProblem tok Nat)) (CertifiedLark nTok)
emitLark {tok} eq opts vg dfa rxOf =
  case emitLarkFin opts vg dfa rxOf of
    Left probs => Left (map (mapLarkProblemTok {tok} eq) probs)
    Right cert => Right cert
