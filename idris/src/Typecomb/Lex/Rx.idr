-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Symbolic Boolean-Derivative Regular Expression Algebra over raw UTF-8 bytes.
|||
||| Implements 256-bit `ByteSet`s (four unboxed `Bits64` words), canonicalized
||| Owens-Reppy-Turon Boolean regex smart constructors (`Empty`, `Eps`, `Bytes`,
||| `Seq`, `Alt`, `Star`, `And`, `Not`), exact RFC 3629 UTF-8 scalar-range
||| lowering, exact Brzozowski derivatives, and byte equivalence-class
||| partitioning with O(1) radix-4 lookup tables.
module Typecomb.Lex.Rx

import Data.Bits
import Data.List
import Data.Nat
import Data.Vect

%default total

--------------------------------------------------------------------------------
-- 256-Bit Exact ByteSet (4 x Bits64)
--------------------------------------------------------------------------------

||| Exact subset of `{0..255}` packed into four unboxed 64-bit words:
||| `w0` covers `0..63`, `w1` covers `64..127`, `w2` covers `128..191`,
||| and `w3` covers `192..255`.
public export
record ByteSet where
  constructor MkByteSet
  w0 : Bits64
  w1 : Bits64
  w2 : Bits64
  w3 : Bits64

allOnes64 : Bits64
allOnes64 = 0xffffffffffffffff

bitMask64 : Bits8 -> Bits64
bitMask64 k = prim__shl_Bits64 1 (cast (k .&. 63))

||| Inclusive bitmask for `0 <= lo <= hi <= 63` with zero shift-by-64 overflow.
rangeMask64 : Bits8 -> Bits8 -> Bits64
rangeMask64 lo hi =
  if lo > hi then 0
  else if lo == 0 && hi == 63 then allOnes64
  else
    let width : Bits8 = (hi - lo) + 1
        lowOnes : Bits64 = prim__shl_Bits64 1 (cast width) - 1
    in prim__shl_Bits64 lowOnes (cast lo)

wordRangeMask : Int -> Int -> Int -> Int -> Bits64
wordRangeMask wStart wEnd lo hi =
  if hi < wStart || lo > wEnd then 0
  else
    let a : Int = if lo > wStart then lo - wStart else 0
        b : Int = if hi < wEnd then hi - wStart else 63
    in rangeMask64 (cast a) (cast b)

||| Count trailing zero bits of a non-zero `Bits64` in O(1) (6 branch steps).
ctz64 : Bits64 -> Bits8
ctz64 x =
  let (n0, x0) = if (x .&. 0x00000000ffffffff) == 0 then (the Bits8 32, prim__shr_Bits64 x 32) else (0, x)
      (n1, x1) = if (x0 .&. 0x0000ffff) == 0 then (n0 + 16, prim__shr_Bits64 x0 16) else (n0, x0)
      (n2, x2) = if (x1 .&. 0x00ff) == 0 then (n1 + 8, prim__shr_Bits64 x1 8) else (n1, x1)
      (n3, x3) = if (x2 .&. 0x0f) == 0 then (n2 + 4, prim__shr_Bits64 x2 4) else (n2, x2)
      (n4, x4) = if (x3 .&. 0x03) == 0 then (n3 + 2, prim__shr_Bits64 x3 2) else (n3, x3)
  in if (x4 .&. 0x01) == 0 then n4 + 1 else n4

public export
emptyBS : ByteSet
emptyBS = MkByteSet 0 0 0 0

public export
fullBS : ByteSet
fullBS = MkByteSet allOnes64 allOnes64 allOnes64 allOnes64

public export
singleBS : Bits8 -> ByteSet
singleBS b =
  let m = bitMask64 b in
  if b < 64 then MkByteSet m 0 0 0
  else if b < 128 then MkByteSet 0 m 0 0
  else if b < 192 then MkByteSet 0 0 m 0
  else MkByteSet 0 0 0 m

public export
rangeBS : Bits8 -> Bits8 -> ByteSet
rangeBS lo hi =
  if lo > hi then emptyBS
  else
    let loI : Int = cast lo
        hiI : Int = cast hi
    in MkByteSet
         (wordRangeMask 0 63 loI hiI)
         (wordRangeMask 64 127 loI hiI)
         (wordRangeMask 128 191 loI hiI)
         (wordRangeMask 192 255 loI hiI)

public export
unionBS : ByteSet -> ByteSet -> ByteSet
unionBS (MkByteSet a0 a1 a2 a3) (MkByteSet b0 b1 b2 b3) =
  MkByteSet (a0 .|. b0) (a1 .|. b1) (a2 .|. b2) (a3 .|. b3)

public export
interBS : ByteSet -> ByteSet -> ByteSet
interBS (MkByteSet a0 a1 a2 a3) (MkByteSet b0 b1 b2 b3) =
  MkByteSet (a0 .&. b0) (a1 .&. b1) (a2 .&. b2) (a3 .&. b3)

public export
diffBS : ByteSet -> ByteSet -> ByteSet
diffBS (MkByteSet a0 a1 a2 a3) (MkByteSet b0 b1 b2 b3) =
  MkByteSet (a0 .&. complement b0) (a1 .&. complement b1) (a2 .&. complement b2) (a3 .&. complement b3)

public export
complBS : ByteSet -> ByteSet
complBS (MkByteSet a0 a1 a2 a3) =
  MkByteSet (complement a0) (complement a1) (complement a2) (complement a3)

public export
memberBS : Bits8 -> ByteSet -> Bool
memberBS b (MkByteSet w0 w1 w2 w3) =
  let m = bitMask64 b in
  if b < 64 then (w0 .&. m) /= 0
  else if b < 128 then (w1 .&. m) /= 0
  else if b < 192 then (w2 .&. m) /= 0
  else (w3 .&. m) /= 0

public export
isEmptyBS : ByteSet -> Bool
isEmptyBS (MkByteSet w0 w1 w2 w3) = (w0 .|. w1 .|. w2 .|. w3) == 0

public export
isFullBS : ByteSet -> Bool
isFullBS (MkByteSet w0 w1 w2 w3) = (w0 .&. w1 .&. w2 .&. w3) == allOnes64

public export
isAsciiOnlyBS : ByteSet -> Bool
isAsciiOnlyBS (MkByteSet _ _ w2 w3) = (w2 .|. w3) == 0

public export
eqBS : ByteSet -> ByteSet -> Bool
eqBS (MkByteSet a0 a1 a2 a3) (MkByteSet b0 b1 b2 b3) =
  a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3

public export
ordBS : ByteSet -> ByteSet -> Ordering
ordBS (MkByteSet a0 a1 a2 a3) (MkByteSet b0 b1 b2 b3) =
  case compare a0 b0 of
    EQ => case compare a1 b1 of
            EQ => case compare a2 b2 of
                    EQ => compare a3 b3
                    LT => LT
                    GT => GT
            LT => LT
            GT => GT
    LT => LT
    GT => GT

public export
Eq ByteSet where
  (==) = eqBS

public export
Ord ByteSet where
  compare = ordBS

public export
Show ByteSet where
  show (MkByteSet a0 a1 a2 a3) =
    "MkByteSet " ++ show a0 ++ " " ++ show a1 ++ " " ++ show a2 ++ " " ++ show a3

public export
lowestByteBS : ByteSet -> Maybe Bits8
lowestByteBS (MkByteSet w0 w1 w2 w3) =
  if w0 /= 0 then Just (ctz64 w0)
  else if w1 /= 0 then Just (64 + ctz64 w1)
  else if w2 /= 0 then Just (128 + ctz64 w2)
  else if w3 /= 0 then Just (192 + ctz64 w3)
  else Nothing

||| Returns `Just b` iff the set contains strictly the single byte `b`.
public export
singletonByteBS : ByteSet -> Maybe Bits8
singletonByteBS bs =
  case lowestByteBS bs of
    Nothing => Nothing
    Just b => if eqBS bs (singleBS b) then Just b else Nothing

wordBytesAsc : Nat -> Bits8 -> Bits64 -> List Bits8 -> List Bits8
wordBytesAsc Z _ _ rest = rest
wordBytesAsc (S k) base w rest =
  if w == 0 then rest
  else
    let bit = ctz64 w
        w' = w .&. (w - 1)
    in (base + bit) :: wordBytesAsc k base w' rest

||| Sorted ascending list of all bytes present in `bs`.
public export
byteListBS : ByteSet -> List Bits8
byteListBS (MkByteSet w0 w1 w2 w3) =
  wordBytesAsc 64 0 w0
    (wordBytesAsc 64 64 w1
      (wordBytesAsc 64 128 w2
        (wordBytesAsc 64 192 w3 [])))

mergeByteRuns : Bits8 -> Bits8 -> List Bits8 -> List (Bits8, Bits8)
mergeByteRuns lo hi [] = [(lo, hi)]
mergeByteRuns lo hi (b :: bs) =
  if hi < 255 && b == hi + 1
    then mergeByteRuns lo b bs
    else (lo, hi) :: mergeByteRuns b b bs

||| Sorted disjoint inclusive `(lo, hi)` byte ranges covering `bs`.
public export
byteRangesBS : ByteSet -> List (Bits8, Bits8)
byteRangesBS bs =
  case byteListBS bs of
    [] => []
    (b :: rest) => mergeByteRuns b b rest

--------------------------------------------------------------------------------
-- Canonicalized Boolean-Derivative Regex AST
--------------------------------------------------------------------------------

public export
data Rx
  = RxEmpty
  | RxEps
  | RxBytes ByteSet
  | RxSeq Rx Rx
  | RxAlt Rx Rx
  | RxStar Rx
  | RxAnd Rx Rx
  | RxNot Rx

cmpRxPair : Rx -> Rx -> Rx -> Rx -> Ordering
cmpRx : Rx -> Rx -> Ordering

cmpRxPair a1 a2 b1 b2 =
  case cmpRx a1 b1 of
    EQ => cmpRx a2 b2
    LT => LT
    GT => GT

cmpRx RxEmpty RxEmpty = EQ
cmpRx RxEmpty RxEps = LT
cmpRx RxEmpty (RxBytes _) = LT
cmpRx RxEmpty (RxSeq _ _) = LT
cmpRx RxEmpty (RxAlt _ _) = LT
cmpRx RxEmpty (RxStar _) = LT
cmpRx RxEmpty (RxAnd _ _) = LT
cmpRx RxEmpty (RxNot _) = LT
cmpRx RxEps RxEmpty = GT
cmpRx RxEps RxEps = EQ
cmpRx RxEps (RxBytes _) = LT
cmpRx RxEps (RxSeq _ _) = LT
cmpRx RxEps (RxAlt _ _) = LT
cmpRx RxEps (RxStar _) = LT
cmpRx RxEps (RxAnd _ _) = LT
cmpRx RxEps (RxNot _) = LT
cmpRx (RxBytes _) RxEmpty = GT
cmpRx (RxBytes _) RxEps = GT
cmpRx (RxBytes a) (RxBytes b) = ordBS a b
cmpRx (RxBytes _) (RxSeq _ _) = LT
cmpRx (RxBytes _) (RxAlt _ _) = LT
cmpRx (RxBytes _) (RxStar _) = LT
cmpRx (RxBytes _) (RxAnd _ _) = LT
cmpRx (RxBytes _) (RxNot _) = LT
cmpRx (RxSeq _ _) RxEmpty = GT
cmpRx (RxSeq _ _) RxEps = GT
cmpRx (RxSeq _ _) (RxBytes _) = GT
cmpRx (RxSeq a1 a2) (RxSeq b1 b2) = cmpRxPair a1 a2 b1 b2
cmpRx (RxSeq _ _) (RxAlt _ _) = LT
cmpRx (RxSeq _ _) (RxStar _) = LT
cmpRx (RxSeq _ _) (RxAnd _ _) = LT
cmpRx (RxSeq _ _) (RxNot _) = LT
cmpRx (RxAlt _ _) RxEmpty = GT
cmpRx (RxAlt _ _) RxEps = GT
cmpRx (RxAlt _ _) (RxBytes _) = GT
cmpRx (RxAlt _ _) (RxSeq _ _) = GT
cmpRx (RxAlt a1 a2) (RxAlt b1 b2) = cmpRxPair a1 a2 b1 b2
cmpRx (RxAlt _ _) (RxStar _) = LT
cmpRx (RxAlt _ _) (RxAnd _ _) = LT
cmpRx (RxAlt _ _) (RxNot _) = LT
cmpRx (RxStar _) RxEmpty = GT
cmpRx (RxStar _) RxEps = GT
cmpRx (RxStar _) (RxBytes _) = GT
cmpRx (RxStar _) (RxSeq _ _) = GT
cmpRx (RxStar _) (RxAlt _ _) = GT
cmpRx (RxStar a) (RxStar b) = cmpRx a b
cmpRx (RxStar _) (RxAnd _ _) = LT
cmpRx (RxStar _) (RxNot _) = LT
cmpRx (RxAnd _ _) RxEmpty = GT
cmpRx (RxAnd _ _) RxEps = GT
cmpRx (RxAnd _ _) (RxBytes _) = GT
cmpRx (RxAnd _ _) (RxSeq _ _) = GT
cmpRx (RxAnd _ _) (RxAlt _ _) = GT
cmpRx (RxAnd _ _) (RxStar _) = GT
cmpRx (RxAnd a1 a2) (RxAnd b1 b2) = cmpRxPair a1 a2 b1 b2
cmpRx (RxAnd _ _) (RxNot _) = LT
cmpRx (RxNot _) RxEmpty = GT
cmpRx (RxNot _) RxEps = GT
cmpRx (RxNot _) (RxBytes _) = GT
cmpRx (RxNot _) (RxSeq _ _) = GT
cmpRx (RxNot _) (RxAlt _ _) = GT
cmpRx (RxNot _) (RxStar _) = GT
cmpRx (RxNot _) (RxAnd _ _) = GT
cmpRx (RxNot a) (RxNot b) = cmpRx a b

public export
Eq Rx where
  a == b = case cmpRx a b of
             EQ => True
             LT => False
             GT => False

public export
Ord Rx where
  compare = cmpRx

showRx : Rx -> String
showRx RxEmpty = "RxEmpty"
showRx RxEps = "RxEps"
showRx (RxBytes bs) = "RxBytes(" ++ show (byteRangesBS bs) ++ ")"
showRx (RxSeq a b) = "RxSeq(" ++ showRx a ++ ", " ++ showRx b ++ ")"
showRx (RxAlt a b) = "RxAlt(" ++ showRx a ++ ", " ++ showRx b ++ ")"
showRx (RxStar r) = "RxStar(" ++ showRx r ++ ")"
showRx (RxAnd a b) = "RxAnd(" ++ showRx a ++ ", " ++ showRx b ++ ")"
showRx (RxNot r) = "RxNot(" ++ showRx r ++ ")"

public export
Show Rx where
  show = showRx

--------------------------------------------------------------------------------
-- Nullability & Canonical Σ* Recognition
--------------------------------------------------------------------------------

||| Canonical universal byte language `Σ* = [0x00..0xFF]*`.
public export
anyBytesStar : Rx
anyBytesStar = RxStar (RxBytes fullBS)

isFullBytesRx : Rx -> Bool
isFullBytesRx RxEmpty = False
isFullBytesRx RxEps = False
isFullBytesRx (RxBytes bs) = isFullBS bs
isFullBytesRx (RxSeq _ _) = False
isFullBytesRx (RxAlt _ _) = False
isFullBytesRx (RxStar _) = False
isFullBytesRx (RxAnd _ _) = False
isFullBytesRx (RxNot _) = False

public export
isAnyStar : Rx -> Bool
isAnyStar RxEmpty = False
isAnyStar RxEps = False
isAnyStar (RxBytes _) = False
isAnyStar (RxSeq _ _) = False
isAnyStar (RxAlt _ _) = False
isAnyStar (RxStar inner) = isFullBytesRx inner
isAnyStar (RxAnd _ _) = False
isAnyStar (RxNot _) = False

||| Exact Brzozowski nullability predicate: True iff `ε ∈ L(r)`.
public export
nullable : Rx -> Bool
nullable RxEmpty = False
nullable RxEps = True
nullable (RxBytes _) = False
nullable (RxSeq a b) = nullable a && nullable b
nullable (RxAlt a b) = nullable a || nullable b
nullable (RxStar _) = True
nullable (RxAnd a b) = nullable a && nullable b
nullable (RxNot r) = not (nullable r)

--------------------------------------------------------------------------------
-- Owens-Reppy-Turon Smart Constructors (ACI + Boolean Normalization)
--------------------------------------------------------------------------------

public export
mkBytes : ByteSet -> Rx
mkBytes bs = if isEmptyBS bs then RxEmpty else RxBytes bs

mkSeqDirect : Rx -> Rx -> Rx
mkSeqDirect RxEmpty _ = RxEmpty
mkSeqDirect RxEps b = b
mkSeqDirect a@(RxBytes bs) b =
  if isEmptyBS bs then RxEmpty
  else case b of
         RxEmpty => RxEmpty
         RxEps => a
         RxBytes bs2 => if isEmptyBS bs2 then RxEmpty else RxSeq a b
         RxSeq _ _ => RxSeq a b
         RxAlt _ _ => RxSeq a b
         RxStar _ => RxSeq a b
         RxAnd _ _ => RxSeq a b
         RxNot _ => RxSeq a b
mkSeqDirect a@(RxSeq _ _) b =
  case b of
    RxEmpty => RxEmpty
    RxEps => a
    RxBytes bs2 => if isEmptyBS bs2 then RxEmpty else RxSeq a b
    RxSeq _ _ => RxSeq a b
    RxAlt _ _ => RxSeq a b
    RxStar _ => RxSeq a b
    RxAnd _ _ => RxSeq a b
    RxNot _ => RxSeq a b
mkSeqDirect a@(RxAlt _ _) b =
  case b of
    RxEmpty => RxEmpty
    RxEps => a
    RxBytes bs2 => if isEmptyBS bs2 then RxEmpty else RxSeq a b
    RxSeq _ _ => RxSeq a b
    RxAlt _ _ => RxSeq a b
    RxStar _ => RxSeq a b
    RxAnd _ _ => RxSeq a b
    RxNot _ => RxSeq a b
mkSeqDirect a@(RxStar _) b =
  if a == b then a
  else case b of
         RxEmpty => RxEmpty
         RxEps => a
         RxBytes bs2 => if isEmptyBS bs2 then RxEmpty else RxSeq a b
         RxSeq b1 _ => if a == b1 then b else RxSeq a b
         RxAlt _ _ => RxSeq a b
         RxStar _ => RxSeq a b
         RxAnd _ _ => RxSeq a b
         RxNot _ => RxSeq a b
mkSeqDirect a@(RxAnd _ _) b =
  case b of
    RxEmpty => RxEmpty
    RxEps => a
    RxBytes bs2 => if isEmptyBS bs2 then RxEmpty else RxSeq a b
    RxSeq _ _ => RxSeq a b
    RxAlt _ _ => RxSeq a b
    RxStar _ => RxSeq a b
    RxAnd _ _ => RxSeq a b
    RxNot _ => RxSeq a b
mkSeqDirect a@(RxNot _) b =
  case b of
    RxEmpty => RxEmpty
    RxEps => a
    RxBytes bs2 => if isEmptyBS bs2 then RxEmpty else RxSeq a b
    RxSeq _ _ => RxSeq a b
    RxAlt _ _ => RxSeq a b
    RxStar _ => RxSeq a b
    RxAnd _ _ => RxSeq a b
    RxNot _ => RxSeq a b

||| Right-associating concatenation with `RxEmpty` annihilation, `RxEps`
||| identity, and `r* · r* = r*` absorption.
public export
mkSeq : Rx -> Rx -> Rx
mkSeq RxEmpty _ = RxEmpty
mkSeq RxEps b = b
mkSeq (RxSeq a1 a2) b = mkSeq a1 (mkSeq a2 b)
mkSeq a@(RxBytes _) b = mkSeqDirect a b
mkSeq a@(RxAlt _ _) b = mkSeqDirect a b
mkSeq a@(RxStar _) b = mkSeqDirect a b
mkSeq a@(RxAnd _ _) b = mkSeqDirect a b
mkSeq a@(RxNot _) b = mkSeqDirect a b

||| Kleene star with `∅* = ε`, `ε* = ε`, `(r*)* = r*`, and `(ε | r)* = r*`.
public export
mkStar : Rx -> Rx
mkStar RxEmpty = RxEps
mkStar RxEps = RxEps
mkStar (RxBytes bs) = if isEmptyBS bs then RxEps else RxStar (RxBytes bs)
mkStar (RxSeq a b) = RxStar (RxSeq a b)
mkStar (RxAlt RxEps r) = mkStar r
mkStar (RxAlt r RxEps) = mkStar r
mkStar (RxAlt a b) = RxStar (RxAlt a b)
mkStar (RxStar r) = RxStar r
mkStar (RxAnd a b) = RxStar (RxAnd a b)
mkStar (RxNot r) = RxStar (RxNot r)

-- Sorted-unique list helpers for ACI canonicalization of `RxAlt` and `RxAnd`.

insertSortedRx : Rx -> List Rx -> List Rx
insertSortedRx x [] = [x]
insertSortedRx x (y :: ys) =
  case cmpRx x y of
    LT => x :: y :: ys
    EQ => y :: ys
    GT => y :: insertSortedRx x ys

memberSortedRx : Rx -> List Rx -> Bool
memberSortedRx _ [] = False
memberSortedRx x (y :: ys) =
  case cmpRx x y of
    LT => False
    EQ => True
    GT => memberSortedRx x ys

flattenAltAcc : Rx -> (Bool, ByteSet, List Rx) -> (Bool, ByteSet, List Rx)
flattenAltAcc RxEmpty acc = acc
flattenAltAcc (RxBytes bs) (hitStar, mergedBS, rest) =
  (hitStar, unionBS mergedBS bs, rest)
flattenAltAcc (RxAlt a b) acc = flattenAltAcc a (flattenAltAcc b acc)
flattenAltAcc r@(RxStar inner) (hitStar, mergedBS, rest) =
  if isFullBytesRx inner then (True, mergedBS, rest)
  else (hitStar, mergedBS, insertSortedRx r rest)
flattenAltAcc RxEps (hitStar, mergedBS, rest) =
  (hitStar, mergedBS, insertSortedRx RxEps rest)
flattenAltAcc r@(RxSeq _ _) (hitStar, mergedBS, rest) =
  (hitStar, mergedBS, insertSortedRx r rest)
flattenAltAcc r@(RxAnd _ _) (hitStar, mergedBS, rest) =
  (hitStar, mergedBS, insertSortedRx r rest)
flattenAltAcc r@(RxNot _) (hitStar, mergedBS, rest) =
  (hitStar, mergedBS, insertSortedRx r rest)

anyNullableNonEps : List Rx -> Bool
anyNullableNonEps [] = False
anyNullableNonEps (RxEmpty :: xs) = anyNullableNonEps xs
anyNullableNonEps (RxEps :: xs) = anyNullableNonEps xs
anyNullableNonEps (RxBytes _ :: xs) = anyNullableNonEps xs
anyNullableNonEps (r@(RxSeq _ _) :: xs) = nullable r || anyNullableNonEps xs
anyNullableNonEps (r@(RxAlt _ _) :: xs) = nullable r || anyNullableNonEps xs
anyNullableNonEps (RxStar _ :: _) = True
anyNullableNonEps (r@(RxAnd _ _) :: xs) = nullable r || anyNullableNonEps xs
anyNullableNonEps (r@(RxNot _) :: xs) = nullable r || anyNullableNonEps xs

hasComplementPair : List Rx -> List Rx -> Bool
hasComplementPair _ [] = False
hasComplementPair allItems (RxNot inner :: xs) =
  memberSortedRx inner allItems || hasComplementPair allItems xs
hasComplementPair allItems (RxEmpty :: xs) = hasComplementPair allItems xs
hasComplementPair allItems (RxEps :: xs) = hasComplementPair allItems xs
hasComplementPair allItems (RxBytes _ :: xs) = hasComplementPair allItems xs
hasComplementPair allItems (RxSeq _ _ :: xs) = hasComplementPair allItems xs
hasComplementPair allItems (RxAlt _ _ :: xs) = hasComplementPair allItems xs
hasComplementPair allItems (RxStar _ :: xs) = hasComplementPair allItems xs
hasComplementPair allItems (RxAnd _ _ :: xs) = hasComplementPair allItems xs

andHasMember : List Rx -> Rx -> Bool
andHasMember allItems (RxAnd a b) =
  memberSortedRx a allItems || memberSortedRx b allItems ||
  andHasMember allItems a || andHasMember allItems b
andHasMember _ RxEmpty = False
andHasMember _ RxEps = False
andHasMember _ (RxBytes _) = False
andHasMember _ (RxSeq _ _) = False
andHasMember _ (RxAlt _ _) = False
andHasMember _ (RxStar _) = False
andHasMember _ (RxNot _) = False

filterAltItems : Bool -> List Rx -> List Rx -> List Rx
filterAltItems _ _ [] = []
filterAltItems dropEps allItems (RxEmpty :: xs) = filterAltItems dropEps allItems xs
filterAltItems dropEps allItems (RxEps :: xs) =
  if dropEps then filterAltItems dropEps allItems xs
  else RxEps :: filterAltItems dropEps allItems xs
filterAltItems dropEps allItems (r@(RxBytes _) :: xs) = r :: filterAltItems dropEps allItems xs
filterAltItems dropEps allItems (r@(RxSeq _ _) :: xs) = r :: filterAltItems dropEps allItems xs
filterAltItems dropEps allItems (r@(RxAlt _ _) :: xs) = r :: filterAltItems dropEps allItems xs
filterAltItems dropEps allItems (r@(RxStar _) :: xs) = r :: filterAltItems dropEps allItems xs
filterAltItems dropEps allItems (r@(RxAnd _ _) :: xs) =
  if andHasMember allItems r then filterAltItems dropEps allItems xs
  else r :: filterAltItems dropEps allItems xs
filterAltItems dropEps allItems (r@(RxNot _) :: xs) = r :: filterAltItems dropEps allItems xs

-- Right-factor `(RxBytes bs1 · tail) | (RxBytes bs2 · tail)` -> `RxBytes (bs1 ∪ bs2) · tail`.
insertRightFactored : ByteSet -> Rx -> List (Rx, ByteSet) -> List (Rx, ByteSet)
insertRightFactored bs t [] = [(t, bs)]
insertRightFactored bs t ((t0, bs0) :: rest) =
  case cmpRx t t0 of
    EQ => (t0, unionBS bs0 bs) :: rest
    LT => (t, bs) :: (t0, bs0) :: rest
    GT => (t0, bs0) :: insertRightFactored bs t rest

splitRightFactorable : List Rx -> (List (Rx, ByteSet), List Rx)
splitRightFactorable [] = ([], [])
splitRightFactorable (RxSeq (RxBytes bs) tailRx :: xs) =
  let (factored, others) = splitRightFactorable xs in
  (insertRightFactored bs tailRx factored, others)
splitRightFactorable (x@(RxEmpty) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxEps) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxBytes _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxSeq RxEmpty _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxSeq RxEps _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxSeq (RxSeq _ _) _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxSeq (RxAlt _ _) _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxSeq (RxStar _) _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxSeq (RxAnd _ _) _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxSeq (RxNot _) _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxAlt _ _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxStar _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxAnd _ _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)
splitRightFactorable (x@(RxNot _) :: xs) =
  let (factored, others) = splitRightFactorable xs in (factored, x :: others)

mergeFactoredInto : List (Rx, ByteSet) -> List Rx -> List Rx
mergeFactoredInto [] acc = acc
mergeFactoredInto ((tailRx, bs) :: rest) acc =
  mergeFactoredInto rest (insertSortedRx (mkSeq (mkBytes bs) tailRx) acc)

rebuildAlt : List Rx -> Rx
rebuildAlt [] = RxEmpty
rebuildAlt [x] = x
rebuildAlt (x :: xs) = RxAlt x (rebuildAlt xs)

||| Canonical ACI alternation with `ByteSet` merging, right-factoring of common
||| suffixes, redundant-`ε` elimination, `r | ~r = Σ*`, and `r | (r & s) = r`.
public export
mkAlt : Rx -> Rx -> Rx
mkAlt RxEmpty b = b
mkAlt a RxEmpty = a
mkAlt a b =
  let (hitStar, mergedBS, rawItems) = flattenAltAcc a (flattenAltAcc b (False, emptyBS, [])) in
  if hitStar then anyBytesStar
  else
    let withBytes = if isEmptyBS mergedBS then rawItems else insertSortedRx (RxBytes mergedBS) rawItems
        (factored, others) = splitRightFactorable withBytes
        items = mergeFactoredInto factored others
    in if hasComplementPair items items then anyBytesStar
       else
         let dropEps = anyNullableNonEps items
             finalItems = filterAltItems dropEps items items
         in rebuildAlt finalItems

-- Conjunction (`RxAnd`) ACI canonicalization.

flattenAndAcc : Rx -> (Bool, Bool, ByteSet, List Rx) -> (Bool, Bool, ByteSet, List Rx)
flattenAndAcc RxEmpty (_, hasBS, mergedBS, rest) = (True, hasBS, mergedBS, rest)
flattenAndAcc (RxBytes bs) (hitEmpty, hasBS, mergedBS, rest) =
  let nextBS = if hasBS then interBS mergedBS bs else bs in
  if isEmptyBS nextBS then (True, True, emptyBS, rest)
  else (hitEmpty, True, nextBS, rest)
flattenAndAcc (RxAnd a b) acc = flattenAndAcc a (flattenAndAcc b acc)
flattenAndAcc r@(RxStar inner) (hitEmpty, hasBS, mergedBS, rest) =
  if isFullBytesRx inner then (hitEmpty, hasBS, mergedBS, rest)
  else (hitEmpty, hasBS, mergedBS, insertSortedRx r rest)
flattenAndAcc RxEps (hitEmpty, hasBS, mergedBS, rest) =
  (hitEmpty, hasBS, mergedBS, insertSortedRx RxEps rest)
flattenAndAcc r@(RxSeq _ _) (hitEmpty, hasBS, mergedBS, rest) =
  (hitEmpty, hasBS, mergedBS, insertSortedRx r rest)
flattenAndAcc r@(RxAlt _ _) (hitEmpty, hasBS, mergedBS, rest) =
  (hitEmpty, hasBS, mergedBS, insertSortedRx r rest)
flattenAndAcc r@(RxNot _) (hitEmpty, hasBS, mergedBS, rest) =
  (hitEmpty, hasBS, mergedBS, insertSortedRx r rest)

allNullable : List Rx -> Bool
allNullable [] = True
allNullable (x :: xs) = nullable x && allNullable xs

altHasMember : List Rx -> Rx -> Bool
altHasMember allItems (RxAlt a b) =
  memberSortedRx a allItems || memberSortedRx b allItems ||
  altHasMember allItems a || altHasMember allItems b
altHasMember _ RxEmpty = False
altHasMember _ RxEps = False
altHasMember _ (RxBytes _) = False
altHasMember _ (RxSeq _ _) = False
altHasMember _ (RxStar _) = False
altHasMember _ (RxAnd _ _) = False
altHasMember _ (RxNot _) = False

filterAndItems : List Rx -> List Rx -> List Rx
filterAndItems _ [] = []
filterAndItems allItems (r@RxEmpty :: xs) = r :: filterAndItems allItems xs
filterAndItems allItems (r@RxEps :: xs) = r :: filterAndItems allItems xs
filterAndItems allItems (r@(RxBytes _) :: xs) = r :: filterAndItems allItems xs
filterAndItems allItems (r@(RxSeq _ _) :: xs) = r :: filterAndItems allItems xs
filterAndItems allItems (r@(RxAlt _ _) :: xs) =
  if altHasMember allItems r then filterAndItems allItems xs
  else r :: filterAndItems allItems xs
filterAndItems allItems (r@(RxStar _) :: xs) = r :: filterAndItems allItems xs
filterAndItems allItems (r@(RxAnd _ _) :: xs) = r :: filterAndItems allItems xs
filterAndItems allItems (r@(RxNot _) :: xs) = r :: filterAndItems allItems xs

rebuildAnd : List Rx -> Rx
rebuildAnd [] = anyBytesStar
rebuildAnd [x] = x
rebuildAnd (x :: xs) = RxAnd x (rebuildAnd xs)

||| Canonical ACI conjunction with `∅` annihilation, `Σ*` identity, `ByteSet`
||| intersection, `ε & r` simplification, `r & ~r = ∅`, and `r & (r | s) = r`.
public export
mkAnd : Rx -> Rx -> Rx
mkAnd RxEmpty _ = RxEmpty
mkAnd _ RxEmpty = RxEmpty
mkAnd a b =
  let (hitEmpty, hasBS, mergedBS, rawItems) = flattenAndAcc a (flattenAndAcc b (False, False, fullBS, [])) in
  if hitEmpty then RxEmpty
  else
    let items = if hasBS then insertSortedRx (RxBytes mergedBS) rawItems else rawItems in
    case items of
      [] => anyBytesStar
      (RxEps :: rest) => if allNullable rest then RxEps else RxEmpty
      _ =>
        if hasComplementPair items items then RxEmpty
        else rebuildAnd (filterAndItems items items)

||| Boolean complement with double-negation elimination, `~∅ = Σ*`, `~Σ* = ∅`,
||| and De Morgan normalization (`~(a | b) = ~a & ~b`, `~(a & b) = ~a | ~b`).
public export
mkNot : Rx -> Rx
mkNot RxEmpty = anyBytesStar
mkNot RxEps = RxNot RxEps
mkNot (RxBytes bs) = if isEmptyBS bs then anyBytesStar else RxNot (RxBytes bs)
mkNot (RxSeq a b) = RxNot (RxSeq a b)
mkNot (RxAlt a b) = mkAnd (mkNot a) (mkNot b)
mkNot (RxStar inner) = if isFullBytesRx inner then RxEmpty else RxNot (RxStar inner)
mkNot (RxAnd a b) = mkAlt (mkNot a) (mkNot b)
mkNot (RxNot r) = r

--------------------------------------------------------------------------------
-- UTF-8 Encoding & Exact RFC 3629 Scalar-Range Lowering
--------------------------------------------------------------------------------

maxScalarNat : Nat
maxScalarNat = 0x10ffff

surrogateLoNat : Nat
surrogateLoNat = 0xd800

surrogateHiNat : Nat
surrogateHiNat = 0xdfff

||| Encodes a Unicode scalar value (`0..0x10FFFF`, excluding surrogates) to
||| 1..4 UTF-8 bytes. Returns `[]` for invalid scalar code points.
public export
encodeScalarUtf8 : Nat -> List Bits8
encodeScalarUtf8 cp =
  if cp > maxScalarNat || (cp >= surrogateLoNat && cp <= surrogateHiNat) then []
  else
    let c : Bits32 = cast cp in
    if c <= 0x7f then [cast c]
    else if c <= 0x7ff then
      [ 0xc0 .|. cast (prim__shr_Bits32 c 6)
      , 0x80 .|. cast (c .&. 0x3f)
      ]
    else if c <= 0xffff then
      [ 0xe0 .|. cast (prim__shr_Bits32 c 12)
      , 0x80 .|. cast (prim__shr_Bits32 c 6 .&. 0x3f)
      , 0x80 .|. cast (c .&. 0x3f)
      ]
    else
      [ 0xf0 .|. cast (prim__shr_Bits32 c 18)
      , 0x80 .|. cast (prim__shr_Bits32 c 12 .&. 0x3f)
      , 0x80 .|. cast (prim__shr_Bits32 c 6 .&. 0x3f)
      , 0x80 .|. cast (c .&. 0x3f)
      ]

||| Encodes a `String` into its exact UTF-8 byte sequence.
public export
encodeStringUtf8 : String -> List Bits8
encodeStringUtf8 s = concatMap (\c => encodeScalarUtf8 (cast (ord c))) (unpack s)

allEqByte : Bits8 -> Vect n Bits8 -> Bool
allEqByte _ [] = True
allEqByte v (x :: xs) = x == v && allEqByte v xs

||| Structurally terminating Ken Thompson / Rust `regex-syntax` splitter for
||| same-UTF-8-length scalar ranges `[lo..hi]` represented as fixed-length
||| byte vectors (depth <= 4).
splitSameLenUtf8 : {n : Nat} -> Vect (S n) Bits8 -> Vect (S n) Bits8 -> List (List (Bits8, Bits8))
splitSameLenUtf8 {n = Z} [l0] [h0] = [[(l0, h0)]]
splitSameLenUtf8 {n = S m} (l0 :: ls) (h0 :: hs) =
  if l0 == h0 then
    map ((l0, l0) ::) (splitSameLenUtf8 ls hs)
  else
    let headPair : (List (List (Bits8, Bits8)), Bits8)
        headPair =
          if allEqByte 0x80 ls
            then ([], l0)
            else (map ((l0, l0) ::) (splitSameLenUtf8 ls (Data.Vect.replicate (S m) 0xbf)), l0 + 1)
        tailPair : (List (List (Bits8, Bits8)), Bits8)
        tailPair =
          if allEqByte 0xbf hs
            then ([], h0)
            else (map ((h0, h0) ::) (splitSameLenUtf8 (Data.Vect.replicate (S m) 0x80) hs), h0 - 1)
        midLo : Bits8
        midLo = snd headPair
        midHi : Bits8
        midHi = snd tailPair
        midSeqs : List (List (Bits8, Bits8))
        midSeqs =
          if midLo <= midHi
            then [(midLo, midHi) :: Data.List.replicate (S m) (the Bits8 0x80, the Bits8 0xbf)]
            else []
    in fst headPair ++ midSeqs ++ fst tailPair

encode2 : Bits32 -> Vect 2 Bits8
encode2 c = [0xc0 .|. cast (prim__shr_Bits32 c 6), 0x80 .|. cast (c .&. 0x3f)]

encode3 : Bits32 -> Vect 3 Bits8
encode3 c =
  [ 0xe0 .|. cast (prim__shr_Bits32 c 12)
  , 0x80 .|. cast (prim__shr_Bits32 c 6 .&. 0x3f)
  , 0x80 .|. cast (c .&. 0x3f)
  ]

encode4 : Bits32 -> Vect 4 Bits8
encode4 c =
  [ 0xf0 .|. cast (prim__shr_Bits32 c 18)
  , 0x80 .|. cast (prim__shr_Bits32 c 12 .&. 0x3f)
  , 0x80 .|. cast (prim__shr_Bits32 c 6 .&. 0x3f)
  , 0x80 .|. cast (c .&. 0x3f)
  ]

utf8SeqsSameLen : Nat -> Nat -> List (List (Bits8, Bits8))
utf8SeqsSameLen lo hi =
  if lo > hi then []
  else if hi <= 0x7f then [[(cast lo, cast hi)]]
  else if hi <= 0x7ff then splitSameLenUtf8 (encode2 (cast lo)) (encode2 (cast hi))
  else if hi <= 0xffff then splitSameLenUtf8 (encode3 (cast lo)) (encode3 (cast hi))
  else splitSameLenUtf8 (encode4 (cast lo)) (encode4 (cast hi))

clampRange : Nat -> Nat -> Nat -> Nat -> List (Nat, Nat)
clampRange a b lo hi =
  let s = max a lo
      e = min b hi
  in if s <= e then [(s, e)] else []

||| Exact UTF-8 byte-range sequences for inclusive Unicode scalar range
||| `[lo..hi]` (clamped to `0..0x10FFFF`, automatically excluding surrogates
||| `0xD800..0xDFFF`).
public export
scalarRangeToUtf8Ranges : Nat -> Nat -> List (List (Bits8, Bits8))
scalarRangeToUtf8Ranges lo hi =
  if lo > hi then []
  else
    let pieces =
          clampRange 0x0000 0x007f lo hi ++
          clampRange 0x0080 0x07ff lo hi ++
          clampRange 0x0800 0xd7ff lo hi ++
          clampRange 0xe000 0xffff lo hi ++
          clampRange 0x10000 0x10ffff lo hi
    in concatMap (\(s, e) => utf8SeqsSameLen s e) pieces

--------------------------------------------------------------------------------
-- Ergonomic Combinators
--------------------------------------------------------------------------------

public export
byte : Bits8 -> Rx
byte b = RxBytes (singleBS b)

public export
byteRange : Bits8 -> Bits8 -> Rx
byteRange lo hi = mkBytes (rangeBS lo hi)

public export
seqAll : List Rx -> Rx
seqAll = foldr mkSeq RxEps

public export
altAll : List Rx -> Rx
altAll = foldr mkAlt RxEmpty

public export
andAll : List Rx -> Rx
andAll = foldr mkAnd anyBytesStar

public export
lit : String -> Rx
lit s = seqAll (map byte (encodeStringUtf8 s))

byteRangeSeqToRx : List (Bits8, Bits8) -> Rx
byteRangeSeqToRx = seqAll . map (\(lo, hi) => byteRange lo hi)

||| Lowers any inclusive Unicode scalar range `[lo..hi]` into an exact UTF-8
||| byte-level `Rx` (surrogates automatically excluded).
public export
unicodeRange : Nat -> Nat -> Rx
unicodeRange lo hi = altAll (map byteRangeSeqToRx (scalarRangeToUtf8Ranges lo hi))

||| Matches any single ASCII byte `0x00..0x7F`.
public export
anyAscii : Rx
anyAscii = byteRange 0x00 0x7f

||| Exact RFC 3629 single valid UTF-8 Unicode scalar regex.
public export
anyUtf8 : Rx
anyUtf8 =
  altAll
    [ byteRange 0x00 0x7f
    , seqAll [byteRange 0xc2 0xdf, byteRange 0x80 0xbf]
    , seqAll [byte 0xe0, byteRange 0xa0 0xbf, byteRange 0x80 0xbf]
    , seqAll [byteRange 0xe1 0xec, byteRange 0x80 0xbf, byteRange 0x80 0xbf]
    , seqAll [byte 0xed, byteRange 0x80 0x9f, byteRange 0x80 0xbf]
    , seqAll [byteRange 0xee 0xef, byteRange 0x80 0xbf, byteRange 0x80 0xbf]
    , seqAll [byte 0xf0, byteRange 0x90 0xbf, byteRange 0x80 0xbf, byteRange 0x80 0xbf]
    , seqAll [byteRange 0xf1 0xf3, byteRange 0x80 0xbf, byteRange 0x80 0xbf, byteRange 0x80 0xbf]
    , seqAll [byte 0xf4, byteRange 0x80 0x8f, byteRange 0x80 0xbf, byteRange 0x80 0xbf]
    ]

||| Exact language of all well-formed UTF-8 byte strings (`anyUtf8*`).
public export
anyUtf8Star : Rx
anyUtf8Star = mkStar anyUtf8

||| Matches any single Unicode scalar appearing in `s`.
public export
oneOf : String -> Rx
oneOf s = altAll (map (\c => seqAll (map byte (encodeScalarUtf8 (cast (ord c))))) (unpack s))

insertSortedNat : Nat -> List Nat -> List Nat
insertSortedNat x [] = [x]
insertSortedNat x (y :: ys) =
  case compare x y of
    LT => x :: y :: ys
    EQ => y :: ys
    GT => y :: insertSortedNat x ys

complementScalarsFrom : Nat -> List Nat -> List (Nat, Nat)
complementScalarsFrom cursor [] =
  if cursor <= maxScalarNat then [(cursor, maxScalarNat)] else []
complementScalarsFrom cursor (x :: xs) =
  if x > maxScalarNat then
    if cursor <= maxScalarNat then [(cursor, maxScalarNat)] else []
  else if cursor < x then
    (cursor, minus x 1) :: complementScalarsFrom (S x) xs
  else
    complementScalarsFrom (max cursor (S x)) xs

||| Matches any single valid UTF-8 Unicode scalar NOT appearing in `s`
||| (lowered directly to a pure UTF-8 `Rx` without `RxNot`).
public export
noneOf : String -> Rx
noneOf s =
  let sortedCPs = foldl (\acc, c => insertSortedNat (cast (ord c)) acc) [] (unpack s)
      ranges = complementScalarsFrom 0 sortedCPs
  in altAll (map (\(lo, hi) => unicodeRange lo hi) ranges)

public export
digit : Rx
digit = byteRange 0x30 0x39

public export
alpha : Rx
alpha = mkAlt (byteRange 0x41 0x5a) (byteRange 0x61 0x7a)

public export
alnum : Rx
alnum = mkAlt alpha digit

public export
space : Rx
space = mkAlt (byteRange 0x09 0x0d) (byte 0x20)

public export
plus : Rx -> Rx
plus r = mkSeq r (mkStar r)

public export
opt : Rx -> Rx
opt r = mkAlt RxEps r

public export
repExact : Nat -> Rx -> Rx
repExact Z _ = RxEps
repExact (S k) r = mkSeq r (repExact k r)

hornerOpt : Nat -> Rx -> Rx
hornerOpt Z _ = RxEps
hornerOpt (S k) r = opt (mkSeq r (hornerOpt k r))

||| Bounded repetition `r{lo, hi}` (inclusive; empty language when `lo > hi`).
public export
repRange : Nat -> Nat -> Rx -> Rx
repRange lo hi r =
  if lo > hi then RxEmpty
  else mkSeq (repExact lo r) (hornerOpt (minus hi lo) r)

||| Unbounded lower-bounded repetition `r{lo,}`.
public export
repAtLeast : Nat -> Rx -> Rx
repAtLeast lo r = mkSeq (repExact lo r) (mkStar r)

||| General repetition `r{lo, maxOpt}`.
public export
repBounds : Nat -> Maybe Nat -> Rx -> Rx
repBounds lo Nothing r = repAtLeast lo r
repBounds lo (Just hi) r = repRange lo hi r

||| Set difference `a & ~b`.
public export
exclude : Rx -> Rx -> Rx
exclude a b = mkAnd a (mkNot b)

||| Valid-UTF-8 complement `anyUtf8Star & ~r`.
public export
notUtf8 : Rx -> Rx
notUtf8 r = mkAnd anyUtf8Star (mkNot r)

--------------------------------------------------------------------------------
-- Exact Brzozowski Derivatives
--------------------------------------------------------------------------------

||| Exact Brzozowski derivative of `r` with respect to byte `b`.
public export
deriv : Bits8 -> Rx -> Rx
deriv _ RxEmpty = RxEmpty
deriv _ RxEps = RxEmpty
deriv b (RxBytes bs) = if memberBS b bs then RxEps else RxEmpty
deriv b (RxSeq a r) =
  let headPart = mkSeq (deriv b a) r in
  if nullable a then mkAlt headPart (deriv b r) else headPart
deriv b (RxAlt a r) = mkAlt (deriv b a) (deriv b r)
deriv b (RxStar r) = mkSeq (deriv b r) (RxStar r)
deriv b (RxAnd a r) = mkAnd (deriv b a) (deriv b r)
deriv b (RxNot r) = mkNot (deriv b r)

public export
derivBytes : List Bits8 -> Rx -> Rx
derivBytes [] r = r
derivBytes (b :: bs) r = derivBytes bs (deriv b r)

public export
matchesBytes : Rx -> List Bits8 -> Bool
matchesBytes r bs = nullable (derivBytes bs r)

public export
matchesString : Rx -> String -> Bool
matchesString r s = matchesBytes r (encodeStringUtf8 s)

--------------------------------------------------------------------------------
-- Owens-Reppy-Turon Byte Equivalence-Class Partition & O(1) Lookup Table
--------------------------------------------------------------------------------

refineBlock : ByteSet -> ByteSet -> List ByteSet
refineBlock splitter blk =
  let inPart = interBS blk splitter
      outPart = diffBS blk splitter
  in if isEmptyBS inPart || isEmptyBS outPart
       then [blk]
       else [inPart, outPart]

refinePartition : ByteSet -> List ByteSet -> List ByteSet
refinePartition splitter = concatMap (refineBlock splitter)

wedgePartitions : List ByteSet -> List ByteSet -> List ByteSet
wedgePartitions p1 p2 =
  concatMap (\a => mapMaybe (\b => let c = interBS a b in if isEmptyBS c then Nothing else Just c) p2) p1

insertSortedBlock : ByteSet -> List ByteSet -> List ByteSet
insertSortedBlock blk [] = [blk]
insertSortedBlock blk (x :: xs) =
  let bLo = fromMaybe 255 (lowestByteBS blk)
      xLo = fromMaybe 255 (lowestByteBS x)
  in if bLo < xLo then blk :: x :: xs
     else if bLo == xLo && eqBS blk x then x :: xs
     else x :: insertSortedBlock blk xs

sortBlocksAsc : List ByteSet -> List ByteSet
sortBlocksAsc = foldl (\acc, blk => if isEmptyBS blk then acc else insertSortedBlock blk acc) []

derivSetRaw : Rx -> List ByteSet
derivSetRaw RxEmpty = [fullBS]
derivSetRaw RxEps = [fullBS]
derivSetRaw (RxBytes bs) =
  if isEmptyBS bs || isFullBS bs then [fullBS]
  else [bs, complBS bs]
derivSetRaw (RxSeq a b) =
  if nullable a then wedgePartitions (derivSetRaw a) (derivSetRaw b)
  else derivSetRaw a
derivSetRaw (RxAlt a b) = wedgePartitions (derivSetRaw a) (derivSetRaw b)
derivSetRaw (RxStar a) = derivSetRaw a
derivSetRaw (RxAnd a b) = wedgePartitions (derivSetRaw a) (derivSetRaw b)
derivSetRaw (RxNot a) = derivSetRaw a

||| Exact Owens-Reppy-Turon one-step derivative byte equivalence-class partition
||| for `r`, sorted ascending by lowest member byte.
public export
derivSet : Rx -> List ByteSet
derivSet r = sortBlocksAsc (derivSetRaw r)

||| Exact Owens-Reppy-Turon one-step byte equivalence-class partition across a
||| list of regular expressions.
public export
derivSets : List Rx -> List ByteSet
derivSets [] = [fullBS]
derivSets (r :: rs) = sortBlocksAsc (foldl (\acc, x => wedgePartitions acc (derivSetRaw x)) (derivSetRaw r) rs)

collectByteSetsAcc : Rx -> List ByteSet -> List ByteSet
collectByteSetsAcc RxEmpty acc = acc
collectByteSetsAcc RxEps acc = acc
collectByteSetsAcc (RxBytes bs) acc =
  if isEmptyBS bs || isFullBS bs then acc else bs :: acc
collectByteSetsAcc (RxSeq a b) acc = collectByteSetsAcc a (collectByteSetsAcc b acc)
collectByteSetsAcc (RxAlt a b) acc = collectByteSetsAcc a (collectByteSetsAcc b acc)
collectByteSetsAcc (RxStar a) acc = collectByteSetsAcc a acc
collectByteSetsAcc (RxAnd a b) acc = collectByteSetsAcc a (collectByteSetsAcc b acc)
collectByteSetsAcc (RxNot a) acc = collectByteSetsAcc a acc

||| Global byte minterm partition over `0..255` induced by every `ByteSet` leaf
||| reachable anywhere inside `rxs`, sorted ascending by lowest member byte.
public export
globalByteClasses : List Rx -> List ByteSet
globalByteClasses rxs =
  let leaves = foldl (\acc, r => collectByteSetsAcc r acc) [] rxs
      blocks = foldl (\blks, s => refinePartition s blks) [fullBS] leaves
  in sortBlocksAsc blocks

||| 4-way node for a depth-4 exact 256-entry O(1) lookup table over `Bits8`.
public export
data ByteLut4 a = MkLut4 a a a a

||| Pure O(1) 256-entry lookup table indexed by `Bits8` (4 radix-4 projections).
public export
record ByteTable a where
  constructor MkByteTable
  root : ByteLut4 (ByteLut4 (ByteLut4 (ByteLut4 a)))

pick4 : Bits8 -> ByteLut4 a -> a
pick4 idx (MkLut4 v0 v1 v2 v3) =
  if idx == 0 then v0
  else if idx == 1 then v1
  else if idx == 2 then v2
  else v3

public export
lookupByteTable : ByteTable a -> Bits8 -> a
lookupByteTable (MkByteTable t0) b =
  let t1 = pick4 (prim__shr_Bits8 b 6) t0
      t2 = pick4 (prim__shr_Bits8 b 4 .&. 3) t1
      t3 = pick4 (prim__shr_Bits8 b 2 .&. 3) t2
  in pick4 (b .&. 3) t3

buildLut1 : (Bits8 -> a) -> Bits8 -> ByteLut4 a
buildLut1 f base = MkLut4 (f base) (f (base + 1)) (f (base + 2)) (f (base + 3))

buildLut2 : (Bits8 -> a) -> Bits8 -> ByteLut4 (ByteLut4 a)
buildLut2 f base =
  MkLut4 (buildLut1 f base) (buildLut1 f (base + 4)) (buildLut1 f (base + 8)) (buildLut1 f (base + 12))

buildLut3 : (Bits8 -> a) -> Bits8 -> ByteLut4 (ByteLut4 (ByteLut4 a))
buildLut3 f base =
  MkLut4 (buildLut2 f base) (buildLut2 f (base + 16)) (buildLut2 f (base + 32)) (buildLut2 f (base + 48))

public export
buildByteTable : (Bits8 -> a) -> ByteTable a
buildByteTable f =
  MkByteTable
    (MkLut4 (buildLut3 f 0) (buildLut3 f 64) (buildLut3 f 128) (buildLut3 f 192))

||| Complete byte equivalence-class partition with canonical representatives and
||| a precomputed O(1) 256-entry `classOfByte` table.
public export
record BytePartition where
  constructor MkBytePartition
  classes : List ByteSet
  numClasses : Nat
  classReps : List Bits8
  lookupTable : ByteTable Bits8

findClassIdx : Bits8 -> Bits8 -> List ByteSet -> Bits8
findClassIdx _ _ [] = 0
findClassIdx idx b (bs :: rest) =
  if memberBS b bs then idx else findClassIdx (idx + 1) b rest

public export
buildPartition : List ByteSet -> BytePartition
buildPartition rawBlocks =
  let sorted = case sortBlocksAsc rawBlocks of
                 [] => [fullBS]
                 nonEmpty => nonEmpty
      reps = map (\bs => fromMaybe 0 (lowestByteBS bs)) sorted
      tbl = buildByteTable (\b => findClassIdx 0 b sorted)
  in MkBytePartition sorted (length sorted) reps tbl

||| Builds the global `BytePartition` for a list of regular expressions.
public export
partitionRx : List Rx -> BytePartition
partitionRx rxs = buildPartition (globalByteClasses rxs)

||| O(1) lookup mapping any byte `0..255` to its equivalence-class ID `0..numClasses-1`.
public export
classOfByte : BytePartition -> Bits8 -> Bits8
classOfByte part b = lookupByteTable part.lookupTable b

--------------------------------------------------------------------------------
-- Emptiness Checking (Structural + Bounded Derivative Worklist BFS)
--------------------------------------------------------------------------------

||| Fast structural emptiness check (exact for pure regexes without `RxAnd`/`RxNot`,
||| sound conservative under-approximation in the presence of Boolean operators).
public export
isDefinitelyEmpty : Rx -> Bool
isDefinitelyEmpty RxEmpty = True
isDefinitelyEmpty RxEps = False
isDefinitelyEmpty (RxBytes bs) = isEmptyBS bs
isDefinitelyEmpty (RxSeq a b) = isDefinitelyEmpty a || isDefinitelyEmpty b
isDefinitelyEmpty (RxAlt a b) = isDefinitelyEmpty a && isDefinitelyEmpty b
isDefinitelyEmpty (RxStar _) = False
isDefinitelyEmpty (RxAnd a b) = isDefinitelyEmpty a || isDefinitelyEmpty b
isDefinitelyEmpty (RxNot r) = isAnyStar r

hasBooleanOp : Rx -> Bool
hasBooleanOp RxEmpty = False
hasBooleanOp RxEps = False
hasBooleanOp (RxBytes _) = False
hasBooleanOp (RxSeq a b) = hasBooleanOp a || hasBooleanOp b
hasBooleanOp (RxAlt a b) = hasBooleanOp a || hasBooleanOp b
hasBooleanOp (RxStar r) = hasBooleanOp r
hasBooleanOp (RxAnd _ _) = True
hasBooleanOp (RxNot _) = True

enqueueNew : List Rx -> List Rx -> List Rx -> (List Rx, List Rx)
enqueueNew [] seen queue = (seen, queue)
enqueueNew (r :: rs) seen queue =
  if isDefinitelyEmpty r || memberSortedRx r seen
    then enqueueNew rs seen queue
    else enqueueNew rs (insertSortedRx r seen) (r :: queue)

bfsEmpty : Nat -> List Rx -> List Rx -> Maybe Bool
bfsEmpty _ _ [] = Just True
bfsEmpty Z _ (_ :: _) = Nothing
bfsEmpty (S fuel) seen (cur :: queue) =
  if nullable cur then Just False
  else
    let reps = mapMaybe lowestByteBS (derivSet cur)
        nextStates = map (\b => deriv b cur) reps
        (seen', queue') = enqueueNew nextStates seen queue
    in bfsEmpty fuel seen' queue'

||| Exact emptiness check up to `maxStates` derivative states.
||| Returns `Just True` iff `L(r) = ∅`, `Just False` iff `L(r) ≠ ∅`,
||| and `Nothing` if the state budget is exhausted on a complex Boolean regex.
public export
isEmptyRxBounded : Nat -> Rx -> Maybe Bool
isEmptyRxBounded maxStates r =
  if isDefinitelyEmpty r then Just True
  else if nullable r then Just False
  else if not (hasBooleanOp r) then Just False
  else bfsEmpty maxStates [r] [r]

||| Emptiness helper (exact for pure regexes and Boolean regexes up to 4096
||| derivative states; conservatively returns `False` if the budget is exceeded).
public export
isEmptyRx : Rx -> Bool
isEmptyRx r = fromMaybe False (isEmptyRxBounded 4096 r)
