-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Packed 64-bit word bitsets (`BitMask n`) with a single-register `SmallMask`
||| fast path for sets of cardinality `n <= 64`, 64-bit SWAR popcount, and
||| quantity-`0` erased proof predicates (`Disjoint`, `NotBothTrue`, `Subset`)
||| plus unforgeable `DisjointProof` witnesses.
module Typecomb.Core.BitMask

import public Data.Bits
import public Data.Fin
import Data.List
import Data.Nat
import Data.SnocList
import public Data.Vect
import public Decidable.Equality
import public Typecomb.Core.Finite

%default total

------------------------------------------------------------------------------
-- Word Layout & 64-bit SWAR Popcount
------------------------------------------------------------------------------

||| Number of 64-bit words required to store `n` bits.
public export
wordCount : Nat -> Nat
wordCount Z = 0
wordCount (S k) = S (divNatNZ k 64 ItIsSucc)

||| Branchless 64-bit SWAR population count in one register.
public export
popCount64 : Bits64 -> Bits64
popCount64 x0 =
  let x1 = x0 - prim__and_Bits64 (prim__shr_Bits64 x0 1) 0x5555555555555555
      x2 = prim__and_Bits64 x1 0x3333333333333333
           + prim__and_Bits64 (prim__shr_Bits64 x1 2) 0x3333333333333333
      x3 = prim__and_Bits64 (x2 + prim__shr_Bits64 x2 4) 0x0f0f0f0f0f0f0f0f
  in prim__shr_Bits64 (x3 * 0x0101010101010101) 56

public export
bit64 : Nat -> Bits64
bit64 k = prim__shl_Bits64 1 (cast (modNatNZ k 64 ItIsSucc))

public export
not64 : Bits64 -> Bits64
not64 w = prim__xor_Bits64 0xffffffffffffffff w

public export
tailWordMask : Nat -> Bits64
tailWordMask Z = 0
tailWordMask n =
  let rem = modNatNZ n 64 ItIsSucc
  in if rem == 0 then 0xffffffffffffffff else prim__shl_Bits64 1 (cast rem) - 1

------------------------------------------------------------------------------
-- Packed BitMask Representation (1-word fast path + multi-word fallback)
------------------------------------------------------------------------------

||| Packed 64-bit word bitset over `Fin n`.
||| Invariant:
||| - `SmallMask w` stores word 0 in `w` and implicitly has 0 in all words >= 1.
|||   For `n <= 64`, every operation stays in `SmallMask` (one unboxed `Bits64`).
||| - `BigMask ws` stores all `wordCount n` 64-bit words with bits `>= n` clear.
public export
data BitMask : (n : Nat) -> Type where
  SmallMask : (w : Bits64) -> BitMask n
  BigMask   : (ws : Vect (wordCount n) Bits64) -> BitMask n

public export
allZeroVect : Vect k Bits64 -> Bool
allZeroVect [] = True
allZeroVect (w :: ws) = (w == 0) && allZeroVect ws

public export
headOrZero : Vect k Bits64 -> Bits64
headOrZero [] = 0
headOrZero (w :: _) = w

public export
eqSmallVect : Bits64 -> Vect k Bits64 -> Bool
eqSmallVect a [] = a == 0
eqSmallVect a (b :: bs) = (a == b) && allZeroVect bs

public export
orHeadVect : Bits64 -> Vect k Bits64 -> Vect k Bits64
orHeadVect _ [] = []
orHeadVect a (b :: bs) = prim__or_Bits64 a b :: bs

public export
diffHeadVect : Vect k Bits64 -> Bits64 -> Vect k Bits64
diffHeadVect [] _ = []
diffHeadVect (a :: as) b = prim__and_Bits64 a (not64 b) :: as

public export
subsetVectSmall : Vect k Bits64 -> Bits64 -> Bool
subsetVectSmall [] _ = True
subsetVectSmall (a :: as) b = (prim__and_Bits64 a (not64 b) == 0) && allZeroVect as

public export
padWord0 : (k : Nat) -> Bits64 -> Vect k Bits64
padWord0 Z _ = []
padWord0 (S j) w = w :: replicate j 0

public export
maskTailVect : Vect k Bits64 -> Bits64 -> Vect k Bits64
maskTailVect [] _ = []
maskTailVect [w] m = [prim__and_Bits64 w m]
maskTailVect (w :: w2 :: rest) m = w :: maskTailVect (w2 :: rest) m

public export
Eq (BitMask n) where
  SmallMask a == SmallMask b = a == b
  SmallMask a == BigMask bs  = eqSmallVect a bs
  BigMask as  == SmallMask b = eqSmallVect b as
  BigMask as  == BigMask bs  = as == bs

------------------------------------------------------------------------------
-- Construction
------------------------------------------------------------------------------

||| Empty bitset (always a single 0 word).
public export
emptyMask : BitMask n
emptyMask = SmallMask 0

public export
mkBigSingleton : (nw : Nat) -> (targetWord : Nat) -> (mask : Bits64) -> Vect nw Bits64
mkBigSingleton Z _ _ = []
mkBigSingleton (S k) Z mask = mask :: replicate k 0
mkBigSingleton (S k) (S tw) mask = 0 :: mkBigSingleton k tw mask

||| Singleton bitset containing only `i : Fin n`.
public export
singleton : {n : Nat} -> Fin n -> BitMask n
singleton {n} i =
  let k = finToNat i
  in if k < 64
       then SmallMask (prim__shl_Bits64 1 (cast k))
       else BigMask (mkBigSingleton (wordCount n) (divNatNZ k 64 ItIsSucc) (bit64 k))

||| Alias for `singleton`.
public export
fromFin : {n : Nat} -> Fin n -> BitMask n
fromFin = singleton

||| Singleton bitset from any `Finite` element.
public export
fromFinite : Finite t => t -> BitMask (card {t})
fromFinite x = singleton (toFin x)

public export
allWordsVect : (nw : Nat) -> (lastMask : Bits64) -> Vect nw Bits64
allWordsVect Z _ = []
allWordsVect (S Z) lastMask = [lastMask]
allWordsVect (S (S k)) lastMask = 0xffffffffffffffff :: allWordsVect (S k) lastMask

||| Universal bitset with all `n` valid bits `[0, n)` set and trailing bits clear.
public export
fullMask : {n : Nat} -> BitMask n
fullMask {n} =
  if n <= 64
    then SmallMask (tailWordMask n)
    else BigMask (allWordsVect (wordCount n) (tailWordMask n))

||| Extract the packed words as a `Vect (wordCount n) Bits64`.
public export
toWords : {n : Nat} -> BitMask n -> Vect (wordCount n) Bits64
toWords {n} (SmallMask w) = padWord0 (wordCount n) w
toWords (BigMask ws) = ws

||| Construct a `BitMask n` from a word vector, using `SmallMask` when `n <= 64`.
public export
fromWords : {n : Nat} -> Vect (wordCount n) Bits64 -> BitMask n
fromWords {n} ws =
  let tm = tailWordMask n
  in if n <= 64
       then SmallMask (prim__and_Bits64 (headOrZero ws) tm)
       else BigMask (maskTailVect ws tm)

------------------------------------------------------------------------------
-- Set Operations (O(1) single-word fast path, O(words) multi-word)
------------------------------------------------------------------------------

||| Bitwise union (`m1 ∪ m2`).
public export
union : BitMask n -> BitMask n -> BitMask n
union (SmallMask a) (SmallMask b) = SmallMask (prim__or_Bits64 a b)
union (SmallMask a) (BigMask bs)  = BigMask (orHeadVect a bs)
union (BigMask as)  (SmallMask b) = BigMask (orHeadVect b as)
union (BigMask as)  (BigMask bs)  = BigMask (zipWith prim__or_Bits64 as bs)

||| Build a `BitMask n` from a list of `Fin n` elements.
public export
fromList : {n : Nat} -> List (Fin n) -> BitMask n
fromList = foldl (\acc, i => union acc (singleton i)) emptyMask

||| Build a `BitMask (card {t})` from a list of `Finite` elements.
public export
fromFiniteList : Finite t => List t -> BitMask (card {t})
fromFiniteList = foldl (\acc, x => union acc (fromFinite x)) emptyMask

||| Bitwise intersection (`m1 ∩ m2`).
public export
intersect : BitMask n -> BitMask n -> BitMask n
intersect (SmallMask a) (SmallMask b) = SmallMask (prim__and_Bits64 a b)
intersect (SmallMask a) (BigMask bs)  = SmallMask (prim__and_Bits64 a (headOrZero bs))
intersect (BigMask as)  (SmallMask b) = SmallMask (prim__and_Bits64 (headOrZero as) b)
intersect (BigMask as)  (BigMask bs)  = BigMask (zipWith prim__and_Bits64 as bs)

||| Bitwise difference (`m1 \ m2`).
public export
diff : BitMask n -> BitMask n -> BitMask n
diff (SmallMask a) (SmallMask b) = SmallMask (prim__and_Bits64 a (not64 b))
diff (SmallMask a) (BigMask bs)  = SmallMask (prim__and_Bits64 a (not64 (headOrZero bs)))
diff (BigMask as)  (SmallMask b) = BigMask (diffHeadVect as b)
diff (BigMask as)  (BigMask bs)  = BigMask (zipWith (\a, b => prim__and_Bits64 a (not64 b)) as bs)

||| Bitwise complement within `[0, n)` (all bits `>= n` remain clear).
public export
complement : {n : Nat} -> BitMask n -> BitMask n
complement {n} m = diff (fullMask {n}) m

public export
wordAt : Vect k Bits64 -> Nat -> Bits64
wordAt [] _ = 0
wordAt (w :: _) Z = w
wordAt (_ :: ws) (S i) = wordAt ws i

||| O(1) membership test for `Fin n`.
public export
member : Fin n -> BitMask n -> Bool
member i (SmallMask w) =
  let k = finToNat i
  in if k < 64 then prim__and_Bits64 w (prim__shl_Bits64 1 (cast k)) /= 0 else False
member i (BigMask ws) =
  let k = finToNat i
      w = wordAt ws (divNatNZ k 64 ItIsSucc)
  in prim__and_Bits64 w (bit64 k) /= 0

||| O(1) membership test for any `Finite` element.
public export
memberFinite : Finite t => t -> BitMask (card {t}) -> Bool
memberFinite x m = member (toFin x) m

||| True iff no bits are set.
public export
isEmpty : BitMask n -> Bool
isEmpty (SmallMask w) = w == 0
isEmpty (BigMask ws) = allZeroVect ws

public export
disjointVect : Vect k Bits64 -> Vect k Bits64 -> Bool
disjointVect [] [] = True
disjointVect (a :: as) (b :: bs) = (prim__and_Bits64 a b == 0) && disjointVect as bs

||| True iff `m1 ∩ m2 = ∅`.
public export
isDisjoint : BitMask n -> BitMask n -> Bool
isDisjoint (SmallMask a) (SmallMask b) = prim__and_Bits64 a b == 0
isDisjoint (SmallMask a) (BigMask bs)  = prim__and_Bits64 a (headOrZero bs) == 0
isDisjoint (BigMask as)  (SmallMask b) = prim__and_Bits64 (headOrZero as) b == 0
isDisjoint (BigMask as)  (BigMask bs)  = disjointVect as bs

public export
subsetVect : Vect k Bits64 -> Vect k Bits64 -> Bool
subsetVect [] [] = True
subsetVect (a :: as) (b :: bs) = (prim__and_Bits64 a (not64 b) == 0) && subsetVect as bs

||| True iff `m1 ⊆ m2`.
public export
isSubset : BitMask n -> BitMask n -> Bool
isSubset (SmallMask a) (SmallMask b) = prim__and_Bits64 a (not64 b) == 0
isSubset (SmallMask a) (BigMask bs)  = prim__and_Bits64 a (not64 (headOrZero bs)) == 0
isSubset (BigMask as)  (SmallMask b) = subsetVectSmall as b
isSubset (BigMask as)  (BigMask bs)  = subsetVect as bs

popCountVect : Vect k Bits64 -> Nat -> Nat
popCountVect [] acc = acc
popCountVect (w :: ws) acc = popCountVect ws (acc + cast (popCount64 w))

||| Population count (number of set bits) using 64-bit SWAR popcount.
public export
popCount : BitMask n -> Nat
popCount (SmallMask w) = cast (popCount64 w)
popCount (BigMask ws) = popCountVect ws 0

------------------------------------------------------------------------------
-- Iteration & Enumeration (skipping zero 64-bit words in O(1))
------------------------------------------------------------------------------

foldWordBits : {n : Nat} -> (acc -> Fin n -> acc) -> (base : Nat) ->
               (word : Bits64) -> (left : Nat) -> acc -> acc
foldWordBits _ _ _ Z acc = acc
foldWordBits {n} f base word (S left) acc =
  if word == 0
    then acc
    else
      let acc' = if prim__and_Bits64 word 1 /= 0
                   then case natToFin base n of
                          Just idx => f acc idx
                          Nothing  => acc
                   else acc
      in foldWordBits f (S base) (prim__shr_Bits64 word 1) left acc'

foldWords : {n : Nat} -> (acc -> Fin n -> acc) -> (base : Nat) ->
            Vect k Bits64 -> acc -> acc
foldWords _ _ [] acc = acc
foldWords f base (w :: ws) acc =
  let acc' = if w == 0 then acc else foldWordBits f base w 64 acc
  in foldWords f (base + 64) ws acc'

||| Left fold over all set bits in ascending order.
public export
foldSetBits : {n : Nat} -> (acc -> Fin n -> acc) -> acc -> BitMask n -> acc
foldSetBits f acc (SmallMask w) =
  if w == 0 then acc else foldWordBits f 0 w 64 acc
foldSetBits f acc (BigMask ws) = foldWords f 0 ws acc

forEachWordBits : {n : Nat} -> Monad m => (Fin n -> m ()) -> (base : Nat) ->
                  (word : Bits64) -> (left : Nat) -> m ()
forEachWordBits _ _ _ Z = pure ()
forEachWordBits {n} f base word (S left) =
  if word == 0
    then pure ()
    else do
      when (prim__and_Bits64 word 1 /= 0) $
        case natToFin base n of
          Just idx => f idx
          Nothing  => pure ()
      forEachWordBits f (S base) (prim__shr_Bits64 word 1) left

forEachWords : {n : Nat} -> Monad m => (Fin n -> m ()) -> (base : Nat) ->
               Vect k Bits64 -> m ()
forEachWords _ _ [] = pure ()
forEachWords f base (w :: ws) = do
  when (w /= 0) (forEachWordBits f base w 64)
  forEachWords f (base + 64) ws

||| Run a monadic action for every set bit in ascending order, skipping zero words.
public export
forEachSetBit : {n : Nat} -> Monad m => BitMask n -> (Fin n -> m ()) -> m ()
forEachSetBit (SmallMask w) f =
  if w == 0 then pure () else forEachWordBits f 0 w 64
forEachSetBit (BigMask ws) f = forEachWords f 0 ws

||| List all set bits in ascending order.
public export
toFins : {n : Nat} -> BitMask n -> List (Fin n)
toFins m = foldSetBits (:<) [<] m <>> []

||| List all set elements of a `Finite` type in canonical ascending order.
public export
toFiniteList : Finite t => BitMask (card {t}) -> List t
toFiniteList m = map fromFin (toFins m)

------------------------------------------------------------------------------
-- Erased Proof Predicates & Unforgeable Witnesses
------------------------------------------------------------------------------

||| Erased proposition that two bitsets are disjoint.
public export
0 Disjoint : BitMask n -> BitMask n -> Type
Disjoint m1 m2 = (isDisjoint m1 m2 = True)

||| Erased proposition that two booleans are not both `True`.
public export
0 NotBothTrue : Bool -> Bool -> Type
NotBothTrue b1 b2 = ((b1 && b2) = False)

||| Erased proposition that `m1` is a subset of `m2`.
public export
0 Subset : BitMask n -> BitMask n -> Type
Subset m1 m2 = (isSubset m1 m2 = True)

||| Decision procedure for `Disjoint m1 m2`.
public export
decDisjoint : (m1, m2 : BitMask n) -> Dec (Disjoint m1 m2)
decDisjoint m1 m2 = decEq (isDisjoint m1 m2) True

||| Decision procedure for `NotBothTrue b1 b2`.
public export
decNotBothTrue : (b1, b2 : Bool) -> Dec (NotBothTrue b1 b2)
decNotBothTrue b1 b2 = decEq (b1 && b2) False

||| Decision procedure for `Subset m1 m2`.
public export
decSubset : (m1, m2 : BitMask n) -> Dec (Subset m1 m2)
decSubset m1 m2 = decEq (isSubset m1 m2) True

||| Unforgeable witness that `m1` and `m2` are disjoint.
||| Constructor is module-private; construct via `proveDisjoint`.
export
data DisjointProof : (0 m1, m2 : BitMask n) -> Type where
  MkDisjointProof : (0 ok : Disjoint m1 m2) -> DisjointProof m1 m2

||| Smart constructor certifying disjointness of two `BitMask`s.
export
proveDisjoint : (m1, m2 : BitMask n) -> Maybe (DisjointProof m1 m2)
proveDisjoint m1 m2 = case decDisjoint m1 m2 of
  Yes prf => Just (MkDisjointProof prf)
  No _    => Nothing

||| Extract the erased `Disjoint m1 m2` proof from a certified `DisjointProof`.
public export
0 disjointWitness : DisjointProof m1 m2 -> Disjoint m1 m2
disjointWitness (MkDisjointProof ok) = ok
