-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed finite vocabularies and strongly-typed `Fin`-backed identifier
||| newtypes. Zero `String` identifiers exist in the typecomb core: every
||| token kind, grammar rule, automaton state, precedence group, and lexer mode
||| is indexed by its closed finite vocabulary.
module Typecomb.Core.Finite

import public Data.Fin
import Data.Fin.Split
import Data.Nat
import public Data.Vect
import public Decidable.Equality

%default total

------------------------------------------------------------------------------
-- Closed Finite Vocabulary Interface
------------------------------------------------------------------------------

||| A finite type in verified bijection with `Fin card`.
||| Both round-trip laws are quantity-`0` erased at runtime.
public export
interface Finite (0 t : Type) where
  card : Nat
  toFin : t -> Fin card
  fromFin : Fin card -> t
  0 toFrom : (i : Fin card) -> toFin (fromFin i) = i
  0 fromTo : (x : t) -> fromFin (toFin x) = x

||| Explicit cardinality accessor for a `Finite` type.
public export
cardinality : (0 t : Type) -> Finite t => Nat
cardinality t = card {t}

||| Convert a `Fin n` to a machine `Int`.
public export
finToInt : Fin n -> Int
finToInt i = cast (finToNat i)

||| Convert any `Finite` value to its dense machine `Int` index in `[0, card)`.
public export
toInt : Finite t => t -> Int
toInt x = finToInt (toFin x)

||| Enumerate every `Fin n` in ascending order `0, 1, ..., n - 1` as a `Vect`.
public export
allFinsVect : (n : Nat) -> Vect n (Fin n)
allFinsVect Z = []
allFinsVect (S k) = FZ :: map FS (allFinsVect k)

||| Enumerate every `Fin n` in ascending order `0, 1, ..., n - 1` as a `List`.
public export
allFinsList : (n : Nat) -> List (Fin n)
allFinsList n = toList (allFinsVect n)

||| Enumerate every inhabitant of a `Finite` type in canonical `Fin` order.
public export
allFiniteVect : Finite t => Vect (card {t}) t
allFiniteVect = map fromFin (allFinsVect (card {t}))

||| Enumerate every inhabitant of a `Finite` type as a `List`.
public export
allFinite : Finite t => List t
allFinite = map fromFin (allFinsList (card {t}))

||| Derived equality for any `Finite` type via its `Fin` bijection.
public export
finiteEq : Finite t => t -> t -> Bool
finiteEq x y = toFin x == toFin y

||| Derived total order for any `Finite` type via its `Fin` bijection.
public export
finiteCompare : Finite t => t -> t -> Ordering
finiteCompare x y = compare (toFin x) (toFin y)

||| Injectivity of `toFin`, derived from the erased `fromTo` law.
public export
0 toFinInjective : Finite t => {0 x, y : t} -> toFin x = toFin y -> x = y
toFinInjective {x} {y} eq =
  rewrite sym (fromTo x) in
  rewrite sym (fromTo y) in
  cong fromFin eq

||| Erased-proof decidability witness (`Yes0` and `No0` carry quantity-`0` proofs).
public export
data Dec0 : (0 p : Type) -> Type where
  Yes0 : (0 prf : p) -> Dec0 p
  No0  : (0 contra : Not p) -> Dec0 p

||| Derived erased-proof decidable equality for any `Finite` type.
public export
finiteDecEq : Finite t => (x, y : t) -> Dec0 (x = y)
finiteDecEq x y = case decEq (toFin x) (toFin y) of
  Yes eq    => Yes0 (toFinInjective eq)
  No contra => No0 (\eq => contra (cong toFin eq))

------------------------------------------------------------------------------
-- Standard Finite Instances
------------------------------------------------------------------------------

public export
Finite Void where
  card = 0
  toFin x = absurd x
  fromFin i = absurd i
  toFrom i = absurd i
  fromTo x = absurd x

public export
Finite () where
  card = 1
  toFin () = FZ
  fromFin FZ = ()
  toFrom FZ = Refl
  fromTo () = Refl

public export
Finite Bool where
  card = 2
  toFin False = FZ
  toFin True = FS FZ
  fromFin FZ = False
  fromFin (FS FZ) = True
  toFrom FZ = Refl
  toFrom (FS FZ) = Refl
  fromTo False = Refl
  fromTo True = Refl

public export
{n : Nat} -> Finite (Fin n) where
  card = n
  toFin i = i
  fromFin i = i
  toFrom _ = Refl
  fromTo _ = Refl

0 eitherToFrom : (Finite a, Finite b) =>
                 (i : Fin (card {t = a} + card {t = b})) ->
                 indexSum (bimap (toFin {t = a}) (toFin {t = b})
                            (bimap (fromFin {t = a}) (fromFin {t = b})
                              (splitSum {m = card {t = a}} {n = card {t = b}} i))) = i
eitherToFrom i with (splitSum {m = card {t = a}} {n = card {t = b}} i) proof eq
  eitherToFrom i | Left l =
    rewrite toFrom {t = a} l in
    trans (cong (indexSum {m = card {t = a}} {n = card {t = b}}) (sym eq))
          (indexOfSplitSumInverse {m = card {t = a}} {n = card {t = b}} i)
  eitherToFrom i | Right r =
    rewrite toFrom {t = b} r in
    trans (cong (indexSum {m = card {t = a}} {n = card {t = b}}) (sym eq))
          (indexOfSplitSumInverse {m = card {t = a}} {n = card {t = b}} i)

0 eitherFromTo : (Finite a, Finite b) =>
                 (x : Either a b) ->
                 bimap (fromFin {t = a}) (fromFin {t = b})
                   (splitSum {m = card {t = a}} {n = card {t = b}}
                     (indexSum (bimap (toFin {t = a}) (toFin {t = b}) x))) = x
eitherFromTo (Left aVal) =
  rewrite splitSumOfWeakenN {m = card {t = a}} {n = card {t = b}} (toFin aVal) in
  cong Left (fromTo aVal)
eitherFromTo (Right bVal) =
  rewrite splitSumOfShift {m = card {t = a}} {n = card {t = b}} (toFin bVal) in
  cong Right (fromTo bVal)

public export
(Finite a, Finite b) => Finite (Either a b) where
  card = card {t = a} + card {t = b}
  toFin x = indexSum {m = card {t = a}} (bimap toFin toFin x)
  fromFin i = bimap fromFin fromFin (splitSum {m = card {t = a}} {n = card {t = b}} i)
  toFrom = eitherToFrom
  fromTo = eitherFromTo

------------------------------------------------------------------------------
-- Token Role
------------------------------------------------------------------------------

||| Whether a token kind participates in syntax parsing (`Parse`) or is
||| skipped as trivia/whitespace/comments (`Skip`).
public export
data TokRole = Parse | Skip

public export
Eq TokRole where
  Parse == Parse = True
  Skip  == Skip  = True
  Parse == Skip  = False
  Skip  == Parse = False

public export
Ord TokRole where
  compare Parse Parse = EQ
  compare Parse Skip  = LT
  compare Skip  Parse = GT
  compare Skip  Skip  = EQ

public export
DecEq TokRole where
  decEq Parse Parse = Yes Refl
  decEq Skip  Skip  = Yes Refl
  decEq Parse Skip  = No (\case Refl impossible)
  decEq Skip  Parse = No (\case Refl impossible)

public export
Show TokRole where
  show Parse = "Parse"
  show Skip  = "Skip"

public export
Finite TokRole where
  card = 2
  toFin Parse = FZ
  toFin Skip  = FS FZ
  fromFin FZ = Parse
  fromFin (FS FZ) = Skip
  toFrom FZ = Refl
  toFrom (FS FZ) = Refl
  fromTo Parse = Refl
  fromTo Skip  = Refl

------------------------------------------------------------------------------
-- Strongly-Typed Fin-Backed Identifier Newtypes
------------------------------------------------------------------------------

||| Uniform projection from any strongly-typed `Fin`-backed ID namespace.
public export
interface FinId (id : Nat -> Type) where
  finOf : {0 n : Nat} -> id n -> Fin n
  intOf : {0 n : Nat} -> id n -> Int
  intOf x = finToInt (finOf x)
  natOf : {0 n : Nat} -> id n -> Nat
  natOf x = finToNat (finOf x)

||| Dense typed token identifier in `[0, n)`.
public export
data TokId : (n : Nat) -> Type where
  MkTokId : Fin n -> TokId n

||| Dense typed grammar rule identifier in `[0, n)`.
public export
data RuleId : (n : Nat) -> Type where
  MkRuleId : Fin n -> RuleId n

||| Dense typed parser automaton state identifier in `[0, n)`.
public export
data StateId : (n : Nat) -> Type where
  MkStateId : Fin n -> StateId n

||| Dense typed rule-branch identifier in `[0, n)`.
public export
data BranchId : (n : Nat) -> Type where
  MkBranchId : Fin n -> BranchId n

||| Dense typed GLL/SPPF grammar slot identifier in `[0, n)`.
public export
data SlotId : (n : Nat) -> Type where
  MkSlotId : Fin n -> SlotId n

||| Dense typed lexer DFA state identifier in `[0, n)`.
public export
data DfaState : (n : Nat) -> Type where
  MkDfaState : Fin n -> DfaState n

||| Dense typed precedence group identifier in `[0, n)`.
public export
data GroupId : (n : Nat) -> Type where
  MkGroupId : Fin n -> GroupId n

||| Dense typed lexer mode identifier in `[0, n)`.
public export
data ModeId : (n : Nat) -> Type where
  MkModeId : Fin n -> ModeId n

-- FinId instances

public export
FinId TokId where
  finOf (MkTokId i) = i

public export
FinId RuleId where
  finOf (MkRuleId i) = i

public export
FinId StateId where
  finOf (MkStateId i) = i

public export
FinId BranchId where
  finOf (MkBranchId i) = i

public export
FinId SlotId where
  finOf (MkSlotId i) = i

public export
FinId DfaState where
  finOf (MkDfaState i) = i

public export
FinId GroupId where
  finOf (MkGroupId i) = i

public export
FinId ModeId where
  finOf (MkModeId i) = i

-- Eq instances

public export
Eq (TokId n) where
  MkTokId a == MkTokId b = a == b

public export
Eq (RuleId n) where
  MkRuleId a == MkRuleId b = a == b

public export
Eq (StateId n) where
  MkStateId a == MkStateId b = a == b

public export
Eq (BranchId n) where
  MkBranchId a == MkBranchId b = a == b

public export
Eq (SlotId n) where
  MkSlotId a == MkSlotId b = a == b

public export
Eq (DfaState n) where
  MkDfaState a == MkDfaState b = a == b

public export
Eq (GroupId n) where
  MkGroupId a == MkGroupId b = a == b

public export
Eq (ModeId n) where
  MkModeId a == MkModeId b = a == b

-- Ord instances

public export
Ord (TokId n) where
  compare (MkTokId a) (MkTokId b) = compare a b

public export
Ord (RuleId n) where
  compare (MkRuleId a) (MkRuleId b) = compare a b

public export
Ord (StateId n) where
  compare (MkStateId a) (MkStateId b) = compare a b

public export
Ord (BranchId n) where
  compare (MkBranchId a) (MkBranchId b) = compare a b

public export
Ord (SlotId n) where
  compare (MkSlotId a) (MkSlotId b) = compare a b

public export
Ord (DfaState n) where
  compare (MkDfaState a) (MkDfaState b) = compare a b

public export
Ord (GroupId n) where
  compare (MkGroupId a) (MkGroupId b) = compare a b

public export
Ord (ModeId n) where
  compare (MkModeId a) (MkModeId b) = compare a b

-- DecEq instances

public export
DecEq (TokId n) where
  decEq (MkTokId a) (MkTokId b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

public export
DecEq (RuleId n) where
  decEq (MkRuleId a) (MkRuleId b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

public export
DecEq (StateId n) where
  decEq (MkStateId a) (MkStateId b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

public export
DecEq (BranchId n) where
  decEq (MkBranchId a) (MkBranchId b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

public export
DecEq (SlotId n) where
  decEq (MkSlotId a) (MkSlotId b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

public export
DecEq (DfaState n) where
  decEq (MkDfaState a) (MkDfaState b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

public export
DecEq (GroupId n) where
  decEq (MkGroupId a) (MkGroupId b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

public export
DecEq (ModeId n) where
  decEq (MkModeId a) (MkModeId b) = case decEq a b of
    Yes Refl  => Yes Refl
    No contra => No (\case Refl => contra Refl)

-- Finite instances for ID newtypes

public export
{n : Nat} -> Finite (TokId n) where
  card = n
  toFin (MkTokId i) = i
  fromFin i = MkTokId i
  toFrom _ = Refl
  fromTo (MkTokId _) = Refl

public export
{n : Nat} -> Finite (RuleId n) where
  card = n
  toFin (MkRuleId i) = i
  fromFin i = MkRuleId i
  toFrom _ = Refl
  fromTo (MkRuleId _) = Refl

public export
{n : Nat} -> Finite (StateId n) where
  card = n
  toFin (MkStateId i) = i
  fromFin i = MkStateId i
  toFrom _ = Refl
  fromTo (MkStateId _) = Refl

public export
{n : Nat} -> Finite (BranchId n) where
  card = n
  toFin (MkBranchId i) = i
  fromFin i = MkBranchId i
  toFrom _ = Refl
  fromTo (MkBranchId _) = Refl

public export
{n : Nat} -> Finite (SlotId n) where
  card = n
  toFin (MkSlotId i) = i
  fromFin i = MkSlotId i
  toFrom _ = Refl
  fromTo (MkSlotId _) = Refl

public export
{n : Nat} -> Finite (DfaState n) where
  card = n
  toFin (MkDfaState i) = i
  fromFin i = MkDfaState i
  toFrom _ = Refl
  fromTo (MkDfaState _) = Refl

public export
{n : Nat} -> Finite (GroupId n) where
  card = n
  toFin (MkGroupId i) = i
  fromFin i = MkGroupId i
  toFrom _ = Refl
  fromTo (MkGroupId _) = Refl

public export
{n : Nat} -> Finite (ModeId n) where
  card = n
  toFin (MkModeId i) = i
  fromFin i = MkModeId i
  toFrom _ = Refl
  fromTo (MkModeId _) = Refl
