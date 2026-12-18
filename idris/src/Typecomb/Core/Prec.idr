-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Partial-order precedence DAGs with unforgeable `AcyclicDag` witnesses,
||| precomputed transitive-closure reachability bitmatrices, associativity,
||| and asymmetric precedence specifications.
module Typecomb.Core.Prec

import public Data.Fin
import Data.List
import public Data.Vect
import public Decidable.Equality
import Typecomb.Compile.Graph
import public Typecomb.Core.BitMask
import public Typecomb.Core.Finite

%default total

------------------------------------------------------------------------------
-- Associativity & Incomparable-Precedence Policy
------------------------------------------------------------------------------

||| Operator associativity within a precedence group.
public export
data Assoc = LeftAssoc | RightAssoc | NonAssoc

public export
Eq Assoc where
  LeftAssoc  == LeftAssoc  = True
  RightAssoc == RightAssoc = True
  NonAssoc   == NonAssoc   = True
  LeftAssoc  == RightAssoc = False
  LeftAssoc  == NonAssoc   = False
  RightAssoc == LeftAssoc  = False
  RightAssoc == NonAssoc   = False
  NonAssoc   == LeftAssoc  = False
  NonAssoc   == RightAssoc = False

public export
Ord Assoc where
  compare LeftAssoc  LeftAssoc  = EQ
  compare LeftAssoc  RightAssoc = LT
  compare LeftAssoc  NonAssoc   = LT
  compare RightAssoc LeftAssoc  = GT
  compare RightAssoc RightAssoc = EQ
  compare RightAssoc NonAssoc   = LT
  compare NonAssoc   LeftAssoc  = GT
  compare NonAssoc   RightAssoc = GT
  compare NonAssoc   NonAssoc   = EQ

public export
DecEq Assoc where
  decEq LeftAssoc  LeftAssoc  = Yes Refl
  decEq RightAssoc RightAssoc = Yes Refl
  decEq NonAssoc   NonAssoc   = Yes Refl
  decEq LeftAssoc  RightAssoc = No (\case Refl impossible)
  decEq LeftAssoc  NonAssoc   = No (\case Refl impossible)
  decEq RightAssoc LeftAssoc  = No (\case Refl impossible)
  decEq RightAssoc NonAssoc   = No (\case Refl impossible)
  decEq NonAssoc   LeftAssoc  = No (\case Refl impossible)
  decEq NonAssoc   RightAssoc = No (\case Refl impossible)

public export
Show Assoc where
  show LeftAssoc  = "LeftAssoc"
  show RightAssoc = "RightAssoc"
  show NonAssoc   = "NonAssoc"

public export
Finite Assoc where
  card = 3
  toFin LeftAssoc  = FZ
  toFin RightAssoc = FS FZ
  toFin NonAssoc   = FS (FS FZ)
  fromFin FZ = LeftAssoc
  fromFin (FS FZ) = RightAssoc
  fromFin (FS (FS FZ)) = NonAssoc
  toFrom FZ = Refl
  toFrom (FS FZ) = Refl
  toFrom (FS (FS FZ)) = Refl
  fromTo LeftAssoc = Refl
  fromTo RightAssoc = Refl
  fromTo NonAssoc = Refl

||| How to treat two precedence groups incomparable in a partial-order DAG.
public export
data IncomparablePolicy = RejectIncomparable | AmbiguousIncomparable

public export
Eq IncomparablePolicy where
  RejectIncomparable    == RejectIncomparable    = True
  AmbiguousIncomparable == AmbiguousIncomparable = True
  RejectIncomparable    == AmbiguousIncomparable = False
  AmbiguousIncomparable == RejectIncomparable    = False

public export
DecEq IncomparablePolicy where
  decEq RejectIncomparable    RejectIncomparable    = Yes Refl
  decEq AmbiguousIncomparable AmbiguousIncomparable = Yes Refl
  decEq RejectIncomparable    AmbiguousIncomparable = No (\case Refl impossible)
  decEq AmbiguousIncomparable RejectIncomparable    = No (\case Refl impossible)

public export
Show IncomparablePolicy where
  show RejectIncomparable    = "RejectIncomparable"
  show AmbiguousIncomparable = "AmbiguousIncomparable"

public export
Finite IncomparablePolicy where
  card = 2
  toFin RejectIncomparable    = FZ
  toFin AmbiguousIncomparable = FS FZ
  fromFin FZ = RejectIncomparable
  fromFin (FS FZ) = AmbiguousIncomparable
  toFrom FZ = Refl
  toFrom (FS FZ) = Refl
  fromTo RejectIncomparable = Refl
  fromTo AmbiguousIncomparable = Refl

------------------------------------------------------------------------------
-- Precedence Edges & Infix Operator `tighter`
------------------------------------------------------------------------------

%prefix_record_projections off

||| Directed precedence edge asserting `tighter` binds more tightly than `looser`.
public export
record PrecEdge (g : Type) where
  constructor MkPrecEdge
  tighter : g
  looser  : g

%prefix_record_projections on

public export
Eq g => Eq (PrecEdge g) where
  MkPrecEdge t1 l1 == MkPrecEdge t2 l2 = t1 == t2 && l1 == l2

public export
Show g => Show (PrecEdge g) where
  show (MkPrecEdge t l) = show t ++ " tighter " ++ show l

public export
Functor PrecEdge where
  map f (MkPrecEdge t l) = MkPrecEdge (f t) (f l)

export infix 4 `tighter`

||| Construct a directed precedence edge: `a `tighter` b` means `a` binds tighter than `b`.
public export
tighter : g -> g -> PrecEdge g
tighter t l = MkPrecEdge t l

------------------------------------------------------------------------------
-- Unforgeable AcyclicDag Witness with Precomputed Transitive Closure Bitmatrix
------------------------------------------------------------------------------

||| Certified acyclic precedence partial-order DAG over closed finite group
||| vocabulary `g`, carrying its precomputed transitive-closure reachability
||| bitmatrix (`reach[a]` has bit `b` set iff `a` is strictly tighter than `b`).
|||
||| Constructor is module-private; the only way to obtain an `AcyclicDag g` is
||| through `buildPrecDag`, which runs `Graph.hasCycle`.
export
data AcyclicDag : (g : Type) -> (fin : Finite g) => Type where
  MkAcyclicDag :
    {0 g : Type} -> {auto fin : Finite g} ->
    (edges  : List (PrecEdge g)) ->
    (assocs : Vect (card @{fin}) Assoc) ->
    (reach  : Vect (card @{fin}) (BitMask (card @{fin}))) ->
    AcyclicDag g @{fin}

buildAdjFromEdges : {n : Nat} -> List (Fin n, Fin n) -> Fin n -> List (Fin n)
buildAdjFromEdges pairs v =
  mapMaybe (\(src, dst) => if src == v then Just dst else Nothing) pairs

||| Smart constructor validating acyclicity of `edges` over `Finite g`.
||| - On a cycle, returns `Left cyc` with a minimal directed cycle in `g`.
||| - On a valid DAG, returns `Right dag` with precomputed transitive closure
|||   reachability bitmatrix and tabulated associativities.
export
buildPrecDag : Finite g => List (PrecEdge g) -> (g -> Assoc) -> Either (List g) (AcyclicDag g)
buildPrecDag @{fin} edges assocFn =
  let finEdges : List (Fin (card @{fin}), Fin (card @{fin})) =
        map (\e => (toFin @{fin} e.tighter, toFin @{fin} e.looser)) edges
      adj = buildAdjFromEdges finEdges
  in case hasCycle (card @{fin}) adj of
       Just cyc => Left (map (fromFin @{fin}) cyc)
       Nothing =>
         let seeds : List (Fin (card @{fin}), BitMask (card @{fin})) =
               map (\(u, v) => (u, singleton {n = card @{fin}} v)) finEdges
             -- If u -> v and v reaches w, then u reaches w: propagate bits[v] into bits[u].
             flows : List (Fin (card @{fin}), Fin (card @{fin})) =
               map (\(u, v) => (v, u)) finEdges
             reach = fixpointBitSetsVect (card @{fin}) (card @{fin}) seeds flows
             assocs = map (assocFn . fromFin @{fin}) (allFinsVect (card @{fin}))
         in Right (MkAcyclicDag @{fin} edges assocs reach)

||| O(1) strict precedence test: `True` iff `a` is strictly tighter than `b`.
export
isTighter : Finite g => AcyclicDag g -> g -> g -> Bool
isTighter @{fin} (MkAcyclicDag _ _ reach) a b =
  member (toFin @{fin} b) (index (toFin @{fin} a) reach)

||| O(1) strict looser test: `True` iff `a` is strictly looser than `b`.
export
isLooser : Finite g => AcyclicDag g -> g -> g -> Bool
isLooser dag a b = isTighter dag b a

||| O(1) reflexive-transitive test: `True` iff `a` is tighter than or equal to `b`.
export
isTighterOrEq : Finite g => AcyclicDag g -> g -> g -> Bool
isTighterOrEq @{fin} dag a b =
  toFin @{fin} a == toFin @{fin} b || isTighter dag a b

||| O(1) comparability test in the partial order.
export
isComparable : Finite g => AcyclicDag g -> g -> g -> Bool
isComparable @{fin} dag a b =
  toFin @{fin} a == toFin @{fin} b || isTighter dag a b || isTighter dag b a

||| O(1) associativity lookup for group `a`.
export
assocOf : Finite g => AcyclicDag g -> g -> Assoc
assocOf @{fin} (MkAcyclicDag _ assocs _) a = index (toFin @{fin} a) assocs

||| Original edges used to construct this `AcyclicDag`.
export
dagEdges : Finite g => AcyclicDag g -> List (PrecEdge g)
dagEdges (MkAcyclicDag edges _ _) = edges

||| Precomputed `BitMask` of all groups strictly looser than `a`.
export
dagLooserMask : Finite g => AcyclicDag g -> g -> BitMask (card {t = g})
dagLooserMask @{fin} (MkAcyclicDag _ _ reach) a = index (toFin @{fin} a) reach

||| Full precomputed reachability bitmatrix (`index (toFin a)` = strictly looser groups).
export
dagReachMatrix : Finite g => AcyclicDag g -> Vect (card {t = g}) (BitMask (card {t = g}))
dagReachMatrix (MkAcyclicDag _ _ reach) = reach

------------------------------------------------------------------------------
-- Branch Precedence Specification
------------------------------------------------------------------------------

||| Precedence attachment of a single branch inside a precedence-disambiguated rule:
||| - `InGroup g`: symmetric precedence group `g` (left/right/non-assoc from DAG)
||| - `Asymmetric leftG rightG`: distinct left-corner and right-corner bounds
||| - `Closed`: atomic/delimited branch unaffected by outer operator precedence
public export
data PrecSpec : (g : Type) -> Type where
  InGroup    : (grp : g) -> PrecSpec g
  Asymmetric : (leftGrp : g) -> (rightGrp : g) -> PrecSpec g
  Closed     : PrecSpec g

public export
Functor PrecSpec where
  map f (InGroup g)        = InGroup (f g)
  map f (Asymmetric l r)   = Asymmetric (f l) (f r)
  map _ Closed             = Closed

public export
Eq g => Eq (PrecSpec g) where
  InGroup a == other = case other of
    InGroup b      => a == b
    Asymmetric _ _ => False
    Closed         => False
  Asymmetric l1 r1 == other = case other of
    Asymmetric l2 r2 => l1 == l2 && r1 == r2
    InGroup _        => False
    Closed           => False
  Closed == other = case other of
    Closed         => True
    InGroup _      => False
    Asymmetric _ _ => False

public export
Show g => Show (PrecSpec g) where
  show (InGroup g)      = "InGroup(" ++ show g ++ ")"
  show (Asymmetric l r) = "Asymmetric(" ++ show l ++ ", " ++ show r ++ ")"
  show Closed           = "Closed"
