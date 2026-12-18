-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total, single-pass symbolic Boolean-derivative lexer DFA compiler.
|||
||| Compiles a closed `Finite tok` lexer specification (`LexSpec`) into a
||| minimal flat-table `CompiledDfa` in one pipeline:
|||   1. Owens-Reppy-Turon global byte equivalence-class partitioning (`partitionRx`).
|||   2. Per-token symbolic Brzozowski derivative DFA construction, reverse-BFS
|||      zombie pruning, and Hopcroft partition refinement (with fail-closed
|||      `EmptyTokenRegex` detection for nullable or empty-language tokens).
|||   3. Sparse active-token synchronous product DFA construction directly over
|||      minimized individual DFAs — computing exact `coAccept`, Schrödinger
|||      `overlapMask`, and `shadowed` witnesses — followed by combined Hopcroft
|||      minimization and immediate discard of individual DFAs.
|||   4. Exact ZipLex maximal-munch token-merge bitmatrix (`canMerge`).
|||   5. Per-state lazy-reps non-accepting cycle analysis (`inNonAccCycle`) via
|||      `Typecomb.Compile.Graph.tarjanScc`.
|||   6. Scanner fast-path metadata: per-state `selfLoopAscii`, exact
|||      `SwarSelfLoop` classification, and `<= 8`-byte little-endian packed
|||      `ConstLiteral` keywords.
module Typecomb.Lex.Dfa

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.Vect
import Typecomb.Compile.Graph
import Typecomb.Core.BitMask
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Lex.Rx

%default total

--------------------------------------------------------------------------------
-- Public Lexer Specification Types
--------------------------------------------------------------------------------

||| Declaration of a single token kind in a closed lexer specification.
public export
record TokenDecl (tok : Type) where
  constructor MkTokenDecl
  kind    : tok
  rx      : Rx
  overlap : Bool

||| Closed lexer specification over a `Finite` token vocabulary with explicit
||| priority ordering (`priority` index 0 = highest priority) and a total
||| declaration function covering every constructor of `tok`.
public export
record LexSpec (tok : Type) {auto fin : Finite tok} (role : tok -> TokRole) where
  constructor MkLexSpec
  priority : Vect (card {t = tok} @{fin}) tok
  decls    : (t : tok) -> TokenDecl tok

||| Smart constructor for a standard (non-overlapping) `LexSpec`.
public export
lexSpec : {0 tok : Type} -> Finite tok => {0 role : tok -> TokRole} ->
          (order : Vect (card {t = tok}) tok) ->
          (tok -> Rx) ->
          LexSpec tok role
lexSpec order mkRx = MkLexSpec order (\t => MkTokenDecl t (mkRx t) False)

||| Smart constructor for a `LexSpec` supporting Schrödinger (`overlap = True`) tokens.
public export
lexSpecWithOverlap : {0 tok : Type} -> Finite tok => {0 role : tok -> TokRole} ->
                     (order : Vect (card {t = tok}) tok) ->
                     (tok -> (Rx, Bool)) ->
                     LexSpec tok role
lexSpecWithOverlap order mkDecl =
  MkLexSpec order (\t => let (r, ov) = mkDecl t in MkTokenDecl t r ov)

--------------------------------------------------------------------------------
-- Public Scanner Metadata & Compiled Flat-Table DFA
--------------------------------------------------------------------------------

||| Exact classification of a DFA state's ASCII (`0x00..0x7F`) self-loop byte
||| set for 8-byte SWAR (`getBits64`) fast-skip loop emission.
public export
data SwarSelfLoop
  = SwarNone
  | SwarRange Bits8 Bits8
  | SwarRangeExcept Bits8 Bits8 Bits8 (Maybe Bits8)
  | SwarSpace ByteSet
  | SwarIdent Bool
  | SwarBitSet ByteSet

public export
Eq SwarSelfLoop where
  SwarNone == other = case other of
    SwarNone                  => True
    SwarRange _ _             => False
    SwarRangeExcept _ _ _ _   => False
    SwarSpace _               => False
    SwarIdent _               => False
    SwarBitSet _              => False
  SwarRange l1 h1 == other = case other of
    SwarRange l2 h2           => l1 == l2 && h1 == h2
    SwarNone                  => False
    SwarRangeExcept _ _ _ _   => False
    SwarSpace _               => False
    SwarIdent _               => False
    SwarBitSet _              => False
  SwarRangeExcept l1 h1 e1 m1 == other = case other of
    SwarRangeExcept l2 h2 e2 m2 => l1 == l2 && h1 == h2 && e1 == e2 && m1 == m2
    SwarNone                    => False
    SwarRange _ _               => False
    SwarSpace _                 => False
    SwarIdent _                 => False
    SwarBitSet _                => False
  SwarSpace b1 == other = case other of
    SwarSpace b2              => b1 == b2
    SwarNone                  => False
    SwarRange _ _             => False
    SwarRangeExcept _ _ _ _   => False
    SwarIdent _               => False
    SwarBitSet _              => False
  SwarIdent u1 == other = case other of
    SwarIdent u2              => u1 == u2
    SwarNone                  => False
    SwarRange _ _             => False
    SwarRangeExcept _ _ _ _   => False
    SwarSpace _               => False
    SwarBitSet _              => False
  SwarBitSet b1 == other = case other of
    SwarBitSet b2             => b1 == b2
    SwarNone                  => False
    SwarRange _ _             => False
    SwarRangeExcept _ _ _ _   => False
    SwarSpace _               => False
    SwarIdent _               => False

public export
Show SwarSelfLoop where
  show SwarNone = "SwarNone"
  show (SwarRange lo hi) = "SwarRange " ++ show lo ++ " " ++ show hi
  show (SwarRangeExcept lo hi e1 me2) =
    "SwarRangeExcept " ++ show lo ++ " " ++ show hi ++ " " ++ show e1 ++ " " ++ show me2
  show (SwarSpace bs) = "SwarSpace (" ++ show bs ++ ")"
  show (SwarIdent u) = "SwarIdent " ++ show u
  show (SwarBitSet bs) = "SwarBitSet (" ++ show bs ++ ")"

||| Short (`1 <= byteLen <= 8`) exact constant ASCII literal token pre-packed as
||| a little-endian 64-bit word for 1-instruction `getBits64` matching.
public export
record ConstLiteral (nTok : Nat) where
  constructor MkConstLiteral
  tokId       : Fin nTok
  bytes       : List Bits8
  byteLen     : Bits8
  packedLE    : Bits64
  wordMaskLE  : Bits64
  acceptState : Int16
  isSkip      : Bool
  hasOutgoing : Bool

public export
Eq (ConstLiteral nTok) where
  a == b =
    a.tokId == b.tokId &&
    a.bytes == b.bytes &&
    a.byteLen == b.byteLen &&
    a.packedLE == b.packedLE &&
    a.wordMaskLE == b.wordMaskLE &&
    a.acceptState == b.acceptState &&
    a.isSkip == b.isSkip &&
    a.hasOutgoing == b.hasOutgoing

public export
Show (ConstLiteral nTok) where
  show c =
    "MkConstLiteral { tokId = " ++ show (finToNat c.tokId) ++
    ", bytes = " ++ show c.bytes ++
    ", byteLen = " ++ show c.byteLen ++
    ", packedLE = " ++ show c.packedLE ++
    ", wordMaskLE = " ++ show c.wordMaskLE ++
    ", acceptState = " ++ show c.acceptState ++
    ", isSkip = " ++ show c.isSkip ++
    ", hasOutgoing = " ++ show c.hasOutgoing ++ " }"

||| Minimized flat-table combined lexer DFA and static analysis bundle.
|||
||| Live states are densely numbered `0 .. nStates - 1` (`startState = 0` when
||| `nStates > 0`, `-1` when `nStates = 0`). Dead transitions are encoded as
||| `-1 : Int16`, and non-accepting `acceptKind` entries are `-1 : Int16`.
public export
record CompiledDfa (nTok : Nat) where
  constructor MkCompiledDfa
  nStates        : Nat
  nClasses       : Nat
  startState     : Int
  rowStride      : Int
  classOfByte    : Vect 256 Bits8
  byteClassTable : ByteTable Bits8
  classReps      : Vect nClasses Bits8
  classSets      : Vect nClasses ByteSet
  trans          : Vect (nStates * nClasses) Int16
  acceptKind     : Vect nStates Int16
  acceptMask     : Vect nStates (BitMask nTok)
  overlapMask    : Vect nStates (BitMask nTok)
  acceptIsSkip   : Vect nStates Bool
  coAccept       : Vect nTok (BitMask nTok)
  canMerge       : Vect nTok (BitMask nTok)
  inNonAccCycle  : BitMask nStates
  hasNonAccCycle : Bool
  selfLoopAscii  : Vect nStates ByteSet
  swarLoops      : Vect nStates SwarSelfLoop
  constLiterals  : List (ConstLiteral nTok)
  shadowed       : List (Fin nTok, Fin nTok)

--------------------------------------------------------------------------------
-- Public CompiledDfa Query & Pre-Multiplied Row-Offset Helpers
--------------------------------------------------------------------------------

||| Compute the flat transition table row offset for state `s` (`s * rowStride`).
public export
rowOffset : CompiledDfa nTok -> Int -> Int
rowOffset dfa s = s * dfa.rowStride

||| O(1) pure byte equivalence-class lookup (`0 .. nClasses - 1`).
public export
byteClassOf : CompiledDfa nTok -> Bits8 -> Bits8
byteClassOf dfa b = lookupByteTable dfa.byteClassTable b

||| Dependent flat index `(s, c) -> s * nClasses + c` into `trans`.
public export
flatIndex : {m, n : Nat} -> Fin m -> Fin n -> Fin (m * n)
flatIndex {m = S k} {n} FZ j = weakenN (k * n) j
flatIndex {m = S k} {n} (FS i) j = shift n (flatIndex i j)

||| Look up the target state (`-1` = dead) for `(state, class)`.
public export
transAt : (dfa : CompiledDfa nTok) -> Fin dfa.nStates -> Fin dfa.nClasses -> Int16
transAt dfa s c = index (flatIndex s c) dfa.trans

||| Pre-multiplied transition table storing `target * rowStride` (`-1` = dead),
||| eliminating per-byte integer multiplication in hot scanning loops.
public export
transRowOffsets : (dfa : CompiledDfa nTok) -> Vect (dfa.nStates * dfa.nClasses) Int32
transRowOffsets dfa =
  let stride32 : Int32 = cast dfa.rowStride in
  map (\t => if t < 0 then -1 else cast {to = Int32} (cast {to = Int} t) * stride32) dfa.trans

||| O(1) query: can token `a` and token `b` accept the exact same input string?
public export
tokensCoAccept : CompiledDfa nTok -> Fin nTok -> Fin nTok -> Bool
tokensCoAccept dfa a b = member b (index a dfa.coAccept)

||| O(1) query: can token `a` followed immediately by token `b` merge/re-lex
||| differently under maximal munch?
public export
tokensCanMerge : CompiledDfa nTok -> Fin nTok -> Fin nTok -> Bool
tokensCanMerge dfa a b = member b (index a dfa.canMerge)

||| O(1) query: does live state `s` lie on a non-accepting cycle?
public export
stateInNonAccCycle : (dfa : CompiledDfa nTok) -> Fin dfa.nStates -> Bool
stateInNonAccCycle dfa s = member s dfa.inNonAccCycle

||| Convert recorded shadowed token pairs into `GrammarProblem` diagnostics.
public export
shadowedProblems : {0 tok, rule : Type} -> Finite tok =>
                   CompiledDfa (card {t = tok}) ->
                   List (GrammarProblem tok rule)
shadowedProblems dfa =
  map (\(sh, by) => ShadowedToken (fromFin sh) (fromFin by)) dfa.shadowed

--------------------------------------------------------------------------------
-- Primitive Conversion Helpers
--------------------------------------------------------------------------------

natToBits32 : Nat -> Bits32
natToBits32 = cast

natToInt16 : Nat -> Int16
natToInt16 n = cast (the Int (cast n))

int16ToInt : Int16 -> Int
int16ToInt = cast

int16ToNat : Int16 -> Nat
int16ToNat x = cast (the Int (cast x))

maxDfaStates : Nat
maxDfaStates = cast (the Int 32767)

--------------------------------------------------------------------------------
-- Pure Structurally-Total AVL Map (O(log N) lookup & insert)
--------------------------------------------------------------------------------

data AvlMap : Type -> Type -> Type where
  ATip : AvlMap k v
  ABin : Int -> k -> v -> AvlMap k v -> AvlMap k v -> AvlMap k v

avlHeight : AvlMap k v -> Int
avlHeight ATip = 0
avlHeight (ABin h _ _ _ _) = h

mkBin : k -> v -> AvlMap k v -> AvlMap k v -> AvlMap k v
mkBin k v l r =
  let hl = avlHeight l
      hr = avlHeight r
      h = 1 + (if hl >= hr then hl else hr)
  in ABin h k v l r

rotRight : k -> v -> AvlMap k v -> AvlMap k v -> AvlMap k v
rotRight k v (ABin _ lk lv ll lr) r = mkBin lk lv ll (mkBin k v lr r)
rotRight k v ATip r = mkBin k v ATip r

rotLeft : k -> v -> AvlMap k v -> AvlMap k v -> AvlMap k v
rotLeft k v l (ABin _ rk rv rl rr) = mkBin rk rv (mkBin k v l rl) rr
rotLeft k v l ATip = mkBin k v l ATip

balanceL : k -> v -> AvlMap k v -> AvlMap k v -> AvlMap k v
balanceL k v l r =
  if avlHeight l > avlHeight r + 1 then
    case l of
      ATip => mkBin k v ATip r
      ABin _ lk lv ll lr =>
        if avlHeight ll >= avlHeight lr
          then mkBin lk lv ll (mkBin k v lr r)
          else rotRight k v (rotLeft lk lv ll lr) r
  else mkBin k v l r

balanceR : k -> v -> AvlMap k v -> AvlMap k v -> AvlMap k v
balanceR k v l r =
  if avlHeight r > avlHeight l + 1 then
    case r of
      ATip => mkBin k v l ATip
      ABin _ rk rv rl rr =>
        if avlHeight rr >= avlHeight rl
          then mkBin rk rv (mkBin k v l rl) rr
          else rotLeft k v l (rotRight rk rv rl rr)
  else mkBin k v l r

avlLookup : Ord k => k -> AvlMap k v -> Maybe v
avlLookup _ ATip = Nothing
avlLookup x (ABin _ k v l r) =
  case compare x k of
    LT => avlLookup x l
    EQ => Just v
    GT => avlLookup x r

avlInsert : Ord k => k -> v -> AvlMap k v -> AvlMap k v
avlInsert x y ATip = ABin 1 x y ATip ATip
avlInsert x y (ABin h k v l r) =
  case compare x k of
    LT => balanceL k v (avlInsert x y l) r
    EQ => ABin h k y l r
    GT => balanceR k v l (avlInsert x y r)

avlConsList : Ord k => k -> a -> AvlMap k (List a) -> AvlMap k (List a)
avlConsList x y ATip = ABin 1 x [y] ATip ATip
avlConsList x y (ABin h k vs l r) =
  case compare x k of
    LT => balanceL k vs (avlConsList x y l) r
    EQ => ABin h k (y :: vs) l r
    GT => balanceR k vs l (avlConsList x y r)

avlToListAcc : AvlMap k v -> List (k, v) -> List (k, v)
avlToListAcc ATip acc = acc
avlToListAcc (ABin _ k v l r) acc = avlToListAcc l ((k, v) :: avlToListAcc r acc)

avlToList : AvlMap k v -> List (k, v)
avlToList m = avlToListAcc m []

avlMember : Ord k => k -> AvlMap k v -> Bool
avlMember x m = case avlLookup x m of
  Nothing => False
  Just _  => True

--------------------------------------------------------------------------------
-- Pure Radix-4 Array Trie (O(log_4 N) indexed lookup & update)
--------------------------------------------------------------------------------

data Trie4 : Type -> Type where
  TEmpty : Trie4 a
  TLeaf  : a -> Trie4 a
  TNode  : Trie4 a -> Trie4 a -> Trie4 a -> Trie4 a -> Trie4 a

depthFor : Nat -> Nat
depthFor n =
  if n <= 1 then 0
  else if n <= 4 then 1
  else if n <= 16 then 2
  else if n <= 64 then 3
  else if n <= 256 then 4
  else if n <= 1024 then 5
  else if n <= 4096 then 6
  else if n <= 16384 then 7
  else if n <= 65536 then 8
  else if n <= 262144 then 9
  else if n <= 1048576 then 10
  else if n <= 4194304 then 11
  else if n <= 16777216 then 12
  else if n <= 67108864 then 13
  else if n <= 268435456 then 14
  else 16

getTrie4 : Bits32 -> Trie4 a -> Maybe a
getTrie4 _ TEmpty = Nothing
getTrie4 _ (TLeaf v) = Just v
getTrie4 k (TNode c0 c1 c2 c3) =
  let b = k .&. 3
      nextK = prim__shr_Bits32 k 2
  in if b == 0 then getTrie4 nextK c0
     else if b == 1 then getTrie4 nextK c1
     else if b == 2 then getTrie4 nextK c2
     else getTrie4 nextK c3

getTrie4Def : Bits32 -> a -> Trie4 a -> a
getTrie4Def k def t = case getTrie4 k t of
  Nothing => def
  Just v  => v

setTrie4Empty : (depth : Nat) -> Bits32 -> a -> Trie4 a
setTrie4Empty Z _ v = TLeaf v
setTrie4Empty (S d) k v =
  let b = k .&. 3
      nextK = prim__shr_Bits32 k 2
  in if b == 0 then TNode (setTrie4Empty d nextK v) TEmpty TEmpty TEmpty
     else if b == 1 then TNode TEmpty (setTrie4Empty d nextK v) TEmpty TEmpty
     else if b == 2 then TNode TEmpty TEmpty (setTrie4Empty d nextK v) TEmpty
     else TNode TEmpty TEmpty TEmpty (setTrie4Empty d nextK v)

setTrie4 : (depth : Nat) -> Bits32 -> a -> Trie4 a -> Trie4 a
setTrie4 Z _ v _ = TLeaf v
setTrie4 (S d) k v TEmpty = setTrie4Empty (S d) k v
setTrie4 (S d) k v (TLeaf _) = setTrie4Empty (S d) k v
setTrie4 (S d) k v (TNode c0 c1 c2 c3) =
  let b = k .&. 3
      nextK = prim__shr_Bits32 k 2
  in if b == 0 then TNode (setTrie4 d nextK v c0) c1 c2 c3
     else if b == 1 then TNode c0 (setTrie4 d nextK v c1) c2 c3
     else if b == 2 then TNode c0 c1 (setTrie4 d nextK v c2) c3
     else TNode c0 c1 c2 (setTrie4 d nextK v c3)

modifyTrie4 : (depth : Nat) -> Bits32 -> a -> (a -> a) -> Trie4 a -> Trie4 a
modifyTrie4 Z _ def f TEmpty = TLeaf (f def)
modifyTrie4 Z _ _ f (TLeaf old) = TLeaf (f old)
modifyTrie4 Z _ def f (TNode _ _ _ _) = TLeaf (f def)
modifyTrie4 (S d) k def f TEmpty = setTrie4Empty (S d) k (f def)
modifyTrie4 (S d) k def f (TLeaf _) = setTrie4Empty (S d) k (f def)
modifyTrie4 (S d) k def f (TNode c0 c1 c2 c3) =
  let b = k .&. 3
      nextK = prim__shr_Bits32 k 2
  in if b == 0 then TNode (modifyTrie4 d nextK def f c0) c1 c2 c3
     else if b == 1 then TNode c0 (modifyTrie4 d nextK def f c1) c2 c3
     else if b == 2 then TNode c0 c1 (modifyTrie4 d nextK def f c2) c3
     else TNode c0 c1 c2 (modifyTrie4 d nextK def f c3)

trieToVectGo : (left : Nat) -> Bits32 -> a -> Trie4 a -> Vect left a
trieToVectGo Z _ _ _ = []
trieToVectGo (S k) idx def t =
  getTrie4Def idx def t :: trieToVectGo k (idx + 1) def t

trieToVect : (n : Nat) -> a -> Trie4 a -> Vect n a
trieToVect n def t = trieToVectGo n 0 def t

vectToTrieGo : (depth : Nat) -> Bits32 -> Vect k a -> Trie4 a -> Trie4 a
vectToTrieGo _ _ [] acc = acc
vectToTrieGo d idx (x :: xs) acc =
  vectToTrieGo d (idx + 1) xs (setTrie4 d idx x acc)

vectToTrie : {n : Nat} -> Vect n a -> Trie4 a
vectToTrie {n} xs = vectToTrieGo (depthFor n) 0 xs TEmpty

--------------------------------------------------------------------------------
-- Pure Amortized-O(1) FIFO Queue
--------------------------------------------------------------------------------

record FifoQueue (a : Type) where
  constructor MkFifo
  front : List a
  back  : List a

emptyFifo : FifoQueue a
emptyFifo = MkFifo [] []

pushFifo : a -> FifoQueue a -> FifoQueue a
pushFifo x (MkFifo f b) = MkFifo f (x :: b)

popFifo : FifoQueue a -> Maybe (a, FifoQueue a)
popFifo (MkFifo (x :: xs) b) = Just (x, MkFifo xs b)
popFifo (MkFifo [] []) = Nothing
popFifo (MkFifo [] b@(_ :: _)) =
  case reverse b of
    [] => Nothing
    (x :: xs) => Just (x, MkFifo xs [])

--------------------------------------------------------------------------------
-- Total Canonical BitMask Ordering & Minimization Key
--------------------------------------------------------------------------------

cmpWords : Vect k Bits64 -> Vect k Bits64 -> Ordering
cmpWords [] [] = EQ
cmpWords (a :: as) (b :: bs) =
  case compare a b of
    EQ => cmpWords as bs
    LT => LT
    GT => GT

cmpBitMask : {n : Nat} -> BitMask n -> BitMask n -> Ordering
cmpBitMask (SmallMask a) (SmallMask b) = compare a b
cmpBitMask m1@(SmallMask _) m2@(BigMask _) = cmpWords (toWords m1) (toWords m2)
cmpBitMask m1@(BigMask _) m2@(SmallMask _) = cmpWords (toWords m1) (toWords m2)
cmpBitMask (BigMask as) (BigMask bs) = cmpWords as bs

data ProdGroupKey : Nat -> Type where
  MkProdGroupKey : Maybe (Nat, BitMask nTok) -> ProdGroupKey nTok

Eq (ProdGroupKey nTok) where
  MkProdGroupKey Nothing == MkProdGroupKey Nothing = True
  MkProdGroupKey Nothing == MkProdGroupKey (Just _) = False
  MkProdGroupKey (Just _) == MkProdGroupKey Nothing = False
  MkProdGroupKey (Just (a1, m1)) == MkProdGroupKey (Just (a2, m2)) = a1 == a2 && m1 == m2

{nTok : Nat} -> Ord (ProdGroupKey nTok) where
  compare (MkProdGroupKey Nothing) (MkProdGroupKey Nothing) = EQ
  compare (MkProdGroupKey Nothing) (MkProdGroupKey (Just _)) = LT
  compare (MkProdGroupKey (Just _)) (MkProdGroupKey Nothing) = GT
  compare (MkProdGroupKey (Just (a1, m1))) (MkProdGroupKey (Just (a2, m2))) =
    case compare a1 a2 of
      EQ => cmpBitMask m1 m2
      LT => LT
      GT => GT

--------------------------------------------------------------------------------
-- Stage 1: Priority Normalization & 256-Byte LUT Packing
--------------------------------------------------------------------------------

dedupFinsGo : {n : Nat} -> List (Fin n) -> BitMask n -> SnocList (Fin n) -> (List (Fin n), BitMask n)
dedupFinsGo [] seen acc = (acc <>> [], seen)
dedupFinsGo (x :: xs) seen acc =
  if member x seen
    then dedupFinsGo xs seen acc
    else dedupFinsGo xs (union seen (singleton x)) (acc :< x)

appendMissingFins : {n : Nat} -> List (Fin n) -> BitMask n -> SnocList (Fin n) -> List (Fin n)
appendMissingFins [] _ acc = acc <>> []
appendMissingFins (x :: xs) seen acc =
  if member x seen
    then appendMissingFins xs seen acc
    else appendMissingFins xs (union seen (singleton x)) (acc :< x)

normalizePriority : {n : Nat} -> List (Fin n) -> List (Fin n)
normalizePriority {n} raw =
  let (uniqueRaw, seen) = dedupFinsGo raw emptyMask [<]
      missing = appendMissingFins (allFinsList n) seen [<]
  in uniqueRaw ++ missing

buildVectBytes : (k : Nat) -> Bits8 -> (Bits8 -> a) -> Vect k a
buildVectBytes Z _ _ = []
buildVectBytes (S k) b f = f b :: buildVectBytes k (b + 1) f

buildClassOfByteVect : ByteTable Bits8 -> Vect 256 Bits8
buildClassOfByteVect tbl = buildVectBytes 256 0 (lookupByteTable tbl)

--------------------------------------------------------------------------------
-- Generic Hopcroft Partition Refinement (Internal 0 = DEAD, 1..n-1 = Live)
--------------------------------------------------------------------------------

record HopcroftResult (nClasses : Nat) where
  constructor MkHopcroftResult
  stateCount : Nat
  startState : Nat
  trans      : Trie4 (Vect nClasses Nat)
  repOld     : Trie4 Nat

record HopState where
  constructor MkHopState
  blocks     : Trie4 (List Nat)
  blockSizes : Trie4 Nat
  blockOf    : Trie4 Nat
  numBlocks  : Nat
  worklist   : List Nat

addPredsRow : (depth : Nat) -> Nat -> List Nat -> List (Trie4 (List Nat)) -> List (Trie4 (List Nat))
addPredsRow _ _ [] invs = invs
addPredsRow _ _ (_ :: _) [] = []
addPredsRow d q (t :: ts) (invC :: invRest) =
  modifyTrie4 d (natToBits32 t) [] (q ::) invC :: addPredsRow d q ts invRest

buildInvByClassGo : (left : Nat) -> (q : Nat) -> (depth : Nat) ->
                    Trie4 (Vect nc Nat) -> List (Trie4 (List Nat)) -> List (Trie4 (List Nat))
buildInvByClassGo Z _ _ _ acc = acc
buildInvByClassGo (S left) q d trans acc =
  case getTrie4 (natToBits32 q) trans of
    Nothing => buildInvByClassGo left (S q) d trans acc
    Just row => buildInvByClassGo left (S q) d trans (addPredsRow d q (toList row) acc)

buildInvByClass : (nStates : Nat) -> (nClasses : Nat) ->
                  Trie4 (Vect nClasses Nat) -> List (Trie4 (List Nat))
buildInvByClass nStates nClasses trans =
  let d = depthFor nStates
      emptyInvs = Data.List.replicate nClasses (the (Trie4 (List Nat)) TEmpty)
  in buildInvByClassGo nStates 0 d trans emptyInvs

buildInitGroupsGo : Ord k => (left : Nat) -> (q : Nat) -> (Nat -> k) ->
                    AvlMap k (List Nat) -> AvlMap k (List Nat)
buildInitGroupsGo Z _ _ acc = acc
buildInitGroupsGo (S left) q grpFn acc =
  buildInitGroupsGo left (S q) grpFn (avlConsList (grpFn q) q acc)

setBlockOfList : (depth : Nat) -> Nat -> List Nat -> Trie4 Nat -> Trie4 Nat
setBlockOfList _ _ [] bo = bo
setBlockOfList d bid (q :: qs) bo = setBlockOfList d bid qs (setTrie4 d (natToBits32 q) bid bo)

installInitBlocks : (depth : Nat) -> Nat -> List (List Nat) -> HopState -> HopState
installInitBlocks _ _ [] st = st
installInitBlocks d bid (members :: rest) st =
  let sz = length members
      st' = MkHopState
              (setTrie4 d (natToBits32 bid) members st.blocks)
              (setTrie4 d (natToBits32 bid) sz st.blockSizes)
              (setBlockOfList d bid members st.blockOf)
              (S bid)
              (bid :: st.worklist)
  in installInitBlocks d (S bid) rest st'

collectTouchedPreds : Trie4 Nat -> List Nat -> AvlMap Nat (List Nat) -> AvlMap Nat (List Nat)
collectTouchedPreds _ [] acc = acc
collectTouchedPreds bo (p :: ps) acc =
  let b = getTrie4Def (natToBits32 p) 0 bo
  in collectTouchedPreds bo ps (avlConsList b p acc)

collectTouchedForSplitter : Trie4 Nat -> Trie4 (List Nat) -> List Nat ->
                            AvlMap Nat (List Nat) -> AvlMap Nat (List Nat)
collectTouchedForSplitter _ _ [] acc = acc
collectTouchedForSplitter bo invC (t :: ts) acc =
  let preds = getTrie4Def (natToBits32 t) [] invC
  in collectTouchedForSplitter bo invC ts (collectTouchedPreds bo preds acc)

buildNatSet : List Nat -> AvlMap Nat () -> AvlMap Nat ()
buildNatSet [] acc = acc
buildNatSet (x :: xs) acc = buildNatSet xs (avlInsert x () acc)

filterNotInSet : AvlMap Nat () -> List Nat -> SnocList Nat -> List Nat
filterNotInSet _ [] acc = acc <>> []
filterNotInSet s (q :: qs) acc =
  if avlMember q s
    then filterNotInSet s qs acc
    else filterNotInSet s qs (acc :< q)

applySplits : (depth : Nat) -> List (Nat, List Nat) -> HopState -> HopState
applySplits _ [] st = st
applySplits d ((b, inList) :: rest) st =
  let bSize = getTrie4Def (natToBits32 b) 0 st.blockSizes
      inLen = length inList
  in if inLen == 0 || inLen >= bSize
       then applySplits d rest st
       else
         let members = getTrie4Def (natToBits32 b) [] st.blocks
             inSet = buildNatSet inList ATip
             outList = filterNotInSet inSet members [<]
             outLen = minus bSize inLen
             newId = st.numBlocks
             st' = if inLen <= outLen
                     then MkHopState
                            (setTrie4 d (natToBits32 newId) inList (setTrie4 d (natToBits32 b) outList st.blocks))
                            (setTrie4 d (natToBits32 newId) inLen (setTrie4 d (natToBits32 b) outLen st.blockSizes))
                            (setBlockOfList d newId inList st.blockOf)
                            (S newId)
                            (newId :: st.worklist)
                     else MkHopState
                            (setTrie4 d (natToBits32 newId) outList (setTrie4 d (natToBits32 b) inList st.blocks))
                            (setTrie4 d (natToBits32 newId) outLen (setTrie4 d (natToBits32 b) inLen st.blockSizes))
                            (setBlockOfList d newId outList st.blockOf)
                            (S newId)
                            (newId :: st.worklist)
         in applySplits d rest st'

refineAgainstClasses : (depth : Nat) -> List Nat -> List (Trie4 (List Nat)) -> HopState -> HopState
refineAgainstClasses _ _ [] st = st
refineAgainstClasses d splitterMembers (invC :: restInvs) st =
  let touched = avlToList (collectTouchedForSplitter st.blockOf invC splitterMembers ATip)
      st' = applySplits d touched st
  in refineAgainstClasses d splitterMembers restInvs st'

hopcroftLoop : (fuel : Nat) -> (depth : Nat) -> List (Trie4 (List Nat)) -> HopState -> HopState
hopcroftLoop Z _ _ st = st
hopcroftLoop (S fuel) d invByClass st =
  case st.worklist of
    [] => st
    (splitterId :: wlRest) =>
      let splitterMembers = getTrie4Def (natToBits32 splitterId) [] st.blocks
          st1 = MkHopState st.blocks st.blockSizes st.blockOf st.numBlocks wlRest
          st2 = case splitterMembers of
                  [] => st1
                  (_ :: _) => refineAgainstClasses d splitterMembers invByClass st1
      in hopcroftLoop fuel d invByClass st2

firstOrZero : List Nat -> Nat
firstOrZero [] = 0
firstOrZero (x :: _) = x

record RenumState where
  constructor MkRenumState
  blockToNew : Trie4 Nat
  newToOld   : Trie4 Nat
  nextNewId  : Nat
  queue      : FifoQueue Nat

renumRow : (depth : Nat) -> Trie4 Nat -> Trie4 (List Nat) -> List Nat -> RenumState -> RenumState
renumRow _ _ _ [] rs = rs
renumRow d blockOf blocks (target :: ts) rs =
  let tb = getTrie4Def (natToBits32 target) 0 blockOf in
  case getTrie4 (natToBits32 tb) rs.blockToNew of
    Just _ => renumRow d blockOf blocks ts rs
    Nothing =>
      let nid = rs.nextNewId
          rep = firstOrZero (getTrie4Def (natToBits32 tb) [] blocks)
          rs' = MkRenumState
                  (setTrie4 d (natToBits32 tb) nid rs.blockToNew)
                  (setTrie4 d (natToBits32 nid) rep rs.newToOld)
                  (S nid)
                  (pushFifo tb rs.queue)
      in renumRow d blockOf blocks ts rs'

renumBfs : (fuel : Nat) -> (depth : Nat) -> Trie4 (Vect nc Nat) ->
           Trie4 Nat -> Trie4 (List Nat) -> RenumState -> RenumState
renumBfs Z _ _ _ _ rs = rs
renumBfs (S fuel) d trans blockOf blocks rs =
  case popFifo rs.queue of
    Nothing => rs
    Just (b, qRest) =>
      let rs1 = MkRenumState rs.blockToNew rs.newToOld rs.nextNewId qRest
          rep = firstOrZero (getTrie4Def (natToBits32 b) [] blocks)
      in case getTrie4 (natToBits32 rep) trans of
           Nothing => renumBfs fuel d trans blockOf blocks rs1
           Just row =>
             let rs2 = renumRow d blockOf blocks (toList row) rs1
             in renumBfs fuel d trans blockOf blocks rs2

buildMinTransGo : (left : Nat) -> (nq : Nat) -> (depth : Nat) -> {nClasses : Nat} ->
                  Trie4 (Vect nClasses Nat) -> Trie4 Nat -> Trie4 Nat -> Trie4 Nat ->
                  Trie4 (Vect nClasses Nat) -> Trie4 (Vect nClasses Nat)
buildMinTransGo Z _ _ _ _ _ _ acc = acc
buildMinTransGo (S left) nq d {nClasses} trans blockOf blockToNew newToOld acc =
  let deadRow = Data.Vect.replicate nClasses (the Nat 0) in
  if nq == 0
    then buildMinTransGo left (S nq) d trans blockOf blockToNew newToOld (setTrie4 d 0 deadRow acc)
    else
      let oldRep = getTrie4Def (natToBits32 nq) 0 newToOld
          oldRow = getTrie4Def (natToBits32 oldRep) deadRow trans
          newRow = map (\t => getTrie4Def (natToBits32 (getTrie4Def (natToBits32 t) 0 blockOf)) 0 blockToNew) oldRow
      in buildMinTransGo left (S nq) d trans blockOf blockToNew newToOld (setTrie4 d (natToBits32 nq) newRow acc)

hopcroftMinimize : Ord k => (nStates : Nat) -> (startState : Nat) -> (nClasses : Nat) ->
                   Trie4 (Vect nClasses Nat) -> (Nat -> k) -> HopcroftResult nClasses
hopcroftMinimize nStates startState nClasses trans grpFn =
  if nStates <= 1 || startState == 0 then
    let deadRow = Data.Vect.replicate nClasses (the Nat 0) in
    MkHopcroftResult 1 0 (setTrie4 0 0 deadRow TEmpty) (setTrie4 0 0 0 TEmpty)
  else
    let d = depthFor nStates
        invByClass = buildInvByClass nStates nClasses trans
        liveGroups = map snd (avlToList (buildInitGroupsGo (minus nStates 1) 1 grpFn ATip))
        st0 = MkHopState
                (setTrie4 d 0 [0] TEmpty)
                (setTrie4 d 0 1 TEmpty)
                (setTrie4 d 0 0 TEmpty)
                1
                [0]
        stInit = installInitBlocks d 1 liveGroups st0
        stFinal = hopcroftLoop (nStates + nStates + 1) d invByClass stInit
        deadBlock = getTrie4Def 0 0 stFinal.blockOf
        startBlock = getTrie4Def (natToBits32 startState) 0 stFinal.blockOf
        dB = depthFor stFinal.numBlocks
    in if startBlock == deadBlock then
         let deadRow = Data.Vect.replicate nClasses (the Nat 0) in
         MkHopcroftResult 1 0 (setTrie4 0 0 deadRow TEmpty) (setTrie4 0 0 0 TEmpty)
       else
         let rs0 = MkRenumState
                     (setTrie4 dB (natToBits32 startBlock) 1 (setTrie4 dB (natToBits32 deadBlock) 0 TEmpty))
                     (setTrie4 dB 1 startState (setTrie4 dB 0 0 TEmpty))
                     2
                     (pushFifo startBlock emptyFifo)
             rsFinal = renumBfs stFinal.numBlocks dB trans stFinal.blockOf stFinal.blocks rs0
             newCount = rsFinal.nextNewId
             dNew = depthFor newCount
             minTrans = buildMinTransGo newCount 0 dNew trans stFinal.blockOf rsFinal.blockToNew rsFinal.newToOld TEmpty
         in MkHopcroftResult newCount 1 minTrans rsFinal.newToOld

--------------------------------------------------------------------------------
-- Stage 2: Individual Symbolic Derivative DFA + Zombie Pruning + Minimization
--------------------------------------------------------------------------------

record IndDfa (nClasses : Nat) where
  constructor MkIndDfa
  stateCount : Nat
  startState : Nat
  trans      : Trie4 (Vect nClasses Nat)
  accept     : Trie4 Bool

record IndBuildState (nClasses : Nat) where
  constructor MkIndBuildState
  rxToState : AvlMap Rx Nat
  nextId    : Nat
  queue     : FifoQueue (Nat, Rx)
  trans     : Trie4 (Vect nClasses Nat)
  accept    : Trie4 Bool

stepIndRow : (depth : Nat) -> Rx -> Vect k Bits8 -> IndBuildState nc ->
             (Vect k Nat, IndBuildState nc)
stepIndRow _ _ [] st = ([], st)
stepIndRow d r (b :: bs) st =
  let dr = deriv b r
      (target, st1) =
        if isDefinitelyEmpty dr then (the Nat 0, st)
        else case avlLookup dr st.rxToState of
          Just tid => (tid, st)
          Nothing =>
            if st.nextId >= maxDfaStates
              then (the Nat 0, st)
              else
                let tid = st.nextId
                    st' = MkIndBuildState
                            (avlInsert dr tid st.rxToState)
                            (S tid)
                            (pushFifo (tid, dr) st.queue)
                            st.trans
                            st.accept
                in (tid, st')
      (restRow, st2) = stepIndRow d r bs st1
  in (target :: restRow, st2)

buildIndLoop : (fuel : Nat) -> (depth : Nat) -> Vect nc Bits8 ->
               IndBuildState nc -> IndBuildState nc
buildIndLoop Z _ _ st = st
buildIndLoop (S fuel) d reps st =
  case popFifo st.queue of
    Nothing => st
    Just ((q, r), qRest) =>
      let st1 = MkIndBuildState st.rxToState st.nextId qRest st.trans st.accept
          (row, st2) = stepIndRow d r reps st1
          st3 = MkIndBuildState
                  st2.rxToState
                  st2.nextId
                  st2.queue
                  (setTrie4 d (natToBits32 q) row st2.trans)
                  (setTrie4 d (natToBits32 q) (nullable r) st2.accept)
      in buildIndLoop fuel d reps st3

-- Reverse-BFS zombie pruning via Typecomb.Compile.Graph.reachableBfs

addRevEdgesRow : (n : Nat) -> (depth : Nat) -> Fin n -> List Nat ->
                 Trie4 (List (Fin n)) -> Trie4 (List (Fin n))
addRevEdgesRow _ _ _ [] acc = acc
addRevEdgesRow n d qFin (t :: ts) acc =
  if t == 0 then addRevEdgesRow n d qFin ts acc
  else case natToFin t n of
    Nothing => addRevEdgesRow n d qFin ts acc
    Just _  => addRevEdgesRow n d qFin ts (modifyTrie4 d (natToBits32 t) [] (qFin ::) acc)

buildRevAdjGo : (n : Nat) -> (depth : Nat) -> List (Fin n) ->
                Trie4 (Vect nc Nat) -> Trie4 (List (Fin n)) -> Trie4 (List (Fin n))
buildRevAdjGo _ _ [] _ acc = acc
buildRevAdjGo n d (qFin :: rest) trans acc =
  let q = finToNat qFin in
  if q == 0 then buildRevAdjGo n d rest trans acc
  else case getTrie4 (natToBits32 q) trans of
    Nothing => buildRevAdjGo n d rest trans acc
    Just row => buildRevAdjGo n d rest trans (addRevEdgesRow n d qFin (toList row) acc)

collectAcceptFins : (n : Nat) -> List (Fin n) -> Trie4 Bool -> SnocList (Fin n) -> List (Fin n)
collectAcceptFins _ [] _ acc = acc <>> []
collectAcceptFins n (qFin :: rest) accTrie acc =
  let q = finToNat qFin in
  if q /= 0 && getTrie4Def (natToBits32 q) False accTrie
    then collectAcceptFins n rest accTrie (acc :< qFin)
    else collectAcceptFins n rest accTrie acc

buildCompactMaps : (n : Nat) -> (depth : Nat) -> List (Fin n) -> BitMask n ->
                   Nat -> Trie4 Nat -> Trie4 Nat -> (Nat, Trie4 Nat, Trie4 Nat)
buildCompactMaps _ _ [] _ nextId oldToLive liveToOld = (nextId, oldToLive, liveToOld)
buildCompactMaps n d (qFin :: rest) liveMask nextId oldToLive liveToOld =
  let q = finToNat qFin in
  if q /= 0 && member qFin liveMask
    then buildCompactMaps n d rest liveMask (S nextId)
           (setTrie4 d (natToBits32 q) nextId oldToLive)
           (setTrie4 d (natToBits32 nextId) q liveToOld)
    else buildCompactMaps n d rest liveMask nextId
           (setTrie4 d (natToBits32 q) 0 oldToLive)
           liveToOld

buildPrunedTablesGo : (left : Nat) -> (lq : Nat) -> (depth : Nat) -> {nClasses : Nat} ->
                      Trie4 (Vect nClasses Nat) -> Trie4 Bool -> Trie4 Nat -> Trie4 Nat ->
                      Trie4 (Vect nClasses Nat) -> Trie4 Bool ->
                      (Trie4 (Vect nClasses Nat), Trie4 Bool)
buildPrunedTablesGo Z _ _ _ _ _ _ tAcc aAcc = (tAcc, aAcc)
buildPrunedTablesGo (S left) lq d {nClasses} rawTrans rawAcc oldToLive liveToOld tAcc aAcc =
  let deadRow = Data.Vect.replicate nClasses (the Nat 0) in
  if lq == 0
    then buildPrunedTablesGo left (S lq) d rawTrans rawAcc oldToLive liveToOld
           (setTrie4 d 0 deadRow tAcc) (setTrie4 d 0 False aAcc)
    else
      let oq = getTrie4Def (natToBits32 lq) 0 liveToOld
          oldRow = getTrie4Def (natToBits32 oq) deadRow rawTrans
          newRow = map (\t => getTrie4Def (natToBits32 t) 0 oldToLive) oldRow
          isAcc = getTrie4Def (natToBits32 oq) False rawAcc
      in buildPrunedTablesGo left (S lq) d rawTrans rawAcc oldToLive liveToOld
           (setTrie4 d (natToBits32 lq) newRow tAcc)
           (setTrie4 d (natToBits32 lq) isAcc aAcc)

copyMinAcceptGo : (left : Nat) -> (mq : Nat) -> (depth : Nat) ->
                  Trie4 Nat -> Trie4 Bool -> Trie4 Bool -> Trie4 Bool
copyMinAcceptGo Z _ _ _ _ acc = acc
copyMinAcceptGo (S left) mq d repOld prunedAcc acc =
  if mq == 0
    then copyMinAcceptGo left (S mq) d repOld prunedAcc (setTrie4 d 0 False acc)
    else
      let lq = getTrie4Def (natToBits32 mq) 0 repOld
          v = getTrie4Def (natToBits32 lq) False prunedAcc
      in copyMinAcceptGo left (S mq) d repOld prunedAcc (setTrie4 d (natToBits32 mq) v acc)

buildIndividualDfa : {nClasses : Nat} -> Vect nClasses Bits8 -> Rx -> IndDfa nClasses
buildIndividualDfa {nClasses} reps rx =
  let deadRow = Data.Vect.replicate nClasses (the Nat 0)
      emptyDfa = MkIndDfa 1 0 (setTrie4 0 0 deadRow TEmpty) (setTrie4 0 0 False TEmpty)
  in if isDefinitelyEmpty rx then emptyDfa
     else
       let dMax = depthFor maxDfaStates
           st0 = MkIndBuildState
                   (avlInsert rx 1 ATip)
                   2
                   (pushFifo (1, rx) emptyFifo)
                   (setTrie4 dMax 0 deadRow TEmpty)
                   (setTrie4 dMax 0 False TEmpty)
           stDone = buildIndLoop maxDfaStates dMax reps st0
           rawCount = stDone.nextId
           allQs = allFinsList rawCount
           dRaw = depthFor rawCount
           revAdjTrie = buildRevAdjGo rawCount dRaw allQs stDone.trans TEmpty
           accFins = collectAcceptFins rawCount allQs stDone.accept [<]
           liveMask = reachableBfs rawCount accFins (\q => getTrie4Def (natToBits32 (finToNat q)) [] revAdjTrie)
           startLiveFlag = case natToFin 1 rawCount of
                             Nothing => False
                             Just sFin => member sFin liveMask
       in if not startLiveFlag then emptyDfa
          else
            let (liveCount, oldToLive, liveToOld) =
                  buildCompactMaps rawCount dRaw allQs liveMask 1 (setTrie4 dRaw 0 0 TEmpty) (setTrie4 dRaw 0 0 TEmpty)
                startLive = getTrie4Def 1 0 oldToLive
                dLive = depthFor liveCount
                (prunedTrans, prunedAcc) =
                  buildPrunedTablesGo liveCount 0 dLive stDone.trans stDone.accept oldToLive liveToOld TEmpty TEmpty
                minRes = hopcroftMinimize liveCount startLive nClasses prunedTrans
                           (\q => getTrie4Def (natToBits32 q) False prunedAcc)
                dMin = depthFor minRes.stateCount
                minAcc = copyMinAcceptGo minRes.stateCount 0 dMin minRes.repOld prunedAcc TEmpty
            in MkIndDfa minRes.stateCount minRes.startState minRes.trans minAcc

--------------------------------------------------------------------------------
-- Stage 3: Sparse Synchronous Product DFA + coAccept + shadowed + Minimization
--------------------------------------------------------------------------------

record ActiveTok (nTok : Nat) (nClasses : Nat) where
  constructor MkActiveTok
  prioIdx : Nat
  tokId   : Fin nTok
  isSkip  : Bool
  overlap : Bool
  dfa     : IndDfa nClasses

-- Sparse product state key: sorted ascending list of `(prioIdx, indState)` for live individual DFAs.
data ProdKey : Type where
  MkProdKey : List (Nat, Nat) -> ProdKey

cmpProdPairs : List (Nat, Nat) -> List (Nat, Nat) -> Ordering
cmpProdPairs [] [] = EQ
cmpProdPairs [] (_ :: _) = LT
cmpProdPairs (_ :: _) [] = GT
cmpProdPairs ((p1, s1) :: xs) ((p2, s2) :: ys) =
  case compare p1 p2 of
    EQ => case compare s1 s2 of
            EQ => cmpProdPairs xs ys
            LT => LT
            GT => GT
    LT => LT
    GT => GT

Eq ProdKey where
  MkProdKey a == MkProdKey b = case cmpProdPairs a b of
    EQ => True
    LT => False
    GT => False

Ord ProdKey where
  compare (MkProdKey a) (MkProdKey b) = cmpProdPairs a b

stepActiveForClass : (cFin : Fin nc) -> Trie4 (IndDfa nc) ->
                     List (Nat, Nat) -> SnocList (Nat, Nat) -> List (Nat, Nat)
stepActiveForClass _ _ [] acc = acc <>> []
stepActiveForClass cFin indTrie ((pIdx, indS) :: rest) acc =
  case getTrie4 (natToBits32 pIdx) indTrie of
    Nothing => stepActiveForClass cFin indTrie rest acc
    Just indDfa =>
      case getTrie4 (natToBits32 indS) indDfa.trans of
        Nothing => stepActiveForClass cFin indTrie rest acc
        Just row =>
          let nxt = index cFin row in
          if nxt == 0
            then stepActiveForClass cFin indTrie rest acc
            else stepActiveForClass cFin indTrie rest (acc :< (pIdx, nxt))

record ProdBuildState (nClasses : Nat) where
  constructor MkProdBuildState
  keyToState : AvlMap ProdKey Nat
  nextId     : Nat
  queue      : FifoQueue (Nat, List (Nat, Nat))
  trans      : Trie4 (Vect nClasses Nat)
  stateKeys  : Trie4 (List (Nat, Nat))

stepProdRow : (depth : Nat) -> List (Nat, Nat) -> Trie4 (IndDfa nc) ->
              Vect k (Fin nc) -> ProdBuildState nc ->
              (Vect k Nat, ProdBuildState nc)
stepProdRow _ _ _ [] st = ([], st)
stepProdRow d active indTrie (cFin :: cs) st =
  let nextActive = stepActiveForClass cFin indTrie active [<]
      (target, st1) =
        case nextActive of
          [] => (the Nat 0, st)
          (_ :: _) =>
            let key = MkProdKey nextActive in
            case avlLookup key st.keyToState of
              Just sid => (sid, st)
              Nothing =>
                if st.nextId >= maxDfaStates
                  then (the Nat 0, st)
                  else
                    let sid = st.nextId
                        st' = MkProdBuildState
                                (avlInsert key sid st.keyToState)
                                (S sid)
                                (pushFifo (sid, nextActive) st.queue)
                                st.trans
                                (setTrie4 d (natToBits32 sid) nextActive st.stateKeys)
                    in (sid, st')
      (restRow, st2) = stepProdRow d active indTrie cs st1
  in (target :: restRow, st2)

buildProdLoop : (fuel : Nat) -> (depth : Nat) -> Trie4 (IndDfa nc) ->
                Vect nc (Fin nc) -> ProdBuildState nc -> ProdBuildState nc
buildProdLoop Z _ _ _ st = st
buildProdLoop (S fuel) d indTrie classFins st =
  case popFifo st.queue of
    Nothing => st
    Just ((q, active), qRest) =>
      let st1 = MkProdBuildState st.keyToState st.nextId qRest st.trans st.stateKeys
          (row, st2) = stepProdRow d active indTrie classFins st1
          st3 = MkProdBuildState
                  st2.keyToState
                  st2.nextId
                  st2.queue
                  (setTrie4 d (natToBits32 q) row st2.trans)
                  st2.stateKeys
      in buildProdLoop fuel d indTrie classFins st3

-- Tag accepting product states, compute coAccept, overlapMask, and shadowing witnesses

record TagAcc (nTok : Nat) where
  constructor MkTagAcc
  rawAcceptKind  : Trie4 (Maybe (Fin nTok))
  rawAcceptMask  : Trie4 (BitMask nTok)
  rawOverlapMask : Trie4 (BitMask nTok)
  coAcceptTrie   : Trie4 (BitMask nTok)
  emittedMask    : BitMask nTok
  firstWinner    : Trie4 (Fin nTok)

collectAcceptingActive : Trie4 (ActiveTok nTok nc) -> List (Nat, Nat) ->
                         SnocList (ActiveTok nTok nc) -> List (ActiveTok nTok nc)
collectAcceptingActive _ [] acc = acc <>> []
collectAcceptingActive metaTrie ((pIdx, indS) :: rest) acc =
  case getTrie4 (natToBits32 pIdx) metaTrie of
    Nothing => collectAcceptingActive metaTrie rest acc
    Just meta =>
      if getTrie4Def (natToBits32 indS) False meta.dfa.accept
        then collectAcceptingActive metaTrie rest (acc :< meta)
        else collectAcceptingActive metaTrie rest acc

selectOverlapToks : Bool -> List (ActiveTok nTok nc) -> SnocList (Fin nTok) -> List (Fin nTok)
selectOverlapToks _ [] acc = acc <>> []
selectOverlapToks tookNonOv (m :: ms) acc =
  if m.isSkip
    then selectOverlapToks tookNonOv ms acc
    else if m.overlap
      then selectOverlapToks tookNonOv ms (acc :< m.tokId)
      else if not tookNonOv
        then selectOverlapToks True ms (acc :< m.tokId)
        else selectOverlapToks True ms acc

updateCoAcceptTrie : (depth : Nat) -> BitMask nTok -> List (ActiveTok nTok nc) ->
                     Trie4 (BitMask nTok) -> Trie4 (BitMask nTok)
updateCoAcceptTrie _ _ [] coTrie = coTrie
updateCoAcceptTrie d allAcc (m :: ms) coTrie =
  let k = natToBits32 (finToNat m.tokId) in
  updateCoAcceptTrie d allAcc ms (modifyTrie4 d k emptyMask (\cur => union cur allAcc) coTrie)

updateFirstWinner : (depth : Nat) -> Fin nTok -> List (ActiveTok nTok nc) ->
                    Trie4 (Fin nTok) -> Trie4 (Fin nTok)
updateFirstWinner _ _ [] fw = fw
updateFirstWinner d winner (m :: ms) fw =
  let k = natToBits32 (finToNat m.tokId) in
  case getTrie4 k fw of
    Just _  => updateFirstWinner d winner ms fw
    Nothing => updateFirstWinner d winner ms (setTrie4 d k winner fw)

tagRawStatesGo : {nTok : Nat} -> (left : Nat) -> (rq : Nat) -> (dState : Nat) -> (dTok : Nat) ->
                 Bool -> Trie4 (ActiveTok nTok nc) -> Trie4 (List (Nat, Nat)) ->
                 TagAcc nTok -> TagAcc nTok
tagRawStatesGo Z _ _ _ _ _ _ acc = acc
tagRawStatesGo (S left) rq dS dT hasAnyOv metaTrie stateKeys acc =
  let active = getTrie4Def (natToBits32 rq) [] stateKeys
      accList = collectAcceptingActive metaTrie active [<]
  in case accList of
       [] =>
         let acc' = MkTagAcc
                      (setTrie4 dS (natToBits32 rq) Nothing acc.rawAcceptKind)
                      (setTrie4 dS (natToBits32 rq) emptyMask acc.rawAcceptMask)
                      (setTrie4 dS (natToBits32 rq) emptyMask acc.rawOverlapMask)
                      acc.coAcceptTrie
                      acc.emittedMask
                      acc.firstWinner
         in tagRawStatesGo left (S rq) dS dT hasAnyOv metaTrie stateKeys acc'
       (firstMeta :: _) =>
         let winner = firstMeta.tokId
             allAcc = fromList (map (.tokId) accList)
             ovMask = if not hasAnyOv || firstMeta.isSkip
                        then singleton winner
                        else fromList (selectOverlapToks False accList [<])
             co' = updateCoAcceptTrie dT allAcc accList acc.coAcceptTrie
             fw' = updateFirstWinner dT winner accList acc.firstWinner
             acc' = MkTagAcc
                      (setTrie4 dS (natToBits32 rq) (Just winner) acc.rawAcceptKind)
                      (setTrie4 dS (natToBits32 rq) allAcc acc.rawAcceptMask)
                      (setTrie4 dS (natToBits32 rq) ovMask acc.rawOverlapMask)
                      co'
                      (union acc.emittedMask ovMask)
                      fw'
         in tagRawStatesGo left (S rq) dS dT hasAnyOv metaTrie stateKeys acc'

collectShadowed : List (Fin nTok) -> BitMask nTok -> Trie4 (Fin nTok) ->
                  SnocList (Fin nTok, Fin nTok) -> List (Fin nTok, Fin nTok)
collectShadowed [] _ _ acc = acc <>> []
collectShadowed (tid :: rest) emitted fw acc =
  if member tid emitted
    then collectShadowed rest emitted fw acc
    else
      let shadower = getTrie4Def (natToBits32 (finToNat tid)) tid fw
      in collectShadowed rest emitted fw (acc :< (tid, shadower))

-- Build live 0-indexed exported tables from minimized combined DFA (`1 .. minCount - 1` -> `0 .. nStates - 1`)

exportRowInt16 : Vect nc Nat -> Vect nc Int16
exportRowInt16 = map (\t => if t == 0 then -1 else natToInt16 (minus t 1))

exportLiveTransGo : (left : Nat) -> (s : Nat) -> {nClasses : Nat} ->
                    Trie4 (Vect nClasses Nat) -> Vect left (Vect nClasses Int16)
exportLiveTransGo Z _ _ = []
exportLiveTransGo (S left) s {nClasses} minTrans =
  let deadRow = Data.Vect.replicate nClasses (the Nat 0)
      rawRow = getTrie4Def (natToBits32 (S s)) deadRow minTrans
  in exportRowInt16 rawRow :: exportLiveTransGo left (S s) minTrans

exportLiveTransTrieGo : (left : Nat) -> (s : Nat) -> (depth : Nat) -> {nClasses : Nat} ->
                        Trie4 (Vect nClasses Nat) -> Trie4 (Vect nClasses Int16) -> Trie4 (Vect nClasses Int16)
exportLiveTransTrieGo Z _ _ _ acc = acc
exportLiveTransTrieGo (S left) s d {nClasses} minTrans acc =
  let deadRow = Data.Vect.replicate nClasses (the Nat 0)
      rawRow = getTrie4Def (natToBits32 (S s)) deadRow minTrans
  in exportLiveTransTrieGo left (S s) d minTrans (setTrie4 d (natToBits32 s) (exportRowInt16 rawRow) acc)

exportLiveMetaGo : (left : Nat) -> (s : Nat) -> (Fin nTok -> Bool) ->
                   Trie4 Nat -> Trie4 (Maybe (Fin nTok)) -> Trie4 (BitMask nTok) -> Trie4 (BitMask nTok) ->
                   (Vect left Int16, Vect left (BitMask nTok), Vect left (BitMask nTok), Vect left Bool)
exportLiveMetaGo Z _ _ _ _ _ _ = ([], [], [], [])
exportLiveMetaGo (S left) s isSkipFn repOld rawAccKind rawAccMask rawOvMask =
  let oq = getTrie4Def (natToBits32 (S s)) 0 repOld
      mWin = getTrie4Def (natToBits32 oq) Nothing rawAccKind
      accK = case mWin of
               Nothing => -1
               Just tid => natToInt16 (finToNat tid)
      isSk = case mWin of
               Nothing => False
               Just tid => isSkipFn tid
      aMask = getTrie4Def (natToBits32 oq) emptyMask rawAccMask
      oMask = getTrie4Def (natToBits32 oq) emptyMask rawOvMask
      (ks, ams, oms, sks) = exportLiveMetaGo left (S s) isSkipFn repOld rawAccKind rawAccMask rawOvMask
  in (accK :: ks, aMask :: ams, oMask :: oms, isSk :: sks)

--------------------------------------------------------------------------------
-- Stage 4: ZipLex Token-Merge Adjacency Bitmatrix (`canMerge`)
--------------------------------------------------------------------------------

addLiveRevEdges : (depth : Nat) -> Nat -> List Int16 -> Trie4 (List Nat) -> Trie4 (List Nat)
addLiveRevEdges _ _ [] acc = acc
addLiveRevEdges d src (t :: ts) acc =
  if t < 0
    then addLiveRevEdges d src ts acc
    else addLiveRevEdges d src ts (modifyTrie4 d (natToBits32 (int16ToNat t)) [] (src ::) acc)

buildLiveRevAdjGo : (left : Nat) -> (s : Nat) -> (depth : Nat) ->
                    Trie4 (Vect nc Int16) -> Trie4 (List Nat) -> Trie4 (List Nat)
buildLiveRevAdjGo Z _ _ _ acc = acc
buildLiveRevAdjGo (S left) s d liveTrans acc =
  case getTrie4 (natToBits32 s) liveTrans of
    Nothing => buildLiveRevAdjGo left (S s) d liveTrans acc
    Just row => buildLiveRevAdjGo left (S s) d liveTrans (addLiveRevEdges d s (toList row) acc)

propagateReachToPreds : (depth : Nat) -> BitMask nTok -> List Nat ->
                        (Trie4 (BitMask nTok), FifoQueue Nat, Trie4 Bool) ->
                        (Trie4 (BitMask nTok), FifoQueue Nat, Trie4 Bool)
propagateReachToPreds _ _ [] st = st
propagateReachToPreds d srcMask (p :: ps) (reachTrie, wl, inWl) =
  let pk = natToBits32 p
      oldMask = getTrie4Def pk emptyMask reachTrie
      merged = union oldMask srcMask
  in if merged == oldMask
       then propagateReachToPreds d srcMask ps (reachTrie, wl, inWl)
       else
         let reachTrie' = setTrie4 d pk merged reachTrie
             (wl', inWl') =
               if getTrie4Def pk False inWl
                 then (wl, inWl)
                 else (pushFifo p wl, setTrie4 d pk True inWl)
         in propagateReachToPreds d srcMask ps (reachTrie', wl', inWl')

reachFixpointLoop : (fuel : Nat) -> (depth : Nat) -> Trie4 (List Nat) ->
                    Trie4 (BitMask nTok) -> FifoQueue Nat -> Trie4 Bool -> Trie4 (BitMask nTok)
reachFixpointLoop Z _ _ reachTrie _ _ = reachTrie
reachFixpointLoop (S fuel) d revAdj reachTrie wl inWl =
  case popFifo wl of
    Nothing => reachTrie
    Just (u, wlRest) =>
      let uk = natToBits32 u
          inWl1 = setTrie4 d uk False inWl
          uMask = getTrie4Def uk emptyMask reachTrie
          preds = getTrie4Def uk [] revAdj
          (reachTrie', wl', inWl') = propagateReachToPreds d uMask preds (reachTrie, wlRest, inWl1)
      in reachFixpointLoop fuel d revAdj reachTrie' wl' inWl'

seedReachWorklistGo : (left : Nat) -> (s : Nat) -> (depth : Nat) ->
                      Trie4 (BitMask nTok) -> (FifoQueue Nat, Trie4 Bool) -> (FifoQueue Nat, Trie4 Bool)
seedReachWorklistGo Z _ _ _ acc = acc
seedReachWorklistGo (S left) s d ovTrie (wl, inWl) =
  let sk = natToBits32 s
      m = getTrie4Def sk emptyMask ovTrie
  in if isEmpty m
       then seedReachWorklistGo left (S s) d ovTrie (wl, inWl)
       else seedReachWorklistGo left (S s) d ovTrie (pushFifo s wl, setTrie4 d sk True inWl)

computeReachToks : (nStates : Nat) -> (nTok : Nat) ->
                   Trie4 (Vect nc Int16) -> Trie4 (BitMask nTok) -> Trie4 (BitMask nTok)
computeReachToks nStates nTok liveTrans ovTrie =
  let d = depthFor nStates
      revAdj = buildLiveRevAdjGo nStates 0 d liveTrans TEmpty
      (wl0, inWl0) = seedReachWorklistGo nStates 0 d ovTrie (emptyFifo, TEmpty)
      fuel = nStates * S nTok + 1
  in reachFixpointLoop fuel d revAdj ovTrie wl0 inWl0

-- Single-token product BFS computing exact `canMerge[a] : BitMask nTok` for all `b` at once

expandMergePairs : (dPair : Nat) -> Bits32 -> List Int16 -> List Int16 ->
                   (Trie4 Bool, FifoQueue (Nat, Nat)) -> (Trie4 Bool, FifoQueue (Nat, Nat))
expandMergePairs _ _ [] _ st = st
expandMergePairs _ _ (_ :: _) [] st = st
expandMergePairs dPair stride (t1 :: ts1) (t2 :: ts2) (vis, q) =
  if t1 < 0 || t2 < 0
    then expandMergePairs dPair stride ts1 ts2 (vis, q)
    else
      let n1 = int16ToNat t1
          n2 = int16ToNat t2
          pk = natToBits32 n1 * stride + natToBits32 n2
      in if getTrie4Def pk False vis
           then expandMergePairs dPair stride ts1 ts2 (vis, q)
           else expandMergePairs dPair stride ts1 ts2
                  (setTrie4 dPair pk True vis, pushFifo (n1, n2) q)

seedMergeDepth1 : (dPair : Nat) -> Bits32 -> List Int16 -> List Nat ->
                  Trie4 (Vect nc Int16) ->
                  (Trie4 Bool, FifoQueue (Nat, Nat)) -> (Trie4 Bool, FifoQueue (Nat, Nat))
seedMergeDepth1 _ _ _ [] _ st = st
seedMergeDepth1 dPair stride startRow (qa :: qas) liveTrans st =
  case getTrie4 (natToBits32 qa) liveTrans of
    Nothing => seedMergeDepth1 dPair stride startRow qas liveTrans st
    Just rowA =>
      let st' = expandMergePairs dPair stride (toList rowA) startRow st
      in seedMergeDepth1 dPair stride startRow qas liveTrans st'

mergeBfsLoop : (fuel : Nat) -> (dPair : Nat) -> Bits32 ->
               Trie4 (Vect nc Int16) -> Trie4 Int16 ->
               Trie4 (BitMask nTok) -> Trie4 (BitMask nTok) ->
               Trie4 Bool -> FifoQueue (Nat, Nat) -> BitMask nTok -> BitMask nTok
mergeBfsLoop Z _ _ _ _ _ _ _ _ acc = acc
mergeBfsLoop (S fuel) dPair stride liveTrans accKindTrie ovTrie reachTrie vis q acc =
  case popFifo q of
    Nothing => acc
    Just ((q1, q2), qRest) =>
      let k1 = natToBits32 q1
          k2 = natToBits32 q2
          acc1 = if getTrie4Def k1 (-1) accKindTrie >= 0
                   then union acc (getTrie4Def k2 emptyMask reachTrie)
                   else acc
          acc2 = union acc1 (getTrie4Def k2 emptyMask ovTrie)
          (vis', q') =
            case (getTrie4 k1 liveTrans, getTrie4 k2 liveTrans) of
              (Just r1, Just r2) => expandMergePairs dPair stride (toList r1) (toList r2) (vis, qRest)
              (Nothing, Nothing) => (vis, qRest)
              (Nothing, Just _)  => (vis, qRest)
              (Just _, Nothing)  => (vis, qRest)
      in mergeBfsLoop fuel dPair stride liveTrans accKindTrie ovTrie reachTrie vis' q' acc2

collectTokStatesGo : (left : Nat) -> (s : Nat) -> Fin nTok -> Trie4 (BitMask nTok) ->
                     SnocList Nat -> List Nat
collectTokStatesGo Z _ _ _ acc = acc <>> []
collectTokStatesGo (S left) s tid ovTrie acc =
  if member tid (getTrie4Def (natToBits32 s) emptyMask ovTrie)
    then collectTokStatesGo left (S s) tid ovTrie (acc :< s)
    else collectTokStatesGo left (S s) tid ovTrie acc

computeCanMergeForTok : (nStates : Nat) -> (startS : Nat) ->
                        Trie4 (Vect nc Int16) -> Trie4 Int16 ->
                        Trie4 (BitMask nTok) -> Trie4 (BitMask nTok) ->
                        Fin nTok -> BitMask nTok
computeCanMergeForTok Z _ _ _ _ _ _ = emptyMask
computeCanMergeForTok nStates startS liveTrans accKindTrie ovTrie reachTrie tid =
  let aStates = collectTokStatesGo nStates 0 tid ovTrie [<] in
  case aStates of
    [] => emptyMask
    (_ :: _) =>
      case getTrie4 (natToBits32 startS) liveTrans of
        Nothing => emptyMask
        Just startRow =>
          let pairCap = nStates * nStates
              dPair = depthFor pairCap
              stride = natToBits32 nStates
              (vis0, q0) = seedMergeDepth1 dPair stride (toList startRow) aStates liveTrans (TEmpty, emptyFifo)
          in mergeBfsLoop (S pairCap) dPair stride liveTrans accKindTrie ovTrie reachTrie vis0 q0 emptyMask

computeCanMergeVect : (nStates : Nat) -> (startS : Nat) -> (nTok : Nat) ->
                      Trie4 (Vect nc Int16) -> Trie4 Int16 ->
                      Trie4 (BitMask nTok) -> Vect nTok (BitMask nTok)
computeCanMergeVect Z _ nTok _ _ _ = Data.Vect.replicate nTok emptyMask
computeCanMergeVect nStates startS nTok liveTrans accKindTrie ovTrie =
  let reachTrie = computeReachToks nStates nTok liveTrans ovTrie in
  map (computeCanMergeForTok nStates startS liveTrans accKindTrie ovTrie reachTrie) (allFinsVect nTok)

--------------------------------------------------------------------------------
-- Stage 5: Per-State Lazy Reps Analysis (`inNonAccCycle` via `tarjanScc`)
--------------------------------------------------------------------------------

rowNonAccTargets : (nStates : Nat) -> Trie4 Int16 -> List Int16 ->
                   BitMask nStates -> SnocList (Fin nStates) -> List (Fin nStates)
rowNonAccTargets _ _ [] _ acc = acc <>> []
rowNonAccTargets nStates accKindTrie (t :: ts) seen acc =
  if t < 0 then rowNonAccTargets nStates accKindTrie ts seen acc
  else
    let tn = int16ToNat t in
    if getTrie4Def (natToBits32 tn) (-1) accKindTrie >= 0
      then rowNonAccTargets nStates accKindTrie ts seen acc
      else case natToFin tn nStates of
        Nothing => rowNonAccTargets nStates accKindTrie ts seen acc
        Just tFin =>
          if member tFin seen
            then rowNonAccTargets nStates accKindTrie ts seen acc
            else rowNonAccTargets nStates accKindTrie ts (union seen (singleton tFin)) (acc :< tFin)

buildNonAccAdjTrieGo : (nStates : Nat) -> (depth : Nat) -> List (Fin nStates) ->
                       Trie4 (Vect nc Int16) -> Trie4 Int16 ->
                       Trie4 (List (Fin nStates)) -> Trie4 (List (Fin nStates))
buildNonAccAdjTrieGo _ _ [] _ _ acc = acc
buildNonAccAdjTrieGo nStates d (uFin :: us) liveTrans accKindTrie acc =
  let uk = natToBits32 (finToNat uFin) in
  if getTrie4Def uk (-1) accKindTrie >= 0
    then buildNonAccAdjTrieGo nStates d us liveTrans accKindTrie acc
    else case getTrie4 uk liveTrans of
      Nothing => buildNonAccAdjTrieGo nStates d us liveTrans accKindTrie acc
      Just row =>
        let nbrs = rowNonAccTargets nStates accKindTrie (toList row) emptyMask [<]
        in buildNonAccAdjTrieGo nStates d us liveTrans accKindTrie (setTrie4 d uk nbrs acc)

sccsToCycleMask : {nStates : Nat} -> (Fin nStates -> List (Fin nStates)) ->
                  List (List (Fin nStates)) -> BitMask nStates -> BitMask nStates
sccsToCycleMask _ [] acc = acc
sccsToCycleMask adj ([] :: rest) acc = sccsToCycleMask adj rest acc
sccsToCycleMask adj ([u] :: rest) acc =
  if elem u (adj u)
    then sccsToCycleMask adj rest (union acc (singleton u))
    else sccsToCycleMask adj rest acc
sccsToCycleMask adj (comp@(_ :: _ :: _) :: rest) acc =
  sccsToCycleMask adj rest (union acc (fromList comp))

computeNonAccCycleMask : (nStates : Nat) -> Trie4 (Vect nc Int16) ->
                         Trie4 Int16 -> BitMask nStates
computeNonAccCycleMask Z _ _ = emptyMask
computeNonAccCycleMask nStates liveTrans accKindTrie =
  let d = depthFor nStates
      adjTrie = buildNonAccAdjTrieGo nStates d (allFinsList nStates) liveTrans accKindTrie TEmpty
      adjFn : Fin nStates -> List (Fin nStates)
      adjFn u = getTrie4Def (natToBits32 (finToNat u)) [] adjTrie
      sccs = tarjanScc nStates adjFn
  in sccsToCycleMask adjFn sccs emptyMask

--------------------------------------------------------------------------------
-- Stage 6: SWAR Self-Loop Detection & Constant ASCII Literal Extraction
--------------------------------------------------------------------------------

asciiMaskBS : ByteSet
asciiMaskBS = rangeBS 0x00 0x7f

asciiSpaceBS : ByteSet
asciiSpaceBS = unionBS (rangeBS 0x09 0x0d) (singleBS 0x20)

asciiAlnumBS : ByteSet
asciiAlnumBS = unionBS (unionBS (rangeBS 0x30 0x39) (rangeBS 0x41 0x5a)) (rangeBS 0x61 0x7a)

asciiIdentUnderBS : ByteSet
asciiIdentUnderBS = unionBS asciiAlnumBS (singleBS 0x5f)

popCountBS : ByteSet -> Nat
popCountBS (MkByteSet w0 w1 w2 w3) =
  cast (popCount64 w0) + cast (popCount64 w1) + cast (popCount64 w2) + cast (popCount64 w3)

isSubsetBS : ByteSet -> ByteSet -> Bool
isSubsetBS sub sup = isEmptyBS (diffBS sub sup)

||| Classify a state's ASCII self-loop `ByteSet` into an exact SWAR fast-skip pattern.
public export
classifySwarLoop : ByteSet -> SwarSelfLoop
classifySwarLoop rawBS =
  let a = interBS rawBS asciiMaskBS
      cnt = popCountBS a
  in if cnt < 2 then SwarNone
     else if eqBS a asciiAlnumBS then SwarIdent False
     else if eqBS a asciiIdentUnderBS then SwarIdent True
     else if isSubsetBS a asciiSpaceBS && memberBS 0x20 a then SwarSpace a
     else case byteRangesBS a of
       [(lo, hi)] => SwarRange lo hi
       [(lo1, hi1), (lo2, hi2)] =>
         if hi1 <= 253 && hi1 + 2 == lo2
           then SwarRangeExcept lo1 hi2 (hi1 + 1) Nothing
           else if cnt >= 4 then SwarBitSet a else SwarNone
       [(lo1, hi1), (lo2, hi2), (lo3, hi3)] =>
         if hi1 <= 253 && hi1 + 2 == lo2 && hi2 <= 253 && hi2 + 2 == lo3
           then SwarRangeExcept lo1 hi3 (hi1 + 1) (Just (hi2 + 1))
           else if cnt >= 4 then SwarBitSet a else SwarNone
       [] => SwarNone
       (_ :: _ :: _ :: _ :: _) => if cnt >= 4 then SwarBitSet a else SwarNone

rowSelfLoopAscii : Int16 -> Vect k Int16 -> Vect k ByteSet -> ByteSet -> ByteSet
rowSelfLoopAscii _ [] [] acc = acc
rowSelfLoopAscii selfId (t :: ts) (bs :: bss) acc =
  let acc' = if t == selfId then unionBS acc (interBS bs asciiMaskBS) else acc
  in rowSelfLoopAscii selfId ts bss acc'

computeSelfLoopGo : (left : Nat) -> (s : Nat) -> {nClasses : Nat} ->
                    Vect nClasses ByteSet -> Trie4 (Vect nClasses Int16) ->
                    (Vect left ByteSet, Vect left SwarSelfLoop)
computeSelfLoopGo Z _ _ _ = ([], [])
computeSelfLoopGo (S left) s {nClasses} classSets liveTrans =
  let deadRow = Data.Vect.replicate nClasses (the Int16 (-1))
      row = getTrie4Def (natToBits32 s) deadRow liveTrans
      loopBS = rowSelfLoopAscii (natToInt16 s) row classSets emptyBS
      swar = classifySwarLoop loopBS
      (restBS, restSwar) = computeSelfLoopGo left (S s) classSets liveTrans
  in (loopBS :: restBS, swar :: restSwar)

-- Exact constant ASCII literal extraction (1 <= len <= 8)

extractConstBytes : Rx -> Maybe (List Bits8)
extractConstBytes RxEmpty = Nothing
extractConstBytes RxEps = Just []
extractConstBytes (RxBytes bs) =
  case singletonByteBS bs of
    Nothing => Nothing
    Just b  => Just [b]
extractConstBytes (RxSeq a b) =
  case extractConstBytes a of
    Nothing => Nothing
    Just xs =>
      case extractConstBytes b of
        Nothing => Nothing
        Just ys => Just (xs ++ ys)
extractConstBytes (RxAlt _ _) = Nothing
extractConstBytes (RxStar _) = Nothing
extractConstBytes (RxAnd _ _) = Nothing
extractConstBytes (RxNot _) = Nothing

allAsciiBytes : List Bits8 -> Bool
allAsciiBytes [] = True
allAsciiBytes (b :: bs) = b < 128 && allAsciiBytes bs

||| Extract the exact byte sequence of a short (`1 <= len <= 8`) constant ASCII
||| literal regex, or `Nothing` for non-constant, empty, non-ASCII, or long regexes.
public export
extractConstAscii : Rx -> Maybe (List Bits8)
extractConstAscii r =
  case extractConstBytes r of
    Nothing => Nothing
    Just bs =>
      let len = length bs in
      if len >= 1 && len <= 8 && allAsciiBytes bs
        then Just bs
        else Nothing

packBytesLE : Nat -> List Bits8 -> Bits64
packBytesLE _ [] = 0
packBytesLE shiftBits (b :: bs) =
  prim__or_Bits64
    (prim__shl_Bits64 (cast b) (cast shiftBits))
    (packBytesLE (shiftBits + 8) bs)

wordMaskForLen : Nat -> Bits64
wordMaskForLen Z = 0
wordMaskForLen n =
  if n >= 8 then 0xffffffffffffffff
  else prim__shl_Bits64 1 (cast (n * 8)) - 1

traceBytesDfa : {nClasses : Nat} -> ByteTable Bits8 -> Trie4 (Vect nClasses Int16) ->
                Int16 -> List Bits8 -> Int16
traceBytesDfa _ _ cur [] = cur
traceBytesDfa tbl liveTrans cur (b :: bs) =
  if cur < 0 then -1
  else
    let clsNat : Nat = cast (lookupByteTable tbl b) in
    case natToFin clsNat nClasses of
      Nothing => -1
      Just cFin =>
        case getTrie4 (natToBits32 (int16ToNat cur)) liveTrans of
          Nothing => -1
          Just row => traceBytesDfa tbl liveTrans (index cFin row) bs

rowHasLiveEdge : List Int16 -> Bool
rowHasLiveEdge [] = False
rowHasLiveEdge (t :: ts) = t >= 0 || rowHasLiveEdge ts

extractConstLiteralsGo : {nTok, nClasses : Nat} ->
                         (Fin nTok -> Rx) -> (Fin nTok -> Bool) ->
                         ByteTable Bits8 -> Trie4 (Vect nClasses Int16) ->
                         Trie4 Int16 -> Int16 -> List (Fin nTok) ->
                         SnocList (ConstLiteral nTok) -> List (ConstLiteral nTok)
extractConstLiteralsGo _ _ _ _ _ _ [] acc = acc <>> []
extractConstLiteralsGo rxOf isSkipOf tbl liveTrans accKindTrie startS (tid :: rest) acc =
  case extractConstAscii (rxOf tid) of
    Nothing => extractConstLiteralsGo rxOf isSkipOf tbl liveTrans accKindTrie startS rest acc
    Just bs =>
      let endS = traceBytesDfa tbl liveTrans startS bs
          wantKind = natToInt16 (finToNat tid)
      in if endS < 0 then
           extractConstLiteralsGo rxOf isSkipOf tbl liveTrans accKindTrie startS rest acc
         else
           let winKind = getTrie4Def (natToBits32 (int16ToNat endS)) (-1) accKindTrie in
           if winKind /= wantKind then
             extractConstLiteralsGo rxOf isSkipOf tbl liveTrans accKindTrie startS rest acc
           else
             let len = length bs
                 hasOut = case getTrie4 (natToBits32 (int16ToNat endS)) liveTrans of
                            Nothing => False
                            Just row => rowHasLiveEdge (toList row)
                 entry = MkConstLiteral
                           tid
                           bs
                           (cast len)
                           (packBytesLE 0 bs)
                           (wordMaskForLen len)
                           endS
                           (isSkipOf tid)
                           hasOut
             in extractConstLiteralsGo rxOf isSkipOf tbl liveTrans accKindTrie startS rest (acc :< entry)

--------------------------------------------------------------------------------
-- Stage 7: Top-Level Single-Pass Symbolic Boolean-Derivative Lexer Compiler
--------------------------------------------------------------------------------

isSkipRole : TokRole -> Bool
isSkipRole Parse = False
isSkipRole Skip  = True

buildIndList : {0 tok, rule : Type} -> Finite tok => {role : tok -> TokRole} ->
               {nClasses : Nat} -> Vect nClasses Bits8 ->
               LexSpec tok role -> Nat -> List (Fin (card {t = tok})) ->
               SnocList (ActiveTok (card {t = tok}) nClasses) ->
               SnocList (GrammarProblem tok rule) ->
               (List (ActiveTok (card {t = tok}) nClasses), List (GrammarProblem tok rule))
buildIndList _ _ _ [] metas probs = (metas <>> [], probs <>> [])
buildIndList reps spec pIdx (tid :: rest) metas probs =
  let tVal = fromFin tid
      decl = spec.decls tVal
      isEmptyOrNull = nullable decl.rx
  in if isEmptyOrNull then
       buildIndList reps spec (S pIdx) rest metas (probs :< EmptyTokenRegex tVal)
     else
       let ind = buildIndividualDfa reps decl.rx in
       if ind.startState == 0 then
         buildIndList reps spec (S pIdx) rest metas (probs :< EmptyTokenRegex tVal)
       else
         let entry = MkActiveTok pIdx tid (isSkipRole (role tVal)) decl.overlap ind
         in buildIndList reps spec (S pIdx) rest (metas :< entry) probs

anyOverlapActive : List (ActiveTok nTok nc) -> Bool
anyOverlapActive [] = False
anyOverlapActive (m :: ms) = (not m.isSkip && m.overlap) || anyOverlapActive ms

buildActiveTries : (depth : Nat) -> List (ActiveTok nTok nc) ->
                   Trie4 (IndDfa nc) -> Trie4 (ActiveTok nTok nc) ->
                   (Trie4 (IndDfa nc), Trie4 (ActiveTok nTok nc))
buildActiveTries _ [] indT metaT = (indT, metaT)
buildActiveTries d (m :: ms) indT metaT =
  let pk = natToBits32 m.prioIdx in
  buildActiveTries d ms (setTrie4 d pk m.dfa indT) (setTrie4 d pk m metaT)

emptyCompiledDfa : CompiledDfa 0
emptyCompiledDfa =
  let tbl = buildByteTable (\_ => the Bits8 0) in
  MkCompiledDfa
    0
    1
    (-1)
    1
    (buildClassOfByteVect tbl)
    tbl
    [0]
    [fullBS]
    []
    []
    []
    []
    []
    []
    []
    emptyMask
    False
    []
    []
    []
    []

finalizeCompiledDfa : {0 tok : Type} -> Finite tok => {role : tok -> TokRole} ->
                      {nc : Nat} -> (ns : Nat) ->
                      Int -> Nat ->
                      List (Fin (card {t = tok})) ->
                      ByteTable Bits8 ->
                      Vect 256 Bits8 ->
                      Vect nc ByteSet ->
                      Vect nc Bits8 ->
                      Trie4 (Vect nc Nat) ->
                      Trie4 Nat ->
                      Trie4 (Maybe (Fin (card {t = tok}))) ->
                      Trie4 (BitMask (card {t = tok})) ->
                      Trie4 (BitMask (card {t = tok})) ->
                      Vect (card {t = tok}) (BitMask (card {t = tok})) ->
                      List (Fin (card {t = tok}), Fin (card {t = tok})) ->
                      LexSpec tok role ->
                      CompiledDfa (card {t = tok})
finalizeCompiledDfa {tok} {role} {nc} ns startLiveInt startLiveNat prioOrder lut classOfByteVect clsSets clsReps
                    minTrans repOld rawAccKind rawAccMask rawOvMask coAcceptVect shadowedList spec =
  let dLive = depthFor ns
      transRows = exportLiveTransGo ns 0 minTrans
      transFlat = Data.Vect.concat transRows
      liveTransTrie = exportLiveTransTrieGo ns 0 dLive minTrans TEmpty
      isSkipFn = \tid : Fin (card {t = tok}) => isSkipRole (role (fromFin tid))
      metaRes = exportLiveMetaGo ns 0 isSkipFn repOld rawAccKind rawAccMask rawOvMask
      accKindVect = fst metaRes
      accMaskVect = fst (snd metaRes)
      ovMaskVect = fst (snd (snd metaRes))
      accSkipVect = snd (snd (snd metaRes))
      accKindTrie = vectToTrie accKindVect
      ovMaskTrie = vectToTrie ovMaskVect
      canMergeVect = computeCanMergeVect ns startLiveNat (card {t = tok}) liveTransTrie accKindTrie ovMaskTrie
      nonAccCyc = computeNonAccCycleMask ns liveTransTrie accKindTrie
      swarRes = computeSelfLoopGo ns 0 clsSets liveTransTrie
      selfLoopVect = fst swarRes
      swarVect = snd swarRes
      constLits = extractConstLiteralsGo
                    (\tid => (spec.decls (fromFin tid)).rx)
                    isSkipFn
                    lut
                    liveTransTrie
                    accKindTrie
                    (if startLiveInt < 0 then -1 else natToInt16 startLiveNat)
                    prioOrder
                    [<]
  in MkCompiledDfa
       ns
       nc
       startLiveInt
       (cast nc)
       classOfByteVect
       lut
       clsReps
       clsSets
       transFlat
       accKindVect
       accMaskVect
       ovMaskVect
       accSkipVect
       coAcceptVect
       canMergeVect
       nonAccCyc
       (not (isEmpty nonAccCyc))
       selfLoopVect
       swarVect
       constLits
       shadowedList

compileWithClasses : {0 tok, rule : Type} -> Finite tok => {role : tok -> TokRole} ->
                     {nc : Nat} ->
                     List (Fin (card {t = tok})) ->
                     ByteTable Bits8 ->
                     Vect nc ByteSet ->
                     Vect nc Bits8 ->
                     LexSpec tok role ->
                     Either (List (GrammarProblem tok rule)) (CompiledDfa (card {t = tok}))
compileWithClasses {tok} {rule} {role} {nc} prioOrder lut clsSets clsReps spec =
  let classOfByteVect = buildClassOfByteVect lut
      indRes = buildIndList {tok} {rule} {role} clsReps spec 0 prioOrder [<] [<]
      activeMetas = fst indRes
      probs = snd indRes
  in case probs of
       (_ :: _) => Left probs
       [] =>
         let dTok = depthFor (card {t = tok})
             tries = buildActiveTries dTok activeMetas TEmpty TEmpty
             indTrie = fst tries
             metaTrie = snd tries
             startActive = map (\m => (m.prioIdx, m.dfa.startState)) activeMetas
             deadRow = Data.Vect.replicate nc (the Nat 0)
             dMax = depthFor maxDfaStates
             prod0 = MkProdBuildState
                       (avlInsert (MkProdKey startActive) 1 ATip)
                       2
                       (pushFifo (1, startActive) emptyFifo)
                       (setTrie4 dMax 0 deadRow TEmpty)
                       (setTrie4 dMax 1 startActive (setTrie4 dMax 0 [] TEmpty))
             prodDone = buildProdLoop maxDfaStates dMax indTrie (allFinsVect nc) prod0
             rawCount = prodDone.nextId
             dRaw = depthFor rawCount
             hasAnyOv = anyOverlapActive activeMetas
             tag0 = MkTagAcc TEmpty TEmpty TEmpty TEmpty emptyMask TEmpty
             tagged = tagRawStatesGo (minus rawCount 1) 1 dRaw dTok hasAnyOv metaTrie prodDone.stateKeys tag0
             shadowedList = collectShadowed prioOrder tagged.emittedMask tagged.firstWinner [<]
             coAcceptVect = trieToVect (card {t = tok}) emptyMask tagged.coAcceptTrie
             -- Combined Hopcroft minimization preserving distinct `(acceptKind, acceptMask)`.
             -- Individual DFAs (`activeMetas`, `indTrie`, `metaTrie`) are not referenced past here!
             minProd = hopcroftMinimize rawCount 1 nc prodDone.trans
                         (\q =>
                           case getTrie4Def (natToBits32 q) Nothing tagged.rawAcceptKind of
                             Nothing => MkProdGroupKey Nothing
                             Just w  => MkProdGroupKey (Just (finToNat w, getTrie4Def (natToBits32 q) emptyMask tagged.rawAcceptMask)))
             ns = minus minProd.stateCount 1
             startLiveInt = if minProd.startState == 0 then the Int (-1) else cast (minus minProd.startState 1)
             startLiveNat = if minProd.startState == 0 then the Nat 0 else minus minProd.startState 1
         in Right (finalizeCompiledDfa {tok} {role} ns startLiveInt startLiveNat prioOrder lut
                     classOfByteVect clsSets clsReps minProd.trans minProd.repOld
                     tagged.rawAcceptKind tagged.rawAcceptMask tagged.rawOverlapMask
                     coAcceptVect shadowedList spec)

compileNonEmpty : {0 tok, rule : Type} -> Finite tok => {role : tok -> TokRole} ->
                  LexSpec tok role ->
                  Either (List (GrammarProblem tok rule)) (CompiledDfa (card {t = tok}))
compileNonEmpty {tok} {rule} {role} spec =
  let prioOrder = normalizePriority (map toFin (toList spec.priority))
      allRxs = map (\tid => (spec.decls (fromFin tid)).rx) prioOrder
      part = partitionRx allRxs
      clsPairs = map (\bs => (bs, fromMaybe 0 (lowestByteBS bs))) part.classes
      clsVect = Data.Vect.fromList clsPairs
  in compileWithClasses {tok} {rule} {role} prioOrder part.lookupTable (map fst clsVect) (map snd clsVect) spec

||| Compile a closed `LexSpec` into a minimized flat-table `CompiledDfa`.
||| Fails closed with `EmptyTokenRegex` if any token matches `ε` or has an empty
||| language (`L(rx) = ∅`). Shadowed tokens are recorded in `CompiledDfa.shadowed`.
public export
compileLexer : {0 tok, rule : Type} -> Finite tok => {role : tok -> TokRole} ->
               LexSpec tok role ->
               Either (List (GrammarProblem tok rule)) (CompiledDfa (card {t = tok}))
compileLexer {tok} {rule} {role} spec with (card {t = tok}) proof eqCard
  compileLexer {tok} {rule} {role} _ | Z = Right emptyCompiledDfa
  compileLexer {tok} {rule} {role} spec | S _ =
    rewrite sym eqCard in compileNonEmpty {tok} {rule} {role} spec

||| Strict variant of `compileLexer` that also rejects any shadowed tokens as
||| `ShadowedToken` grammar problems.
public export
compileLexerStrict : {0 tok, rule : Type} -> Finite tok => {role : tok -> TokRole} ->
                     LexSpec tok role ->
                     Either (List (GrammarProblem tok rule)) (CompiledDfa (card {t = tok}))
compileLexerStrict {tok} {rule} {role} spec =
  case compileLexer {tok} {rule} {role} spec of
    Left errs => Left errs
    Right dfa =>
      case shadowedProblems {tok} {rule} dfa of
        [] => Right dfa
        shErrs@(_ :: _) => Left shErrs
