-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared compiler graph algorithms and dense `HasIO` mutable arrays, vectors,
||| and 64-bit word bitsets built directly on `base`'s `Data.IOArray.Prims`
||| (zero external package dependencies, pure + HasIO, dual-compatible
||| with stock Idris 2 and `idris-llvm` strict-subset UIR lowering).
|||
||| - Pure `%default total` `tarjanScc`, `reachableBfs`, `hasCycle`,
|||   `fixpointBitSetsVect`, and `fixpointBitSets` over `Vect` and `BitMask`.
||| - `HasIO io =>` dense mutable `MutRef`, `MutArray`, `MutVec`, and
|||   `MutBitSet` for hot runtime/compiler passes inside `IO`.
module Typecomb.Compile.Graph

import Data.Bits
import Data.Fin
import Data.IOArray.Prims
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.Vect
import Typecomb.Core.BitMask
import Typecomb.Core.Finite

%default total

------------------------------------------------------------------------------
-- Pure Functional Tarjan SCC (Iterative, O(V + E), Reverse Topological Order)
------------------------------------------------------------------------------

record TarjanSt (n : Nat) where
  constructor MkTarjanSt
  remAdj : Vect n (List (Fin n))
  disc   : Vect n Nat
  low    : Vect n Nat
  onStk  : BitMask n
  tStk   : List (Fin n)
  cStk   : List (Fin n, Maybe (Fin n))
  timer  : Nat
  sccs   : SnocList (List (Fin n))

popSccPure : {n : Nat} -> (left : Nat) -> (target : Fin n) ->
             List (Fin n) -> BitMask n -> SnocList (Fin n) ->
             (List (Fin n), List (Fin n), BitMask n)
popSccPure Z _ stk onS acc = (acc <>> [], stk, onS)
popSccPure (S left) target [] onS acc = (acc <>> [], [], onS)
popSccPure (S left) target (u :: us) onS acc =
  let onS' = diff onS (singleton u)
      acc' = acc :< u
  in if u == target
       then (acc' <>> [], us, onS')
       else popSccPure left target us onS' acc'

tarjanDfsLoop : {n : Nat} -> (fuel : Nat) -> TarjanSt n -> TarjanSt n
tarjanDfsLoop Z st = st
tarjanDfsLoop (S fuel) st = case st.cStk of
  [] => st
  ((v, mPar) :: restCall) => case index v st.remAdj of
    (w :: ws) =>
      let remAdj' = replaceAt v ws st.remAdj
          dw = index w st.disc
      in if dw == 0
           then
             let t1 = S st.timer
                 st1 = MkTarjanSt
                         remAdj'
                         (replaceAt w t1 st.disc)
                         (replaceAt w t1 st.low)
                         (union st.onStk (singleton w))
                         (w :: st.tStk)
                         ((w, Just v) :: st.cStk)
                         t1
                         st.sccs
             in tarjanDfsLoop fuel st1
           else
             let low' = if member w st.onStk
                          then updateAt v (\lv => min lv dw) st.low
                          else st.low
                 st1 = MkTarjanSt remAdj' st.disc low' st.onStk st.tStk st.cStk st.timer st.sccs
             in tarjanDfsLoop fuel st1
    [] =>
      let lv = index v st.low
          dv = index v st.disc
          (sccs', tStk', onStk') =
            if lv == dv
              then let (comp, remStk, onS') = popSccPure n v st.tStk st.onStk [<]
                   in (st.sccs :< comp, remStk, onS')
              else (st.sccs, st.tStk, st.onStk)
          low' = case mPar of
                   Nothing => st.low
                   Just p  => updateAt p (\lp => min lp lv) st.low
          st1 = MkTarjanSt st.remAdj st.disc low' onStk' tStk' restCall st.timer sccs'
      in tarjanDfsLoop fuel st1

tarjanRoots : {n : Nat} -> (dfsFuel : Nat) -> List (Fin n) -> TarjanSt n -> TarjanSt n
tarjanRoots _ [] st = st
tarjanRoots dfsFuel (root :: rs) st =
  if index root st.disc /= 0
    then tarjanRoots dfsFuel rs st
    else
      let t1 = S st.timer
          st0 = MkTarjanSt
                  st.remAdj
                  (replaceAt root t1 st.disc)
                  (replaceAt root t1 st.low)
                  (union st.onStk (singleton root))
                  (root :: st.tStk)
                  [(root, Nothing)]
                  t1
                  st.sccs
          st1 = tarjanDfsLoop dfsFuel st0
      in tarjanRoots dfsFuel rs st1

||| Compute all strongly connected components of a directed graph on `Fin n`
||| in reverse topological order (sinks first, roots last).
||| Pure iterative O(V + E) using explicit stacks — zero call-stack overflow.
export
tarjanScc : (n : Nat) -> (Fin n -> List (Fin n)) -> List (List (Fin n))
tarjanScc Z _ = []
tarjanScc n adj =
  let vertsV = allFinsVect n
      adjV   = map adj vertsV
      totalEdges = foldl (\acc, nbrs => acc + length nbrs) 0 adjV
      dfsFuel = n + totalEdges + 1
      initSt = MkTarjanSt
                 adjV
                 (replicate n 0)
                 (replicate n 0)
                 emptyMask
                 []
                 []
                 0
                 [<]
      finalSt = tarjanRoots dfsFuel (toList vertsV) initSt
  in finalSt.sccs <>> []

------------------------------------------------------------------------------
-- Pure Functional Wave-by-Wave BFS Reachability
------------------------------------------------------------------------------

expandBfsWave : {n : Nat} -> (Fin n -> List (Fin n)) ->
                List (Fin n) -> BitMask n -> List (Fin n) ->
                (BitMask n, List (Fin n))
expandBfsWave _ [] vis nextW = (vis, nextW)
expandBfsWave adj (v :: vs) vis nextW =
  let (vis', nextW') = addNbrs (adj v) vis nextW
  in expandBfsWave adj vs vis' nextW'
  where
    addNbrs : List (Fin n) -> BitMask n -> List (Fin n) -> (BitMask n, List (Fin n))
    addNbrs [] v0 w0 = (v0, w0)
    addNbrs (x :: xs) v0 w0 =
      if member x v0
        then addNbrs xs v0 w0
        else addNbrs xs (union v0 (singleton x)) (x :: w0)

bfsWaves : {n : Nat} -> (fuel : Nat) -> (Fin n -> List (Fin n)) ->
           List (Fin n) -> BitMask n -> BitMask n
bfsWaves Z _ _ vis = vis
bfsWaves (S fuel) adj wave vis = case wave of
  [] => vis
  _  =>
    let (vis', nextW) = expandBfsWave adj wave vis []
    in bfsWaves fuel adj nextW vis'

seedWave : {n : Nat} -> List (Fin n) -> BitMask n -> List (Fin n) -> (BitMask n, List (Fin n))
seedWave [] vis w = (vis, w)
seedWave (r :: rs) vis w =
  if member r vis
    then seedWave rs vis w
    else seedWave rs (union vis (singleton r)) (r :: w)

||| Compute the `BitMask n` of all vertices reachable from `roots` via `adj`.
export
reachableBfs : (n : Nat) -> List (Fin n) -> (Fin n -> List (Fin n)) -> BitMask n
reachableBfs Z _ _ = emptyMask
reachableBfs n roots adj =
  let (vis0, wave0) = seedWave roots emptyMask []
  in bfsWaves n adj wave0 vis0

------------------------------------------------------------------------------
-- Pure Minimal Cycle Detection (O(V + E) fast path on DAGs)
------------------------------------------------------------------------------

findSelfLoop : List (Fin n) -> (Fin n -> List (Fin n)) -> Maybe (Fin n)
findSelfLoop [] _ = Nothing
findSelfLoop (v :: vs) adj =
  if elem v (adj v) then Just v else findSelfLoop vs adj

reconstructCyclePure : (left : Nat) -> (start : Fin n) -> (cur : Fin n) ->
                       Vect n (Maybe (Fin n)) -> List (Fin n) -> List (Fin n)
reconstructCyclePure Z _ _ _ acc = acc
reconstructCyclePure (S left) start cur parent acc =
  if cur == start
    then acc
    else case index cur parent of
           Nothing => acc
           Just p  => reconstructCyclePure left start p parent (p :: acc)

record CycBfsStep (n : Nat) where
  constructor MkCycBfsStep
  foundEnd : Maybe (Fin n)
  vis      : BitMask n
  parent   : Vect n (Maybe (Fin n))
  nextWave : List (Fin n)

expandCycNbrs : {n : Nat} -> (start, u : Fin n) -> List (Fin n) ->
                CycBfsStep n -> CycBfsStep n
expandCycNbrs _ _ [] st = st
expandCycNbrs start u (w :: ws) st = case st.foundEnd of
  Just _ => st
  Nothing =>
    if w == start
      then MkCycBfsStep (Just u) st.vis st.parent st.nextWave
      else if member w st.vis
        then expandCycNbrs start u ws st
        else expandCycNbrs start u ws
               (MkCycBfsStep Nothing
                             (union st.vis (singleton w))
                             (replaceAt w (Just u) st.parent)
                             (w :: st.nextWave))

expandCycWave : {n : Nat} -> (start : Fin n) -> (Fin n -> List (Fin n)) ->
                List (Fin n) -> CycBfsStep n -> CycBfsStep n
expandCycWave _ _ [] st = st
expandCycWave start adj (u :: us) st = case st.foundEnd of
  Just _  => st
  Nothing => expandCycWave start adj us (expandCycNbrs start u (adj u) st)

cycBfsLoop : {n : Nat} -> (fuel : Nat) -> (start : Fin n) ->
             (Fin n -> List (Fin n)) -> List (Fin n) ->
             BitMask n -> Vect n (Maybe (Fin n)) -> Maybe (List (Fin n))
cycBfsLoop Z _ _ _ _ _ = Nothing
cycBfsLoop (S fuel) start adj [] _ _ = Nothing
cycBfsLoop (S fuel) start adj wave vis par =
  let stepRes = expandCycWave start adj wave (MkCycBfsStep Nothing vis par [])
  in case stepRes.foundEnd of
       Just end => Just (reconstructCyclePure n start end stepRes.parent [end])
       Nothing  => cycBfsLoop fuel start adj stepRes.nextWave stepRes.vis stepRes.parent

shortestCycleFrom : (n : Nat) -> (start : Fin n) -> (Fin n -> List (Fin n)) -> Maybe (List (Fin n))
shortestCycleFrom Z _ _ = Nothing
shortestCycleFrom n start adj =
  let initRes = expandCycNbrs start start (adj start)
                  (MkCycBfsStep Nothing emptyMask (replicate n Nothing) [])
  in case initRes.foundEnd of
       Just _  => Just [start]
       Nothing => cycBfsLoop n start adj initRes.nextWave initRes.vis initRes.parent

pickShorter : Maybe (List (Fin n)) -> Maybe (List (Fin n)) -> Maybe (List (Fin n))
pickShorter Nothing b = b
pickShorter a Nothing = a
pickShorter (Just xs) (Just ys) =
  if length xs <= length ys then Just xs else Just ys

||| Check whether a directed graph on `Fin n` contains a cycle.
||| Returns `Nothing` if acyclic (in O(V + E)), or `Just cyc` with a minimal
||| directed simple cycle `[v0, v1, ..., vk]` (`v0 -> v1 -> ... -> vk -> v0`).
export
hasCycle : (n : Nat) -> (Fin n -> List (Fin n)) -> Maybe (List (Fin n))
hasCycle Z _ = Nothing
hasCycle n adj =
  case findSelfLoop (allFinsList n) adj of
    Just v  => Just [v]
    Nothing =>
      let sccs = tarjanScc n adj
          cyclicVerts = concatMap (\comp => case comp of
                                              (_ :: _ :: _) => comp
                                              _             => []) sccs
      in case cyclicVerts of
           [] => Nothing
           vs => foldl (\best, v => pickShorter best (shortestCycleFrom n v adj)) Nothing vs

------------------------------------------------------------------------------
-- Pure Word-Parallel 64-Bit Fixpoint Solver (FIRST / FOLLOW / Transitive Closure)
------------------------------------------------------------------------------

applySeeds : List (Fin n, BitMask nBits) -> Vect n (BitMask nBits) -> Vect n (BitMask nBits)
applySeeds [] sets = sets
applySeeds ((u, m) :: rest) sets =
  applySeeds rest (updateAt u (\cur => union cur m) sets)

buildOutFlows : List (Fin n, Fin n) -> Vect n (List (Fin n)) -> Vect n (List (Fin n))
buildOutFlows [] flows = flows
buildOutFlows ((src, dst) :: rest) flows =
  if src == dst
    then buildOutFlows rest flows
    else buildOutFlows rest (updateAt src (dst ::) flows)

propagateDsts : {n : Nat} -> BitMask nBits -> List (Fin n) ->
                Vect n (BitMask nBits) -> BitMask n -> List (Fin n) ->
                (Vect n (BitMask nBits), BitMask n, List (Fin n))
propagateDsts _ [] sets inWl wl = (sets, inWl, wl)
propagateDsts srcMask (v :: vs) sets inWl wl =
  let old = index v sets
      merged = union old srcMask
  in if merged /= old
       then
         let sets' = replaceAt v merged sets
         in if member v inWl
              then propagateDsts srcMask vs sets' inWl wl
              else propagateDsts srcMask vs sets' (union inWl (singleton v)) (v :: wl)
       else propagateDsts srcMask vs sets inWl wl

fixpointLoop : {n : Nat} -> (fuel : Nat) -> Vect n (List (Fin n)) ->
               Vect n (BitMask nBits) -> BitMask n -> List (Fin n) ->
               Vect n (BitMask nBits)
fixpointLoop Z _ sets _ _ = sets
fixpointLoop (S fuel) _ sets _ [] = sets
fixpointLoop (S fuel) outFlows sets inWl (u :: restWl) =
  let inWl0 = diff inWl (singleton u)
      srcMask = index u sets
      (sets', inWl', wl') = propagateDsts srcMask (index u outFlows) sets inWl0 restWl
  in fixpointLoop fuel outFlows sets' inWl' wl'

initWorklist : {n : Nat} -> List (Fin n) -> Vect n (BitMask nBits) ->
               BitMask n -> List (Fin n) -> (BitMask n, List (Fin n))
initWorklist [] _ inWl wl = (inWl, wl)
initWorklist (v :: vs) sets inWl wl =
  if isEmpty (index v sets)
    then initWorklist vs sets inWl wl
    else initWorklist vs sets (union inWl (singleton v)) (v :: wl)

||| Word-parallel 64-bit union fixpoint solver returning a dense `Vect n (BitMask nBits)`.
||| - `seeds`: initial `(node, mask)` contributions (multiple seeds for the same node are unioned).
||| - `flows`: propagation edges `(src, dst)` meaning `bits[dst] |= bits[src]`.
export
fixpointBitSetsVect : (n : Nat) -> (nBits : Nat) ->
                      List (Fin n, BitMask nBits) ->
                      List (Fin n, Fin n) ->
                      Vect n (BitMask nBits)
fixpointBitSetsVect Z _ _ _ = []
fixpointBitSetsVect n nBits seeds flows =
  let sets0 = applySeeds seeds (replicate n (emptyMask {n = nBits}))
      outFlows = buildOutFlows flows (replicate n [])
      (inWl0, wl0) = initWorklist (allFinsList n) sets0 emptyMask []
      maxPops = n * S nBits + 1
  in fixpointLoop maxPops outFlows sets0 inWl0 wl0

||| Word-parallel 64-bit union fixpoint solver returning `(node, mask)` pairs
||| in ascending `Fin n` order.
||| For each `(src, dst)` in `flows`, propagates `bits[dst] |= bits[src]`.
export
fixpointBitSets : (n : Nat) -> (nBits : Nat) ->
                  List (Fin n, BitMask nBits) ->
                  List (Fin n, Fin n) ->
                  List (Fin n, BitMask nBits)
fixpointBitSets n nBits seeds flows =
  let res = fixpointBitSetsVect n nBits seeds flows
  in toList (zip (allFinsVect n) res)

------------------------------------------------------------------------------
-- Dense HasIO Mutable Structures (Pure PrimIO / Raw IOArray Lowering)
------------------------------------------------------------------------------

copySlotsPrim : ArrayData a -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
copySlotsPrim _ _ _ Z w = MkIORes () w
copySlotsPrim src dst slot (S left) w =
  let MkIORes x w1 = prim__arrayGet src slot w
      MkIORes _ w2 = prim__arraySet dst slot x w1
  in copySlotsPrim src dst (slot + 1) left w2

fillSlotsPrim : ArrayData a -> (slot : Int) -> (left : Nat) -> a -> PrimIO ()
fillSlotsPrim _ _ Z _ w = MkIORes () w
fillSlotsPrim slots slot (S left) v w =
  let MkIORes _ w1 = prim__arraySet slots slot v w
  in fillSlotsPrim slots (slot + 1) left v w1

foldSlotsPrim : (acc -> Nat -> a -> acc) -> ArrayData a -> (idx : Nat) ->
                (slot : Int) -> (left : Nat) -> acc -> PrimIO acc
foldSlotsPrim _ _ _ _ Z acc w = MkIORes acc w
foldSlotsPrim f slots idx slot (S left) acc w =
  let MkIORes v w1 = prim__arrayGet slots slot w
  in foldSlotsPrim f slots (S idx) (slot + 1) left (f acc idx v) w1

------------------------------------------------------------------------------
-- MutRef: Single-Cell Mutable Reference in HasIO
------------------------------------------------------------------------------

export
data MutRef : Type -> Type where
  MkMutRef : ArrayData a -> MutRef a

export
newMutRef : HasIO io => a -> io (MutRef a)
newMutRef x = MkMutRef <$> primIO (prim__newArray 1 x)

export
readMutRef : HasIO io => MutRef a -> io a
readMutRef (MkMutRef cell) = primIO (prim__arrayGet cell 0)

export
writeMutRef : HasIO io => MutRef a -> a -> io ()
writeMutRef (MkMutRef cell) v = primIO (prim__arraySet cell 0 v)

export
modifyMutRef : HasIO io => MutRef a -> (a -> a) -> io ()
modifyMutRef r f = do
  cur <- readMutRef r
  writeMutRef r (f cur)

------------------------------------------------------------------------------
-- MutArray: Fixed-Length Dense O(1) Mutable Array in HasIO
------------------------------------------------------------------------------

export
data MutArray : (n : Nat) -> Type -> Type where
  MkMutArray : (len : Nat) -> (slots : ArrayData a) -> MutArray len a

export
newMutArray : HasIO io => (n : Nat) -> a -> io (MutArray n a)
newMutArray n v = MkMutArray n <$> primIO (prim__newArray (cast n) v)

export
mutArrayLen : MutArray n a -> Nat
mutArrayLen (MkMutArray len _) = len

export
fillMutArray : HasIO io => MutArray n a -> a -> io ()
fillMutArray (MkMutArray len slots) v = primIO (fillSlotsPrim slots 0 len v)

export
foldMutArray : HasIO io => (acc -> Nat -> a -> acc) -> acc -> MutArray n a -> io acc
foldMutArray f z (MkMutArray len slots) = primIO (foldSlotsPrim f slots 0 0 len z)

export
readMutArray : HasIO io => MutArray n a -> (i : Nat) -> {auto 0 ok : LT i n} -> io a
readMutArray (MkMutArray _ slots) i = primIO (prim__arrayGet slots (cast i))

export
writeMutArray : HasIO io => MutArray n a -> (i : Nat) -> {auto 0 ok : LT i n} -> a -> io ()
writeMutArray (MkMutArray _ slots) i v = primIO (prim__arraySet slots (cast i) v)

export
readMutArrayFin : HasIO io => MutArray n a -> Fin n -> io a
readMutArrayFin (MkMutArray _ slots) i = primIO (prim__arrayGet slots (finToInt i))

export
writeMutArrayFin : HasIO io => MutArray n a -> Fin n -> a -> io ()
writeMutArrayFin (MkMutArray _ slots) i v = primIO (prim__arraySet slots (finToInt i) v)

export
modifyMutArrayFin : HasIO io => MutArray n a -> Fin n -> (a -> a) -> io ()
modifyMutArrayFin arr i f = do
  cur <- readMutArrayFin arr i
  writeMutArrayFin arr i (f cur)

freezeMutArrayPrim : ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO (Vect left a)
freezeMutArrayPrim _ _ Z w = MkIORes [] w
freezeMutArrayPrim slots slot (S left) w =
  let MkIORes x  w1 = prim__arrayGet slots slot w
      MkIORes xs w2 = freezeMutArrayPrim slots (slot + 1) left w1
  in MkIORes (x :: xs) w2

export
freezeMutArrayVect : HasIO io => MutArray n a -> io (Vect n a)
freezeMutArrayVect (MkMutArray len slots) = primIO (freezeMutArrayPrim slots 0 len)

------------------------------------------------------------------------------
-- MutVec: Amortized O(1) Growable Mutable Vector in HasIO
------------------------------------------------------------------------------

record MutVecState (a : Type) where
  constructor MkMutVecState
  mvLen : Nat
  mvCap : Nat
  mvBuf : ArrayData (Maybe a)

export
data MutVec : Type -> Type where
  MkMutVec : ArrayData (MutVecState a) -> MutVec a

newMutVecPrim : Nat -> PrimIO (ArrayData (MutVecState a))
newMutVecPrim initCap w =
  let cap = max 8 initCap
      MkIORes buf  w1 = prim__newArray (cast cap) (the (Maybe a) Nothing) w
      MkIORes cell w2 = prim__newArray 1 (MkMutVecState 0 cap buf) w1
  in MkIORes cell w2

pushMutVecPrim : ArrayData (MutVecState a) -> a -> PrimIO ()
pushMutVecPrim cell x w =
  let MkIORes vs w1 = prim__arrayGet cell 0 w
  in if vs.mvLen < vs.mvCap
       then let MkIORes _ w2 = prim__arraySet vs.mvBuf (cast vs.mvLen) (Just x) w1
            in prim__arraySet cell 0 (MkMutVecState (S vs.mvLen) vs.mvCap vs.mvBuf) w2
       else let newCap = max 8 (vs.mvCap + vs.mvCap)
                MkIORes newBuf w2 = prim__newArray (cast newCap) (the (Maybe a) Nothing) w1
                MkIORes _      w3 = copySlotsPrim vs.mvBuf newBuf 0 vs.mvLen w2
                MkIORes _      w4 = prim__arraySet newBuf (cast vs.mvLen) (Just x) w3
            in prim__arraySet cell 0 (MkMutVecState (S vs.mvLen) newCap newBuf) w4

popMutVecPrim : ArrayData (MutVecState a) -> PrimIO (Maybe a)
popMutVecPrim cell w =
  let MkIORes vs w1 = prim__arrayGet cell 0 w
  in case vs.mvLen of
       Z => MkIORes Nothing w1
       S k =>
         let MkIORes mx w2 = prim__arrayGet vs.mvBuf (cast k) w1
             MkIORes _  w3 = prim__arraySet vs.mvBuf (cast k) Nothing w2
             MkIORes _  w4 = prim__arraySet cell 0 (MkMutVecState k vs.mvCap vs.mvBuf) w3
         in MkIORes mx w4

peekMutVecPrim : ArrayData (MutVecState a) -> PrimIO (Maybe a)
peekMutVecPrim cell w =
  let MkIORes vs w1 = prim__arrayGet cell 0 w
  in case vs.mvLen of
       Z   => MkIORes Nothing w1
       S k => prim__arrayGet vs.mvBuf (cast k) w1

readMutVecPrim : ArrayData (MutVecState a) -> Nat -> PrimIO (Maybe a)
readMutVecPrim cell i w =
  let MkIORes vs w1 = prim__arrayGet cell 0 w
  in if i < vs.mvLen
       then prim__arrayGet vs.mvBuf (cast i) w1
       else MkIORes Nothing w1

writeMutVecPrim : ArrayData (MutVecState a) -> Nat -> a -> PrimIO ()
writeMutVecPrim cell i x w =
  let MkIORes vs w1 = prim__arrayGet cell 0 w
  in if i < vs.mvLen
       then prim__arraySet vs.mvBuf (cast i) (Just x) w1
       else MkIORes () w1

clearMutVecPrim : ArrayData (MutVecState a) -> PrimIO ()
clearMutVecPrim cell w =
  let MkIORes vs w1 = prim__arrayGet cell 0 w
      MkIORes _  w2 = fillSlotsPrim vs.mvBuf 0 vs.mvLen Nothing w1
  in prim__arraySet cell 0 (MkMutVecState 0 vs.mvCap vs.mvBuf) w2

toListMutVecGo : ArrayData (Maybe a) -> (slot : Int) -> (left : Nat) -> SnocList a -> PrimIO (List a)
toListMutVecGo _ _ Z acc w = MkIORes (acc <>> []) w
toListMutVecGo buf slot (S left) acc w =
  let MkIORes mx w1 = prim__arrayGet buf slot w
      acc' = case mx of
               Just x  => acc :< x
               Nothing => acc
  in toListMutVecGo buf (slot + 1) left acc' w1

toListMutVecPrim : ArrayData (MutVecState a) -> PrimIO (List a)
toListMutVecPrim cell w =
  let MkIORes vs w1 = prim__arrayGet cell 0 w
  in toListMutVecGo vs.mvBuf 0 vs.mvLen [<] w1

export
newMutVec : HasIO io => (initCap : Nat) -> io (MutVec a)
newMutVec initCap = MkMutVec <$> primIO (newMutVecPrim initCap)

export
lenMutVec : HasIO io => MutVec a -> io Nat
lenMutVec (MkMutVec cell) = mvLen <$> primIO (prim__arrayGet cell 0)

export
isEmptyMutVec : HasIO io => MutVec a -> io Bool
isEmptyMutVec v = (== 0) <$> lenMutVec v

export
pushMutVec : HasIO io => MutVec a -> a -> io ()
pushMutVec (MkMutVec cell) x = primIO (pushMutVecPrim cell x)

export
popMutVec : HasIO io => MutVec a -> io (Maybe a)
popMutVec (MkMutVec cell) = primIO (popMutVecPrim cell)

export
peekMutVec : HasIO io => MutVec a -> io (Maybe a)
peekMutVec (MkMutVec cell) = primIO (peekMutVecPrim cell)

export
readMutVec : HasIO io => MutVec a -> Nat -> io (Maybe a)
readMutVec (MkMutVec cell) i = primIO (readMutVecPrim cell i)

export
writeMutVec : HasIO io => MutVec a -> Nat -> a -> io ()
writeMutVec (MkMutVec cell) i x = primIO (writeMutVecPrim cell i x)

export
clearMutVec : HasIO io => MutVec a -> io ()
clearMutVec (MkMutVec cell) = primIO (clearMutVecPrim cell)

export
toListMutVec : HasIO io => MutVec a -> io (List a)
toListMutVec (MkMutVec cell) = primIO (toListMutVecPrim cell)

------------------------------------------------------------------------------
-- MutBitSet: Packed 64-Bit Word Dense Mutable Bitset in HasIO
------------------------------------------------------------------------------

export
data MutBitSet : Type where
  MkMutBitSet : (nBits : Nat) -> (nWords : Nat) -> (words : ArrayData Bits64) -> MutBitSet

mutWordIndex : Nat -> Int
mutWordIndex b = cast (prim__shr_Bits64 (cast b) 6)

mutBitMask : Nat -> Bits64
mutBitMask b = prim__shl_Bits64 1 (prim__and_Bits64 (cast b) 63)

mutTailMask : Nat -> Bits64
mutTailMask Z = 0
mutTailMask nBits =
  let rem = modNatNZ nBits 64 ItIsSucc
  in if rem == 0 then 0xffffffffffffffff else prim__shl_Bits64 1 (cast rem) - 1

setBitPrim : ArrayData Bits64 -> Int -> Bits64 -> PrimIO ()
setBitPrim words wi mask w =
  let MkIORes cur w1 = prim__arrayGet words wi w
  in prim__arraySet words wi (prim__or_Bits64 cur mask) w1

clearBitPrim : ArrayData Bits64 -> Int -> Bits64 -> PrimIO ()
clearBitPrim words wi mask w =
  let MkIORes cur w1 = prim__arrayGet words wi w
  in prim__arraySet words wi (prim__and_Bits64 cur (prim__xor_Bits64 0xffffffffffffffff mask)) w1

testBitPrim : ArrayData Bits64 -> Int -> Bits64 -> PrimIO Bool
testBitPrim words wi mask w =
  let MkIORes cur w1 = prim__arrayGet words wi w
  in MkIORes (prim__and_Bits64 cur mask /= 0) w1

unionWordsPrim : ArrayData Bits64 -> ArrayData Bits64 -> (slot : Int) -> (left : Nat) -> Bits64 -> PrimIO ()
unionWordsPrim _ _ _ Z _ w = MkIORes () w
unionWordsPrim dst src slot (S Z) lastMask w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
  in prim__arraySet dst slot (prim__or_Bits64 d (prim__and_Bits64 s lastMask)) w2
unionWordsPrim dst src slot (S left) lastMask w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      MkIORes _ w3 = prim__arraySet dst slot (prim__or_Bits64 d s) w2
  in unionWordsPrim dst src (slot + 1) left lastMask w3

unionWordsChangedPrim : ArrayData Bits64 -> ArrayData Bits64 -> (slot : Int) -> (left : Nat) ->
                        Bits64 -> Bool -> PrimIO Bool
unionWordsChangedPrim _ _ _ Z _ changed w = MkIORes changed w
unionWordsChangedPrim dst src slot (S Z) lastMask changed w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      u = prim__or_Bits64 d (prim__and_Bits64 s lastMask)
  in if u /= d
       then let MkIORes _ w3 = prim__arraySet dst slot u w2 in MkIORes True w3
       else MkIORes changed w2
unionWordsChangedPrim dst src slot (S left) lastMask changed w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      u = prim__or_Bits64 d s
  in if u /= d
       then let MkIORes _ w3 = prim__arraySet dst slot u w2
            in unionWordsChangedPrim dst src (slot + 1) left lastMask True w3
       else unionWordsChangedPrim dst src (slot + 1) left lastMask changed w2

intersectWordsPrim : ArrayData Bits64 -> ArrayData Bits64 -> (slot : Int) -> (common, tailClear : Nat) -> PrimIO ()
intersectWordsPrim dst _ slot Z tailClear w = fillSlotsPrim dst slot tailClear 0 w
intersectWordsPrim dst src slot (S left) tailClear w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      MkIORes _ w3 = prim__arraySet dst slot (prim__and_Bits64 d s) w2
  in intersectWordsPrim dst src (slot + 1) left tailClear w3

isEmptyWordsPrim : ArrayData Bits64 -> (slot : Int) -> (left : Nat) -> PrimIO Bool
isEmptyWordsPrim _ _ Z w = MkIORes True w
isEmptyWordsPrim words slot (S left) w =
  let MkIORes x w1 = prim__arrayGet words slot w
  in if x /= 0 then MkIORes False w1 else isEmptyWordsPrim words (slot + 1) left w1

countWordsPrim : ArrayData Bits64 -> (slot : Int) -> (left : Nat) -> Nat -> PrimIO Nat
countWordsPrim _ _ Z acc w = MkIORes acc w
countWordsPrim words slot (S left) acc w =
  let MkIORes x w1 = prim__arrayGet words slot w
  in countWordsPrim words (slot + 1) left (acc + cast (popCount64 x)) w1

unionVectPrim : ArrayData Bits64 -> (slot : Int) -> (nw : Nat) -> Vect k Bits64 -> Bits64 -> PrimIO ()
unionVectPrim _ _ _ [] _ w = MkIORes () w
unionVectPrim _ _ Z _ _ w = MkIORes () w
unionVectPrim dst slot (S Z) (x :: _) lastMask w =
  let MkIORes d w1 = prim__arrayGet dst slot w
  in prim__arraySet dst slot (prim__or_Bits64 d (prim__and_Bits64 x lastMask)) w1
unionVectPrim dst slot (S remW) (x :: xs) lastMask w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes _ w2 = prim__arraySet dst slot (prim__or_Bits64 d x) w1
  in unionVectPrim dst (slot + 1) remW xs lastMask w2

readWordsExactPrim : ArrayData Bits64 -> (slot : Int) -> (avail : Nat) -> (want : Nat) -> PrimIO (Vect want Bits64)
readWordsExactPrim _ _ _ Z w = MkIORes [] w
readWordsExactPrim _ _ Z (S want) w = MkIORes (replicate (S want) 0) w
readWordsExactPrim arr slot (S avail) (S want) w =
  let MkIORes x  w1 = prim__arrayGet arr slot w
      MkIORes xs w2 = readWordsExactPrim arr (slot + 1) avail want w1
  in MkIORes (x :: xs) w2

forEachBitInWordIO : HasIO io => (base : Nat) -> (word : Bits64) -> (left : Nat) ->
                     (Nat -> io ()) -> io ()
forEachBitInWordIO _ _ Z _ = pure ()
forEachBitInWordIO base word (S left) f =
  if word == 0
    then pure ()
    else do
      when (prim__and_Bits64 word 1 /= 0) (f base)
      forEachBitInWordIO (S base) (prim__shr_Bits64 word 1) left f

forEachWordIO : HasIO io => ArrayData Bits64 -> (slot : Int) -> (base : Nat) ->
                (left : Nat) -> (Nat -> io ()) -> io ()
forEachWordIO _ _ _ Z _ = pure ()
forEachWordIO words slot base (S left) f = do
  word <- primIO (prim__arrayGet words slot)
  when (word /= 0) (forEachBitInWordIO base word 64 f)
  forEachWordIO words (slot + 1) (base + 64) left f

export
newMutBitSet : HasIO io => Nat -> io MutBitSet
newMutBitSet nBits = do
  let nw = wordCount nBits
  words <- primIO (prim__newArray (cast nw) (the Bits64 0))
  pure (MkMutBitSet nBits nw words)

export
mutBitSetCap : MutBitSet -> Nat
mutBitSetCap (MkMutBitSet nBits _ _) = nBits

export
setBitMut : HasIO io => MutBitSet -> Nat -> io ()
setBitMut (MkMutBitSet nBits _ words) b =
  when (b < nBits) (primIO (setBitPrim words (mutWordIndex b) (mutBitMask b)))

export
clearBitMut : HasIO io => MutBitSet -> Nat -> io ()
clearBitMut (MkMutBitSet nBits _ words) b =
  when (b < nBits) (primIO (clearBitPrim words (mutWordIndex b) (mutBitMask b)))

export
testBitMut : HasIO io => MutBitSet -> Nat -> io Bool
testBitMut (MkMutBitSet nBits _ words) b =
  if b < nBits
    then primIO (testBitPrim words (mutWordIndex b) (mutBitMask b))
    else pure False

export
unionInPlaceMut : HasIO io => MutBitSet -> MutBitSet -> io ()
unionInPlaceMut (MkMutBitSet dstN dstW dst) (MkMutBitSet srcN srcW src) =
  let mask = if dstN < srcN then mutTailMask dstN else 0xffffffffffffffff
  in primIO (unionWordsPrim dst src 0 (min dstW srcW) mask)

export
unionInPlaceChangedMut : HasIO io => MutBitSet -> MutBitSet -> io Bool
unionInPlaceChangedMut (MkMutBitSet dstN dstW dst) (MkMutBitSet srcN srcW src) =
  let mask = if dstN < srcN then mutTailMask dstN else 0xffffffffffffffff
  in primIO (unionWordsChangedPrim dst src 0 (min dstW srcW) mask False)

export
intersectInPlaceMut : HasIO io => MutBitSet -> MutBitSet -> io ()
intersectInPlaceMut (MkMutBitSet _ dstW dst) (MkMutBitSet _ srcW src) =
  let common = min dstW srcW
      tailClear = minus dstW common
  in primIO (intersectWordsPrim dst src 0 common tailClear)

export
clearAllMut : HasIO io => MutBitSet -> io ()
clearAllMut (MkMutBitSet _ nw words) = primIO (fillSlotsPrim words 0 nw 0)

export
isEmptyMut : HasIO io => MutBitSet -> io Bool
isEmptyMut (MkMutBitSet _ nw words) = primIO (isEmptyWordsPrim words 0 nw)

export
countBitsMut : HasIO io => MutBitSet -> io Nat
countBitsMut (MkMutBitSet _ nw words) = primIO (countWordsPrim words 0 nw 0)

export
forEachBitMut : HasIO io => MutBitSet -> (Nat -> io ()) -> io ()
forEachBitMut (MkMutBitSet _ nw words) f = forEachWordIO words 0 0 nw f

export
unionBitMaskMut : HasIO io => MutBitSet -> BitMask n -> io ()
unionBitMaskMut (MkMutBitSet nBits nw words) (SmallMask w) =
  when (nw > 0) $
    let m = if nw == 1 then prim__and_Bits64 w (mutTailMask nBits) else w
    in primIO (setBitPrim words 0 m)
unionBitMaskMut (MkMutBitSet nBits nw words) (BigMask ws) =
  primIO (unionVectPrim words 0 nw ws (mutTailMask nBits))

export
toBitMaskMut : HasIO io => (n : Nat) -> MutBitSet -> io (BitMask n)
toBitMaskMut n (MkMutBitSet _ nw words) =
  if n == 0 || nw == 0
    then pure emptyMask
    else if n <= 64
      then do
        w0 <- primIO (prim__arrayGet words 0)
        pure (SmallMask (prim__and_Bits64 w0 (mutTailMask n)))
      else do
        ws <- primIO (readWordsExactPrim words 0 nw (wordCount n))
        pure (fromWords {n} ws)

------------------------------------------------------------------------------
-- Strictly Tail-Recursive Monadic Loop Combinators
------------------------------------------------------------------------------

forRangeMGo : Monad m => (i, left : Nat) -> (Nat -> m ()) -> m ()
forRangeMGo _ Z _ = pure ()
forRangeMGo i (S left) f = do
  f i
  forRangeMGo (S i) left f

export
forRangeM : Monad m => (lo, hi : Nat) -> (Nat -> m ()) -> m ()
forRangeM lo hi f = forRangeMGo lo (minus hi lo) f

forDownMGo : Monad m => (left : Nat) -> (Nat -> m ()) -> m ()
forDownMGo Z _ = pure ()
forDownMGo (S k) f = do
  f k
  forDownMGo k f

export
forDownM : Monad m => (hi : Nat) -> (Nat -> m ()) -> m ()
forDownM hi f = forDownMGo hi f

export
forEachM : Monad m => List a -> (a -> m ()) -> m ()
forEachM [] _ = pure ()
forEachM (x :: xs) f = do
  f x
  forEachM xs f

foldRangeMGo : Monad m => (i, left : Nat) -> acc -> (acc -> Nat -> m acc) -> m acc
foldRangeMGo _ Z acc _ = pure acc
foldRangeMGo i (S left) acc f = do
  acc1 <- f acc i
  foldRangeMGo (S i) left acc1 f

export
foldRangeM : Monad m => (lo, hi : Nat) -> acc -> (acc -> Nat -> m acc) -> m acc
foldRangeM lo hi init f = foldRangeMGo lo (minus hi lo) init f

export
whileFuelM : Monad m => Nat -> m Bool -> m ()
whileFuelM Z _ = pure ()
whileFuelM (S k) cond = do
  keepGoing <- cond
  when keepGoing (whileFuelM k cond)
