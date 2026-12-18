-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Algebraic law fusion, `FoldMany` / nested-`Alt` / `Select` canonical
||| desugaring, unreachable-rule pruning via `Graph.reachableBfs`, and
||| unforgeable `Productive` null-cycle certification via `Graph.hasCycle` /
||| `Graph.tarjanScc`.
module Typecomb.Compile.Optimize

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.Vect
import Typecomb.Compile.Graph
import public Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn

%default total

------------------------------------------------------------------------------
-- Algebraic Law Fusion on `SynAst`
------------------------------------------------------------------------------

seqNorm : SynAst nTok nRule -> SynAst nTok nRule -> SynAst nTok nRule
seqNorm AstFail _ = AstFail
seqNorm _ AstFail = AstFail
seqNorm AstPure b = b
seqNorm a AstPure = a
seqNorm (AstSeq a1 a2) b = seqNorm a1 (seqNorm a2 b)
seqNorm a b = AstSeq a b

altNorm : SynAst nTok nRule -> SynAst nTok nRule -> SynAst nTok nRule
altNorm AstFail b = b
altNorm a AstFail = a
altNorm (AstAlt a1 a2) b = altNorm a1 (altNorm a2 b)
altNorm a b = AstAlt a b

isFailAst : SynAst nTok nRule -> Bool
isFailAst AstFail          = True
isFailAst AstPure          = False
isFailAst (AstTok _)       = False
isFailAst (AstSeq _ _)     = False
isFailAst (AstAlt _ _)     = False
isFailAst (AstSelect _ _)  = False
isFailAst (AstRef _ _)     = False
isFailAst (AstGuard _ _ _) = False
isFailAst (AstFoldMany _)  = False
isFailAst (AstSpanned _)   = False
isFailAst (AstControl _ _) = False

||| Apply algebraic identities to a `SynAst`:
||| - Strip transparent `AstSpanned`
||| - Prune `Fail` branches (`Fail · e -> Fail`, `e · Fail -> Fail`, `Fail | e -> e`)
||| - Eliminate `Pure` identities (`Pure · e -> e`, `e · Pure -> e`)
||| - Flatten nested `Seq` and `Alt` into canonical right-associated form
||| - Simplify trivial `Guard` (`True`/`False` on `Pure`/`Fail`) and `FoldMany Fail`
export
optimizeAst : SynAst nTok nRule -> SynAst nTok nRule
optimizeAst AstFail = AstFail
optimizeAst AstPure = AstPure
optimizeAst (AstTok t) = AstTok t
optimizeAst (AstSeq a b) = seqNorm (optimizeAst a) (optimizeAst b)
optimizeAst (AstAlt a b) = altNorm (optimizeAst a) (optimizeAst b)
optimizeAst (AstSelect u f) =
  let u' = optimizeAst u
      f' = optimizeAst f
  in if isFailAst u' then AstFail else AstSelect u' f'
optimizeAst (AstRef r mask) = AstRef r mask
optimizeAst (AstGuard pos look body) =
  let look' = optimizeAst look
      body' = optimizeAst body
  in if isFailAst body'
       then AstFail
       else case look' of
              AstPure => if pos then body' else AstFail
              AstFail => if pos then AstFail else body'
              AstTok t => AstGuard pos (AstTok t) body'
              AstSeq x y => AstGuard pos (AstSeq x y) body'
              AstAlt x y => AstGuard pos (AstAlt x y) body'
              AstSelect x y => AstGuard pos (AstSelect x y) body'
              AstRef r m => AstGuard pos (AstRef r m) body'
              AstGuard p l b => AstGuard pos (AstGuard p l b) body'
              AstFoldMany b => AstGuard pos (AstFoldMany b) body'
              AstSpanned e => AstGuard pos (AstSpanned e) body'
              AstControl op e => AstGuard pos (AstControl op e) body'
optimizeAst (AstFoldMany body) =
  let body' = optimizeAst body
  in if isFailAst body' then AstPure else AstFoldMany body'
optimizeAst (AstSpanned inner) = optimizeAst inner
optimizeAst (AstControl op inner) =
  let inner' = optimizeAst inner
  in if isFailAst inner' then AstFail else AstControl op inner'

------------------------------------------------------------------------------
-- Canonical Desugaring: `FoldMany`, Nested `Alt`, and `Select`
------------------------------------------------------------------------------

data RawAst : (nTok : Nat) -> Type where
  RFail     : RawAst nTok
  RPure     : RawAst nTok
  RTok      : TokId nTok -> RawAst nTok
  RSeq      : RawAst nTok -> RawAst nTok -> RawAst nTok
  RAlt      : RawAst nTok -> RawAst nTok -> RawAst nTok
  RRef      : Nat -> Bits64 -> RawAst nTok
  RGuard    : Bool -> RawAst nTok -> RawAst nTok -> RawAst nTok
  RControl  : ControlOp -> RawAst nTok -> RawAst nTok

record RawPrecBranch (nTok, nGroups : Nat) where
  constructor MkRawPrecBranch
  origBranch : Nat
  prec       : PrecSpec (Fin nGroups)
  body       : RawAst nTok

data RawRuleBody : (nTok : Nat) -> Type where
  RawPlain : RawAst nTok -> RawRuleBody nTok
  RawPrec  : (nGroups : Nat) -> CorePrecDag nGroups ->
             List (RawPrecBranch nTok nGroups) -> RawRuleBody nTok

record DesugarSt (nTok : Nat) where
  constructor MkDesugarSt
  nextId     : Nat
  auxRules   : SnocList (Nat, RawRuleBody nTok)
  usesSelect : Bool

allocAux : RawRuleBody nTok -> DesugarSt nTok -> (Nat, DesugarSt nTok)
allocAux body st =
  let rid = st.nextId
  in (rid, MkDesugarSt (S rid) (st.auxRules :< (rid, body)) st.usesSelect)

rawSeq : RawAst nTok -> RawAst nTok -> RawAst nTok
rawSeq RFail _ = RFail
rawSeq _ RFail = RFail
rawSeq RPure b = b
rawSeq a RPure = a
rawSeq (RSeq a1 a2) b = rawSeq a1 (rawSeq a2 b)
rawSeq a b = RSeq a b

rawAlt : RawAst nTok -> RawAst nTok -> RawAst nTok
rawAlt RFail b = b
rawAlt a RFail = a
rawAlt (RAlt a1 a2) b = rawAlt a1 (rawAlt a2 b)
rawAlt a b = RAlt a b

-- Lower a lookahead expression directly without lifting `Alt`s (only token FIRST is needed).
lowerLookRaw : SynAst nTok nRule -> RawAst nTok
lowerLookRaw AstFail = RFail
lowerLookRaw AstPure = RPure
lowerLookRaw (AstTok t) = RTok t
lowerLookRaw (AstSeq a b) = rawSeq (lowerLookRaw a) (lowerLookRaw b)
lowerLookRaw (AstAlt a b) = rawAlt (lowerLookRaw a) (lowerLookRaw b)
lowerLookRaw (AstSelect u _) = lowerLookRaw u
lowerLookRaw (AstRef r m) = RRef (finToNat (finOf r)) m
lowerLookRaw (AstGuard p l b) = RGuard p (lowerLookRaw l) (lowerLookRaw b)
lowerLookRaw (AstFoldMany b) = lowerLookRaw b
lowerLookRaw (AstSpanned e) = lowerLookRaw e
lowerLookRaw (AstControl op e) = RControl op (lowerLookRaw e)

-- Desugar an AST in expression position (`allowAlt = True` at top level of a rule,
-- `allowAlt = False` inside `Seq` / `Control` / `Guard` body where nested `Alt` is lifted).
desugarAst : (allowAlt : Bool) -> SynAst nTok nRule -> DesugarSt nTok -> (RawAst nTok, DesugarSt nTok)
desugarAst _ AstFail st = (RFail, st)
desugarAst _ AstPure st = (RPure, st)
desugarAst _ (AstTok t) st = (RTok t, st)
desugarAst _ (AstSeq a b) st =
  let (a', st1) = desugarAst False a st
      (b', st2) = desugarAst False b st1
  in (rawSeq a' b', st2)
desugarAst True (AstAlt a b) st =
  let (a', st1) = desugarAst True a st
      (b', st2) = desugarAst True b st1
  in (rawAlt a' b', st2)
desugarAst False (AstAlt a b) st =
  let (a', st1) = desugarAst True a st
      (b', st2) = desugarAst True b st1
      body      = rawAlt a' b'
  in case body of
       RFail => (RFail, st2)
       RPure => (RPure, st2)
       RTok t => (RTok t, st2)
       RSeq x y => (RSeq x y, st2)
       RRef r m => (RRef r m, st2)
       RGuard p l bd => (RGuard p l bd, st2)
       RControl op e => (RControl op e, st2)
       RAlt x y =>
         let (aid, st3) = allocAux (RawPlain (RAlt x y)) st2
         in (RRef aid 0, st3)
desugarAst _ (AstSelect u f) st =
  let st0 = MkDesugarSt st.nextId st.auxRules True
      (u', st1) = desugarAst False u st0
      (f', st2) = desugarAst True f st1
  in case f' of
       RFail => (u', st2)
       RPure => (u', st2)
       RTok t =>
         let (sid, st3) = allocAux (RawPlain (rawAlt (RTok t) RPure)) st2
         in (rawSeq u' (RRef sid 0), st3)
       RSeq x y =>
         let (sid, st3) = allocAux (RawPlain (rawAlt (RSeq x y) RPure)) st2
         in (rawSeq u' (RRef sid 0), st3)
       RAlt x y =>
         let (sid, st3) = allocAux (RawPlain (rawAlt (RAlt x y) RPure)) st2
         in (rawSeq u' (RRef sid 0), st3)
       RRef r m =>
         let (sid, st3) = allocAux (RawPlain (rawAlt (RRef r m) RPure)) st2
         in (rawSeq u' (RRef sid 0), st3)
       RGuard p l b =>
         let (sid, st3) = allocAux (RawPlain (rawAlt (RGuard p l b) RPure)) st2
         in (rawSeq u' (RRef sid 0), st3)
       RControl op e =>
         let (sid, st3) = allocAux (RawPlain (rawAlt (RControl op e) RPure)) st2
         in (rawSeq u' (RRef sid 0), st3)
desugarAst _ (AstRef r mask) st = (RRef (finToNat (finOf r)) mask, st)
desugarAst _ (AstGuard pos look body) st =
  let look' = lowerLookRaw look
      (body', st1) = desugarAst False body st
  in (RGuard pos look' body', st1)
desugarAst _ (AstFoldMany body) st =
  -- Canonical right-recursive auxiliary rule: R_many -> body · R_many | ε
  -- Preserves Danielsson non-nullability of `body` (zero null cycles).
  let (body', st1) = desugarAst False body st
  in case body' of
       RFail => (RPure, st1)
       RPure =>
         let mid = st1.nextId
             recBody = RawPlain (rawAlt (rawSeq RPure (RRef mid 0)) RPure)
             st2 = MkDesugarSt (S mid) (st1.auxRules :< (mid, recBody)) st1.usesSelect
         in (RRef mid 0, st2)
       RTok t =>
         let mid = st1.nextId
             recBody = RawPlain (rawAlt (rawSeq (RTok t) (RRef mid 0)) RPure)
             st2 = MkDesugarSt (S mid) (st1.auxRules :< (mid, recBody)) st1.usesSelect
         in (RRef mid 0, st2)
       RSeq x y =>
         let mid = st1.nextId
             recBody = RawPlain (rawAlt (rawSeq (RSeq x y) (RRef mid 0)) RPure)
             st2 = MkDesugarSt (S mid) (st1.auxRules :< (mid, recBody)) st1.usesSelect
         in (RRef mid 0, st2)
       RAlt x y =>
         let mid = st1.nextId
             recBody = RawPlain (rawAlt (rawSeq (RAlt x y) (RRef mid 0)) RPure)
             st2 = MkDesugarSt (S mid) (st1.auxRules :< (mid, recBody)) st1.usesSelect
         in (RRef mid 0, st2)
       RRef r m =>
         let mid = st1.nextId
             recBody = RawPlain (rawAlt (rawSeq (RRef r m) (RRef mid 0)) RPure)
             st2 = MkDesugarSt (S mid) (st1.auxRules :< (mid, recBody)) st1.usesSelect
         in (RRef mid 0, st2)
       RGuard p l b =>
         let mid = st1.nextId
             recBody = RawPlain (rawAlt (rawSeq (RGuard p l b) (RRef mid 0)) RPure)
             st2 = MkDesugarSt (S mid) (st1.auxRules :< (mid, recBody)) st1.usesSelect
         in (RRef mid 0, st2)
       RControl op e =>
         let mid = st1.nextId
             recBody = RawPlain (rawAlt (rawSeq (RControl op e) (RRef mid 0)) RPure)
             st2 = MkDesugarSt (S mid) (st1.auxRules :< (mid, recBody)) st1.usesSelect
         in (RRef mid 0, st2)
desugarAst allowAlt (AstSpanned inner) st = desugarAst allowAlt inner st
desugarAst _ (AstControl op inner) st =
  let (inner', st1) = desugarAst False inner st
  in (RControl op inner', st1)

splitTopAlts : SynAst nTok nRule -> List (SynAst nTok nRule)
splitTopAlts AstFail              = []
splitTopAlts AstPure              = [AstPure]
splitTopAlts (AstTok t)           = [AstTok t]
splitTopAlts (AstSeq a b)         = [AstSeq a b]
splitTopAlts (AstAlt a b)         = splitTopAlts a ++ splitTopAlts b
splitTopAlts (AstSelect u f)      = [AstSelect u f]
splitTopAlts (AstRef r m)         = [AstRef r m]
splitTopAlts (AstGuard p l b)     = [AstGuard p l b]
splitTopAlts (AstFoldMany b)      = [AstFoldMany b]
splitTopAlts (AstSpanned e)       = [AstSpanned e]
splitTopAlts (AstControl op e)    = [AstControl op e]

desugarPrecAlts : Nat -> PrecSpec (Fin nGroups) -> List (SynAst nTok nRule) ->
                  DesugarSt nTok -> (List (RawPrecBranch nTok nGroups), DesugarSt nTok)
desugarPrecAlts _ _ [] st = ([], st)
desugarPrecAlts origBr prec (a :: as) st =
  let (a', st1) = desugarAst False a st
      (rest, st2) = desugarPrecAlts origBr prec as st1
  in case a' of
       RFail => (rest, st2)
       RPure => (MkRawPrecBranch origBr prec RPure :: rest, st2)
       RTok t => (MkRawPrecBranch origBr prec (RTok t) :: rest, st2)
       RSeq x y => (MkRawPrecBranch origBr prec (RSeq x y) :: rest, st2)
       RAlt x y => (MkRawPrecBranch origBr prec (RAlt x y) :: rest, st2)
       RRef r m => (MkRawPrecBranch origBr prec (RRef r m) :: rest, st2)
       RGuard p l b => (MkRawPrecBranch origBr prec (RGuard p l b) :: rest, st2)
       RControl op e => (MkRawPrecBranch origBr prec (RControl op e) :: rest, st2)

desugarPrecBranches : List (CorePrecBranch nTok nRule nGroups) -> DesugarSt nTok ->
                      (List (RawPrecBranch nTok nGroups), DesugarSt nTok)
desugarPrecBranches [] st = ([], st)
desugarPrecBranches (br :: brs) st =
  let optBody = optimizeAst br.body
      alts = splitTopAlts optBody
      (bs1, st1) = desugarPrecAlts br.origBranch br.prec alts st
      (bs2, st2) = desugarPrecBranches brs st1
  in (bs1 ++ bs2, st2)

desugarRuleBody : CoreRuleBody nTok nRule -> DesugarSt nTok -> (RawRuleBody nTok, DesugarSt nTok)
desugarRuleBody (CorePlain body) st =
  let (raw, st1) = desugarAst True (optimizeAst body) st
  in (RawPlain raw, st1)
desugarRuleBody (CorePrec nG dag brs) st =
  let (rbrs, st1) = desugarPrecBranches brs st
  in (RawPrec nG dag rbrs, st1)

desugarAllRules : Vect k (CoreRuleBody nTok nRule) -> DesugarSt nTok ->
                  (Vect k (RawRuleBody nTok), DesugarSt nTok)
desugarAllRules [] st = ([], st)
desugarAllRules (b :: bs) st =
  let (b', st1) = desugarRuleBody b st
      (bs', st2) = desugarAllRules bs st1
  in (b' :: bs', st2)

-- Re-index a `RawAst` back into `Fin nTotal` (bounded totally by `S k`).
finOrZero : (n : Nat) -> (k : Nat) -> Fin (S n)
finOrZero n k = case natToFin k (S n) of
  Just i  => i
  Nothing => FZ

rawToAst : {n : Nat} -> RawAst nTok -> SynAst nTok (S n)
rawToAst RFail = AstFail
rawToAst RPure = AstPure
rawToAst (RTok t) = AstTok t
rawToAst (RSeq a b) = AstSeq (rawToAst a) (rawToAst b)
rawToAst (RAlt a b) = AstAlt (rawToAst a) (rawToAst b)
rawToAst {n} (RRef r m) = AstRef (MkRuleId (finOrZero n r)) m
rawToAst (RGuard p l b) = AstGuard p (rawToAst l) (rawToAst b)
rawToAst (RControl op e) = AstControl op (rawToAst e)

rawToRuleBody : {n : Nat} -> RawRuleBody nTok -> CoreRuleBody nTok (S n)
rawToRuleBody (RawPlain body) = CorePlain (optimizeAst (rawToAst body))
rawToRuleBody (RawPrec nG dag brs) =
  CorePrec nG dag
    (map (\b => MkCorePrecBranch b.origBranch b.prec (optimizeAst (rawToAst b.body))) brs)

desugarCoreGrammar : CoreGrammar nTok -> CoreGrammar nTok
desugarCoreGrammar g@(MkCoreGrammar Z _ _ _ _ _ _) = g
desugarCoreGrammar (MkCoreGrammar (S k) origCnt entry origVec rulesVec roleFn usesSel) =
  let initSt : DesugarSt nTok = MkDesugarSt (S k) [<] usesSel
      (baseRaw, finalSt) = desugarAllRules rulesVec initSt
      auxList = finalSt.auxRules <>> []
      auxPairsVect = fromList auxList
      auxBodies = map snd auxPairsVect
      origOffset = max origCnt (S k)
      auxOrigVec = map (\p => origOffset + minus (fst p) (S k)) auxPairsVect
      allRaw : Vect (S k + length auxList) (RawRuleBody nTok) = baseRaw ++ auxBodies
      allOrig : Vect (S k + length auxList) Nat = origVec ++ auxOrigVec
      allTyped = map (rawToRuleBody {n = k + length auxList}) allRaw
      entryFin = finOrZero (k + length auxList) (finToNat (finOf entry))
  in MkCoreGrammar (S k + length auxList) origCnt (MkRuleId entryFin)
                   allOrig allTyped roleFn finalSt.usesSelect

------------------------------------------------------------------------------
-- Dead / Unreachable Rule Pruning via `Graph.reachableBfs`
------------------------------------------------------------------------------

collectAstRefs : SynAst nTok nRule -> SnocList (Fin nRule) -> SnocList (Fin nRule)
collectAstRefs AstFail acc = acc
collectAstRefs AstPure acc = acc
collectAstRefs (AstTok _) acc = acc
collectAstRefs (AstSeq a b) acc = collectAstRefs b (collectAstRefs a acc)
collectAstRefs (AstAlt a b) acc = collectAstRefs b (collectAstRefs a acc)
collectAstRefs (AstSelect u f) acc = collectAstRefs f (collectAstRefs u acc)
collectAstRefs (AstRef r _) acc = acc :< finOf r
collectAstRefs (AstGuard _ l b) acc = collectAstRefs b (collectAstRefs l acc)
collectAstRefs (AstFoldMany b) acc = collectAstRefs b acc
collectAstRefs (AstSpanned e) acc = collectAstRefs e acc
collectAstRefs (AstControl _ e) acc = collectAstRefs e acc

collectBodyRefs : CoreRuleBody nTok nRule -> List (Fin nRule)
collectBodyRefs (CorePlain body) = collectAstRefs body [<] <>> []
collectBodyRefs (CorePrec _ _ brs) =
  foldl (\acc, br => collectAstRefs br.body acc) [<] brs <>> []

buildRemapVect : {nOld, nNew : Nat} -> List (Fin nOld, Fin (S nNew)) ->
                 Vect nOld (Fin (S nNew)) -> Vect nOld (Fin (S nNew))
buildRemapVect [] vec = vec
buildRemapVect ((oldI, newI) :: rest) vec =
  buildRemapVect rest (replaceAt oldI newI vec)

||| Prune unreachable rules from a `CoreGrammar` using `Graph.reachableBfs`,
||| compacting `RuleId`s densely while preserving `origRuleOf`.
export
pruneUnreachable : CoreGrammar nTok -> CoreGrammar nTok
pruneUnreachable g =
  let adj : Fin g.nRules -> List (Fin g.nRules) = \r => collectBodyRefs (index r g.rules)
      reachMask = reachableBfs g.nRules [finOf g.entryRule] adj
      liveFins  = toFins reachMask
  in case liveFins of
       [] => g
       (firstLive :: restLive) =>
         let liveVect : Vect (S (length restLive)) (Fin g.nRules) = firstLive :: fromList restLive
             pairs    = toList (zip liveVect (allFinsVect (S (length restLive))))
             remapVec = buildRemapVect pairs (replicate g.nRules FZ)
             remapFn  = \r => index r remapVec
             newEntry = MkRuleId (remapFn (finOf g.entryRule))
             newOrig  = map (\oldI => index oldI g.origRuleOf) liveVect
             newRules = map (\oldI => mapRuleBodyRules remapFn (index oldI g.rules)) liveVect
         in MkCoreGrammar (S (length restLive)) g.origRuleCount newEntry newOrig
                          newRules g.roleOf g.usesSelect

||| Full structural optimization pass:
||| 1. Algebraic law fusion (`Fail`/`Pure`/`Seq`/`Alt`/`Guard`/`Spanned`)
||| 2. Canonical desugaring of `FoldMany`, nested `Alt`, and `Select`
||| 3. Dead / unreachable rule pruning via `Graph.reachableBfs`
export
optimizeGrammar : CoreGrammar nTok -> CoreGrammar nTok
optimizeGrammar g = pruneUnreachable (desugarCoreGrammar g)

------------------------------------------------------------------------------
-- Exact Nullable Fixpoint & Unforgeable `Productive` Certification
------------------------------------------------------------------------------

symIsNullable : Vect nSt Bool -> FlatSym nTok nSt -> Bool
symIsNullable _ (SymTok _)     = False
symIsNullable nVec (SymCall s) = index (finOf s) nVec
symIsNullable _ (SymGuard _ _) = True
symIsNullable _ (SymControl _) = True

rhsIsNullable : Vect nSt Bool -> List (FlatSym nTok nSt) -> Bool
rhsIsNullable _ [] = True
rhsIsNullable nVec (sym :: rest) =
  symIsNullable nVec sym && rhsIsNullable nVec rest

stateStepNullable : Vect nSt Bool -> FlatRuleState nTok nSt -> Bool
stateStepNullable nVec st = any (\br => rhsIsNullable nVec br.rhs) st.branches

nullableFixLoop : (fuel : Nat) -> Vect nSt (FlatRuleState nTok nSt) ->
                  Vect nSt Bool -> Vect nSt Bool
nullableFixLoop Z _ cur = cur
nullableFixLoop (S fuel) sts cur =
  let next = map (stateStepNullable cur) sts
  in if next == cur then cur else nullableFixLoop fuel sts next

||| Compute the exact least-fixpoint nullability vector over all states of a `FlatGrammar`.
export
computeNullableFlat : (g : FlatGrammar nTok) -> Vect g.nStates Bool
computeNullableFlat g =
  nullableFixLoop (S g.nStates) g.states (replicate g.nStates False)

||| Update every `FlatBranch.isNullable` field in `g` with exact fixpoint nullability.
export
populateBranchNullability : FlatGrammar nTok -> FlatGrammar nTok
populateBranchNullability g =
  let nVec = computeNullableFlat g
      updBranch : FlatBranch nTok g.nStates -> FlatBranch nTok g.nStates
      updBranch br =
        MkFlatBranch br.branchIdx br.origRule br.origBranch br.rhs br.precInfo
                     (rhsIsNullable nVec br.rhs)
      updState : FlatRuleState nTok g.nStates -> FlatRuleState nTok g.nStates
      updState st =
        MkFlatRuleState st.stateId st.origRule (map updBranch st.branches)
                        st.usesLayout st.hasCommit
  in MkFlatGrammar g.nStates g.origRuleCount g.entryState (map updState g.states)
                   g.roleOf g.usesLayout g.usesSelect

-- Extract null-dependency targets from one branch:
-- edge A -> B iff branch has form α B β where all symbols in α and β are nullable.
record NullScan (nSt : Nat) where
  constructor MkNullScan
  nonNullCount : Nat
  soleNonNull  : Maybe (Fin nSt)
  allCalls     : SnocList (Fin nSt)

scanBranchNullDeps : Vect nSt Bool -> List (FlatSym nTok nSt) -> NullScan nSt -> NullScan nSt
scanBranchNullDeps _ [] st = st
scanBranchNullDeps nVec (sym :: rest) st =
  if st.nonNullCount >= 2
    then st
    else case sym of
           SymTok _ =>
             scanBranchNullDeps nVec rest (MkNullScan (S st.nonNullCount) Nothing st.allCalls)
           SymCall target =>
             let tFin = finOf target
                 calls' = st.allCalls :< tFin
             in if index tFin nVec
                  then scanBranchNullDeps nVec rest (MkNullScan st.nonNullCount st.soleNonNull calls')
                  else scanBranchNullDeps nVec rest (MkNullScan (S st.nonNullCount) (Just tFin) calls')
           SymGuard _ _ => scanBranchNullDeps nVec rest st
           SymControl _ => scanBranchNullDeps nVec rest st

branchNullDepTargets : Vect nSt Bool -> FlatBranch nTok nSt -> List (Fin nSt)
branchNullDepTargets nVec br =
  let res = scanBranchNullDeps nVec br.rhs (MkNullScan 0 Nothing [<])
  in case res.nonNullCount of
       Z     => res.allCalls <>> []
       S Z   => case res.soleNonNull of
                  Just t  => [t]
                  Nothing => []
       S (S _) => []

stateNullDepTargets : BitMask nSt -> Vect nSt Bool -> FlatRuleState nTok nSt -> List (Fin nSt)
stateNullDepTargets reachMask nVec st =
  if not (member (finOf st.stateId) reachMask)
    then []
    else concatMap (branchNullDepTargets nVec) st.branches

stateCallTargets : FlatRuleState nTok nSt -> List (Fin nSt)
stateCallTargets st = concatMap (\br => goRhs br.rhs [<]) st.branches
  where
    goRhs : List (FlatSym nTok nSt) -> SnocList (Fin nSt) -> List (Fin nSt)
    goRhs [] acc = acc <>> []
    goRhs (SymTok _ :: rs) acc = goRhs rs acc
    goRhs (SymCall s :: rs) acc = goRhs rs (acc :< finOf s)
    goRhs (SymGuard _ _ :: rs) acc = goRhs rs acc
    goRhs (SymControl _ :: rs) acc = goRhs rs acc

branchIsProductive : Vect nSt Bool -> FlatBranch nTok nSt -> Bool
branchIsProductive pVec br = go br.rhs
  where
    go : List (FlatSym nTok nSt) -> Bool
    go [] = True
    go (SymTok _ :: rs) = go rs
    go (SymCall s :: rs) = index (finOf s) pVec && go rs
    go (SymGuard _ _ :: rs) = go rs
    go (SymControl _ :: rs) = go rs

prodFixLoop : (fuel : Nat) -> Vect nSt (FlatRuleState nTok nSt) ->
              Vect nSt Bool -> Vect nSt Bool
prodFixLoop Z _ cur = cur
prodFixLoop (S fuel) sts cur =
  let next = map (\st => any (branchIsProductive cur) st.branches) sts
  in if next == cur then cur else prodFixLoop fuel sts next

||| Unforgeable witness certifying that `FlatGrammar` `g`:
||| 1. Contains zero reachable null/unit derivation cycles (verified via `Graph.hasCycle` / `Graph.tarjanScc`).
||| 2. Has a productive entry state (non-empty terminal language).
|||
||| Constructor is module-private; the ONLY way to mint a `Productive g` is via
||| `certifyProductive`.
export
data Productive : (0 g : FlatGrammar nTok) -> Type where
  MkProductive : Productive g

||| Verify zero reachable null/unit cycles (via `Graph.hasCycle` / `Graph.tarjanScc`)
||| and non-empty entry productivity on `g`, minting an unforgeable `Productive g`
||| witness on success or failing closed with `NullCycle` / `UnproductiveRule`.
export
certifyProductive : (g : FlatGrammar nTok) ->
                    Either (GrammarProblem (TokId nTok) Nat) (Productive g)
certifyProductive g =
  let callAdj : Fin g.nStates -> List (Fin g.nStates) =
        \s => stateCallTargets (index s g.states)
      reachMask = reachableBfs g.nStates [finOf g.entryState] callAdj
      nullVec   = computeNullableFlat g
      nullAdj : Fin g.nStates -> List (Fin g.nStates) =
        \s => stateNullDepTargets reachMask nullVec (index s g.states)
  in case hasCycle g.nStates nullAdj of
       Just cyc =>
         Left (NullCycle (map (\s => (index s g.states).origRule) cyc))
       Nothing =>
         let prodVec = prodFixLoop (S g.nStates) g.states (replicate g.nStates False)
         in if index (finOf g.entryState) prodVec
              then Right MkProductive
              else Left (UnproductiveRule (index (finOf g.entryState) g.states).origRule)
