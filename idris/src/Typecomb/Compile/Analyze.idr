-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified static grammar analysis (`nullable`, `FIRST`, `LAST`, `FOLLOW`,
||| branch predict sets, exact token adjacency matrix `adjMatrix`), LL(1)/Pratt
||| tier classification, unforgeable `DeterministicCert` & `VerifiedGrammar`
||| witnesses, and end-to-end `compileStructure` / `compileCoreGrammar` /
||| `compileEmbeddedDet` pipeline entry points.
module Typecomb.Compile.Analyze

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.Vect
import Typecomb.Compile.Graph
import public Typecomb.Compile.Ir
import public Typecomb.Compile.Optimize
import public Typecomb.Compile.Split
import Typecomb.Core.BitMask
import Typecomb.Core.DetSyn
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn

%default total

------------------------------------------------------------------------------
-- Reachability & Word-Parallel `FIRST` / `LAST` / `FOLLOW` Fixpoints
------------------------------------------------------------------------------

collectStateCalls : FlatRuleState nTok nSt -> List (Fin nSt)
collectStateCalls st = concatMap (\br => go br.rhs [<]) st.branches
  where
    go : List (FlatSym nTok nSt) -> SnocList (Fin nSt) -> List (Fin nSt)
    go [] acc = acc <>> []
    go (SymTok _ :: rs) acc = go rs acc
    go (SymCall c :: rs) acc = go rs (acc :< finOf c)
    go (SymGuard _ _ :: rs) acc = go rs acc
    go (SymControl _ :: rs) acc = go rs acc

record SeedFlowAcc (nSt, nTok : Nat) where
  constructor MkSeedFlowAcc
  seeds : SnocList (Fin nSt, BitMask nTok)
  flows : SnocList (Fin nSt, Fin nSt)

walkFirstRhs : {nTok, nSt : Nat} -> Vect nSt Bool -> Fin nSt ->
               List (FlatSym nTok nSt) -> SeedFlowAcc nSt nTok -> SeedFlowAcc nSt nTok
walkFirstRhs _ _ [] acc = acc
walkFirstRhs nVec st (sym :: rest) acc =
  case sym of
    SymTok tok =>
      MkSeedFlowAcc (acc.seeds :< (st, singleton (finOf tok))) acc.flows
    SymCall target =>
      let tFin = finOf target
          acc1 = MkSeedFlowAcc acc.seeds (acc.flows :< (tFin, st))
      in if index tFin nVec
           then walkFirstRhs nVec st rest acc1
           else acc1
    SymGuard _ _ => walkFirstRhs nVec st rest acc
    SymControl _ => walkFirstRhs nVec st rest acc

computeFirstVec : {nTok : Nat} -> (g : FlatGrammar nTok) -> Vect g.nStates Bool ->
                  Vect g.nStates (BitMask nTok)
computeFirstVec {nTok} g nVec =
  let acc = foldl (\a, st =>
                    foldl (\a1, br => walkFirstRhs nVec st br.rhs a1)
                          a
                          (index st g.states).branches)
                  (MkSeedFlowAcc [<] [<])
                  (allFinsList g.nStates)
  in fixpointBitSetsVect g.nStates nTok (acc.seeds <>> []) (acc.flows <>> [])

computeLastVec : {nTok : Nat} -> (g : FlatGrammar nTok) -> Vect g.nStates Bool ->
                 Vect g.nStates (BitMask nTok)
computeLastVec {nTok} g nVec =
  let acc = foldl (\a, st =>
                    foldl (\a1, br => walkFirstRhs nVec st (reverse br.rhs) a1)
                          a
                          (index st g.states).branches)
                  (MkSeedFlowAcc [<] [<])
                  (allFinsList g.nStates)
  in fixpointBitSetsVect g.nStates nTok (acc.seeds <>> []) (acc.flows <>> [])

record SeqInfo (nTok : Nat) where
  constructor MkSeqInfo
  firstMask  : BitMask nTok
  isNullable : Bool
  leadForbid : BitMask nTok
  nullForbid : BitMask nTok
  leadReq    : Maybe (BitMask nTok)

combineReq : Maybe (BitMask nTok) -> BitMask nTok -> Maybe (BitMask nTok)
combineReq Nothing  m = Just m
combineReq (Just a) m = Just (intersect a m)

applyReq : Maybe (BitMask nTok) -> BitMask nTok -> BitMask nTok
applyReq Nothing  m = m
applyReq (Just r) m = intersect r m

scanSeqInfo : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
              (seenSym : Bool) -> List (FlatSym nTok nSt) -> SeqInfo nTok -> SeqInfo nTok
scanSeqInfo _ _ _ [] acc = acc
scanSeqInfo nVec fVec seenSym (sym :: rest) acc =
  case sym of
    SymTok tok =>
      MkSeqInfo (union acc.firstMask (singleton (finOf tok))) False
                acc.leadForbid acc.nullForbid acc.leadReq
    SymCall target =>
      let tFin = finOf target
          f'   = union acc.firstMask (index tFin fVec)
      in if index tFin nVec
           then scanSeqInfo nVec fVec True rest
                  (MkSeqInfo f' True acc.leadForbid acc.nullForbid acc.leadReq)
           else MkSeqInfo f' False acc.leadForbid acc.nullForbid acc.leadReq
    SymGuard False mask =>
      let lf' = if seenSym then acc.leadForbid else union acc.leadForbid mask
          nf' = union acc.nullForbid mask
      in scanSeqInfo nVec fVec seenSym rest
           (MkSeqInfo acc.firstMask acc.isNullable lf' nf' acc.leadReq)
    SymGuard True mask =>
      let req' = if seenSym then acc.leadReq else combineReq acc.leadReq mask
      in scanSeqInfo nVec fVec seenSym rest
           (MkSeqInfo acc.firstMask acc.isNullable acc.leadForbid acc.nullForbid req')
    SymControl _ =>
      scanSeqInfo nVec fVec seenSym rest acc

computeSeqInfo : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
                 List (FlatSym nTok nSt) -> SeqInfo nTok
computeSeqInfo nVec fVec syms =
  scanSeqInfo nVec fVec False syms (MkSeqInfo emptyMask True emptyMask emptyMask Nothing)

walkFollowRhs : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
                Fin nSt -> List (FlatSym nTok nSt) ->
                SeedFlowAcc nSt nTok -> SeedFlowAcc nSt nTok
walkFollowRhs _ _ _ [] acc = acc
walkFollowRhs nVec fVec st (sym :: rest) acc =
  let acc1 = case sym of
               SymCall target =>
                 let tFin = finOf target
                     info = computeSeqInfo nVec fVec rest
                     nextF = applyReq info.leadReq (diff info.firstMask info.leadForbid)
                     seeds1 = if isEmpty nextF then acc.seeds else acc.seeds :< (tFin, nextF)
                     flows1 = if info.isNullable then acc.flows :< (st, tFin) else acc.flows
                 in MkSeedFlowAcc seeds1 flows1
               SymTok _ => acc
               SymGuard _ _ => acc
               SymControl _ => acc
  in walkFollowRhs nVec fVec st rest acc1

computeFollowVec : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                   Vect g.nStates Bool -> Vect g.nStates (BitMask nTok) ->
                   Vect g.nStates (BitMask nTok)
computeFollowVec {nTok} g nVec fVec =
  let acc = foldl (\a, st =>
                    foldl (\a1, br => walkFollowRhs nVec fVec st br.rhs a1)
                          a
                          (index st g.states).branches)
                  (MkSeedFlowAcc [<] [<])
                  (allFinsList g.nStates)
  in fixpointBitSetsVect g.nStates nTok (acc.seeds <>> []) (acc.flows <>> [])

branchPredictMask : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
                    Vect nSt (BitMask nTok) -> Fin nSt -> FlatBranch nTok nSt ->
                    (Bool, BitMask nTok)
branchPredictMask nVec fVec folVec st br =
  let info = computeSeqInfo nVec fVec br.rhs
      fPart = applyReq info.leadReq (diff info.firstMask info.leadForbid)
  in if info.isNullable
       then let folPart = applyReq info.leadReq (diff (index st folVec) info.nullForbid)
            in (True, union fPart folPart)
       else (False, fPart)

------------------------------------------------------------------------------
-- Exact Token Adjacency Matrix (`adjMatrix : Vect nTok (BitMask nTok)`)
------------------------------------------------------------------------------

addAdjFromPrev : {nTok : Nat} -> BitMask nTok -> BitMask nTok ->
                 Vect nTok (BitMask nTok) -> Vect nTok (BitMask nTok)
addAdjFromPrev prevMask nextMask adj =
  if isEmpty prevMask || isEmpty nextMask
    then adj
    else foldSetBits (\a, t1 => updateAt t1 (\cur => union cur nextMask) a) adj prevMask

walkAdjRhs : {nTok, nSt : Nat} -> Vect nSt Bool -> Vect nSt (BitMask nTok) ->
             Vect nSt (BitMask nTok) -> List (FlatSym nTok nSt) ->
             BitMask nTok -> BitMask nTok -> Vect nTok (BitMask nTok) ->
             Vect nTok (BitMask nTok)
walkAdjRhs _ _ _ [] _ _ adj = adj
walkAdjRhs nVec fVec lVec (sym :: rest) prevLast blockedNext adj =
  case sym of
    SymTok tok =>
      let tFin = finOf tok
          tMask = singleton tFin
          adj1 = if member tFin blockedNext
                   then adj
                   else addAdjFromPrev prevLast tMask adj
      in walkAdjRhs nVec fVec lVec rest tMask emptyMask adj1
    SymCall target =>
      let tFin = finOf target
          fTgt = diff (index tFin fVec) blockedNext
          lTgt = index tFin lVec
          adj1 = addAdjFromPrev prevLast fTgt adj
      in if index tFin nVec
           then let prev' = union prevLast lTgt
                    blk'  = if isEmpty lTgt then blockedNext else emptyMask
                in walkAdjRhs nVec fVec lVec rest prev' blk' adj1
           else walkAdjRhs nVec fVec lVec rest lTgt emptyMask adj1
    SymGuard False mask =>
      walkAdjRhs nVec fVec lVec rest prevLast (union blockedNext mask) adj
    SymGuard True _ =>
      walkAdjRhs nVec fVec lVec rest prevLast blockedNext adj
    SymControl _ =>
      walkAdjRhs nVec fVec lVec rest prevLast blockedNext adj

computeAdjMatrix : {nTok : Nat} -> (g : FlatGrammar nTok) -> BitMask g.nStates ->
                   Vect g.nStates Bool -> Vect g.nStates (BitMask nTok) ->
                   Vect g.nStates (BitMask nTok) -> Vect nTok (BitMask nTok)
computeAdjMatrix {nTok} g reachMask nVec fVec lVec =
  foldl (\adj0, st =>
          if not (member st reachMask)
            then adj0
            else foldl (\adj1, br => walkAdjRhs nVec fVec lVec br.rhs emptyMask emptyMask adj1)
                       adj0
                       (index st g.states).branches)
        (replicate nTok (emptyMask {n = nTok}))
        (allFinsList g.nStates)

------------------------------------------------------------------------------
-- LL(1) & Pratt Disjointness Certification
------------------------------------------------------------------------------

coExpandMask : {nTok : Nat} -> Vect nTok (BitMask nTok) -> BitMask nTok -> BitMask nTok
coExpandMask coAccept m =
  foldSetBits (\acc, t => union acc (index t coAccept)) m m

checkPairConflicts : {nTok, nSt : Nat} -> StateId nSt -> Vect nTok (BitMask nTok) ->
                     (Nat, Bool, BitMask nTok) -> (Nat, Bool, BitMask nTok) ->
                     SnocList (TierConflict nTok nSt) -> SnocList (TierConflict nTok nSt)
checkPairConflicts sid coAccept (bA, nA, pA) (bB, nB, pB) acc =
  let acc1 = if nA && nB
               then acc :< MkTierConflict sid bA bB NullableAmbiguity emptyMask
               else acc
      ov   = intersect pA pB
  in if not (isEmpty ov)
       then acc1 :< MkTierConflict sid bA bB PredictOverlap ov
       else let coHit = intersect (coExpandMask coAccept pA) pB
            in if not (isEmpty coHit)
                 then acc1 :< MkTierConflict sid bA bB CoAcceptCollision coHit
                 else acc1

checkAllPairConflicts : {nTok, nSt : Nat} -> StateId nSt -> Vect nTok (BitMask nTok) ->
                        List (Nat, Bool, BitMask nTok) -> SnocList (TierConflict nTok nSt) ->
                        SnocList (TierConflict nTok nSt)
checkAllPairConflicts _ _ [] acc = acc
checkAllPairConflicts sid coAccept (x :: xs) acc =
  let acc1 = foldl (\a, y => checkPairConflicts sid coAccept x y a) acc xs
  in checkAllPairConflicts sid coAccept xs acc1

splitLeadingSelfCall : {nTok, nSt : Nat} -> Vect nSt (FlatRuleState nTok nSt) ->
                       (ownOrigRule : Nat) -> List (FlatSym nTok nSt) ->
                       Maybe (StateId nSt, List (FlatSym nTok nSt))
splitLeadingSelfCall _ _ [] = Nothing
splitLeadingSelfCall sts ownOrig (sym :: rest) =
  case sym of
    SymTok _ => Nothing
    SymCall child =>
      if (index (finOf child) sts).origRule == ownOrig
        then Just (child, rest)
        else Nothing
    SymGuard _ _ => splitLeadingSelfCall sts ownOrig rest
    SymControl _ => splitLeadingSelfCall sts ownOrig rest

hasRightSelfCall : {nTok, nSt : Nat} -> Vect nSt (FlatRuleState nTok nSt) ->
                   (ownOrigRule : Nat) -> List (FlatSym nTok nSt) -> Bool
hasRightSelfCall sts ownOrig syms = go (reverse syms)
  where
    go : List (FlatSym nTok nSt) -> Bool
    go [] = False
    go (SymTok _ :: _) = False
    go (SymCall child :: _) = (index (finOf child) sts).origRule == ownOrig
    go (SymGuard _ _ :: rs) = go rs
    go (SymControl _ :: rs) = go rs

record PrattPartition (nTok, nSt : Nat) where
  constructor MkPrattPartition
  nuds      : SnocList (Nat, Bool, BitMask nTok)
  leds      : SnocList (Nat, Bool, BitMask nTok)
  ledValid  : Bool
  hasUncert : Bool

partitionPrattBranches : {nTok, nSt : Nat} ->
                         Vect nSt (FlatRuleState nTok nSt) ->
                         Vect nSt Bool ->
                         Vect nSt (BitMask nTok) ->
                         (ownOrigRule : Nat) ->
                         List (FlatBranch nTok nSt, (Bool, BitMask nTok)) ->
                         PrattPartition nTok nSt ->
                         PrattPartition nTok nSt
partitionPrattBranches _ _ _ _ [] part = part
partitionPrattBranches sts nVec fVec ownOrig ((br, (isNull, predM)) :: rest) part =
  case splitLeadingSelfCall sts ownOrig br.rhs of
    Nothing =>
      partitionPrattBranches sts nVec fVec ownOrig rest
        (MkPrattPartition (part.nuds :< (br.branchIdx, isNull, predM))
                          part.leds part.ledValid part.hasUncert)
    Just (_, suffix) =>
      let sInfo = computeSeqInfo nVec fVec suffix
          sFirst = applyReq sInfo.leadReq (diff sInfo.firstMask sInfo.leadForbid)
          hasPrec = case br.precInfo of
                      Just _  => True
                      Nothing => False
          rightRec = hasRightSelfCall sts ownOrig suffix
          certOk = hasPrec || not rightRec
          validHere = not sInfo.isNullable && not (isEmpty sFirst) && certOk
      in partitionPrattBranches sts nVec fVec ownOrig rest
           (MkPrattPartition part.nuds
                             (part.leds :< (br.branchIdx, False, sFirst))
                             (part.ledValid && validHere)
                             (part.hasUncert || not certOk))

record StateCheck (nTok, nSt : Nat) where
  constructor MkStateCheck
  isPratt   : Bool
  conflicts : List (TierConflict nTok nSt)

checkStateDeterminism : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                        Vect nTok (BitMask nTok) ->
                        BitMask g.nStates ->
                        Vect g.nStates Bool ->
                        Vect g.nStates (BitMask nTok) ->
                        Vect g.nStates (BitMask nTok) ->
                        Fin g.nStates ->
                        (List (BitMask nTok), StateCheck nTok g.nStates)
checkStateDeterminism g coAccept reachMask nVec fVec folVec st =
  let stRec = index st g.states
      sid   = stRec.stateId
      brPreds = map (\br => (br, branchPredictMask nVec fVec folVec st br)) stRec.branches
      predList = map (\(_, (_, m)) => m) brPreds
  in if not (member st reachMask)
       then (predList, MkStateCheck False [])
       else
         let llEntries = map (\(br, (isN, m)) => (br.branchIdx, isN, m)) brPreds
             llConflicts = checkAllPairConflicts sid coAccept llEntries [<] <>> []
         in case llConflicts of
              [] => (predList, MkStateCheck False [])
              _  =>
                -- Test Pratt operator-precedence cleanliness (disjoint nud + disjoint led).
                let part = partitionPrattBranches g.states nVec fVec stRec.origRule brPreds
                             (MkPrattPartition [<] [<] True False)
                    nudList = part.nuds <>> []
                    ledList = part.leds <>> []
                    nudNonEmpty = not (isNil nudList)
                    ledNonEmpty = not (isNil ledList)
                    nudNoNull   = not (any (\(_, isN, _) => isN) nudList)
                    nudDisj     = isNil (checkAllPairConflicts sid coAccept nudList [<] <>> [])
                    ledDisj     = isNil (checkAllPairConflicts sid coAccept ledList [<] <>> [])
                in if nudNonEmpty && ledNonEmpty && nudNoNull && part.ledValid && nudDisj && ledDisj
                     then (predList, MkStateCheck True [])
                     else
                       let extra = if part.hasUncert
                                     then [MkTierConflict sid 0 0 LeftRecursionNonPratt emptyMask]
                                     else []
                       in (predList, MkStateCheck False (llConflicts ++ extra))

------------------------------------------------------------------------------
-- Main Analysis Entry Point (`analyzeGrammar`)
------------------------------------------------------------------------------

||| Convenience empty co-accept matrix when no Schrödinger overlapping tokens exist.
public export
noCoAccept : (nTok : Nat) -> Vect nTok (BitMask nTok)
noCoAccept nTok = replicate nTok (emptyMask {n = nTok})

||| Run unified `nullable` + `FIRST` + `FOLLOW` + `adjMatrix` analysis and
||| LL(1) / Pratt tier classification on `FlatGrammar g`.
export
analyzeGrammar : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                 (coAccept : Vect nTok (BitMask nTok)) ->
                 AnalysisResult nTok g.nStates
analyzeGrammar {nTok} g coAccept =
  let callAdj : Fin g.nStates -> List (Fin g.nStates) =
        \s => collectStateCalls (index s g.states)
      reachMask = reachableBfs g.nStates [finOf g.entryState] callAdj
      nullVec   = computeNullableFlat g
      firstVec  = computeFirstVec g nullVec
      lastVec   = computeLastVec g nullVec
      followVec = computeFollowVec g nullVec firstVec
      adjMat    = computeAdjMatrix g reachMask nullVec firstVec lastVec
      checks    = map (checkStateDeterminism g coAccept reachMask nullVec firstVec followVec)
                      (allFinsVect g.nStates)
      predVect  = map fst checks
      prattVect = map (\p => (snd p).isPratt) checks
      allConfs  = concatMap (\p => (snd p).conflicts) (toList checks)
      anyPratt  = any id prattVect
      tier      = case allConfs of
                    (_ :: _) => Tier1_Gll
                    [] => if anyPratt || g.usesLayout || g.usesSelect
                            then Tier0B_Direct
                            else Tier0A_Fused
  in MkAnalysisResult tier nullVec firstVec followVec predVect adjMat allConfs prattVect

------------------------------------------------------------------------------
-- Unforgeable `DeterministicCert` & `VerifiedGrammar` Witnesses
------------------------------------------------------------------------------

||| Unforgeable witness certifying that `FlatGrammar g` is statically proven
||| conflict-free deterministic (`Tier0A_Fused` or `Tier0B_Direct`).
|||
||| Constructor is module-private; the ONLY way to mint a `DeterministicCert g`
||| is via `certifyDeterministic` or `verifyFlatGrammar`.
export
data DeterministicCert : (0 g : FlatGrammar nTok) -> Type where
  MkDeterministicCert : (tier : ExecTier) -> DeterministicCert g

||| Retrieve the certified execution tier (`Tier0A_Fused` or `Tier0B_Direct`).
export
certTier : DeterministicCert g -> ExecTier
certTier (MkDeterministicCert t) = t

||| Certify whether `g` is conflict-free deterministic under `coAccept`, minting
||| an unforgeable `DeterministicCert g` iff `g` classifies as `Tier0A_Fused` or
||| `Tier0B_Direct` with zero conflicts.
export
certifyDeterministic : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                       (coAccept : Vect nTok (BitMask nTok)) ->
                       Maybe (DeterministicCert g)
certifyDeterministic g coAccept =
  let res = analyzeGrammar g coAccept
  in case res.tier of
       Tier0A_Fused  => if isNil res.conflicts then Just (MkDeterministicCert Tier0A_Fused) else Nothing
       Tier0B_Direct => if isNil res.conflicts then Just (MkDeterministicCert Tier0B_Direct) else Nothing
       Tier1_Gll     => Nothing

||| Unforgeable compiled grammar bundle carrying:
||| - `flat`: dense `Fin`-indexed `FlatGrammar nTok`
||| - `prod`: certified `Productive flat` witness (zero null cycles, productive entry)
||| - `analysis`: exact `AnalysisResult nTok flat.nStates` (`FIRST`/`FOLLOW`/`Adj`/tier)
||| - `detCert`: `Just (DeterministicCert flat)` iff proven conflict-free Tier 0A/0B
|||
||| Constructor is module-private; minted ONLY by `verifyFlatGrammar` /
||| `compileCoreGrammar` / `compileStructure` / `compileEmbeddedDet`.
export
data VerifiedGrammar : (nTok : Nat) -> Type where
  MkVerifiedGrammar :
    (flat     : FlatGrammar nTok) ->
    (prod     : Productive flat) ->
    (analysis : AnalysisResult nTok flat.nStates) ->
    (detCert  : Maybe (DeterministicCert flat)) ->
    VerifiedGrammar nTok

||| Dependent eliminator giving downstream modules (`Engine`, `Lark.Emit`, `Bake`)
||| full typed access to all verified fields without exposing the constructor.
export
withVerifiedGrammar : VerifiedGrammar nTok ->
                      ((g : FlatGrammar nTok) ->
                       Productive g ->
                       AnalysisResult nTok g.nStates ->
                       Maybe (DeterministicCert g) -> r) -> r
withVerifiedGrammar (MkVerifiedGrammar g p a d) k = k g p a d

||| Extract the lowered `FlatGrammar` from a `VerifiedGrammar`.
export
verifiedFlat : VerifiedGrammar nTok -> FlatGrammar nTok
verifiedFlat (MkVerifiedGrammar g _ _ _) = g

||| Extract the certified `ExecTier` from a `VerifiedGrammar`.
export
verifiedTier : VerifiedGrammar nTok -> ExecTier
verifiedTier (MkVerifiedGrammar _ _ a _) = a.tier

||| True iff a `DeterministicCert` witness was minted for this `VerifiedGrammar`.
export
verifiedIsDet : VerifiedGrammar nTok -> Bool
verifiedIsDet (MkVerifiedGrammar _ _ _ (Just _)) = True
verifiedIsDet (MkVerifiedGrammar _ _ _ Nothing)  = False

||| Extract the exact token adjacency matrix `adjMatrix` (shared with `Lark.Emit`).
export
verifiedAdjMatrix : VerifiedGrammar nTok -> Vect nTok (BitMask nTok)
verifiedAdjMatrix (MkVerifiedGrammar _ _ a _) = a.adjMatrix

------------------------------------------------------------------------------
-- End-to-End Compiler Pipeline Entry Points
------------------------------------------------------------------------------

||| Certify productivity and run static tier analysis on an already-split `FlatGrammar`.
export
verifyFlatGrammar : {nTok : Nat} -> (g : FlatGrammar nTok) ->
                    (coAccept : Vect nTok (BitMask nTok)) ->
                    Either (GrammarProblem (TokId nTok) Nat) (VerifiedGrammar nTok)
verifyFlatGrammar g coAccept =
  case certifyProductive g of
    Left prob => Left prob
    Right prod =>
      let res = analyzeGrammar g coAccept
          det = case res.tier of
                  Tier0A_Fused  => if isNil res.conflicts then Just (MkDeterministicCert Tier0A_Fused) else Nothing
                  Tier0B_Direct => if isNil res.conflicts then Just (MkDeterministicCert Tier0B_Direct) else Nothing
                  Tier1_Gll     => Nothing
      in Right (MkVerifiedGrammar g prod res det)

||| End-to-end compilation of a pure structural `CoreGrammar`:
||| `Optimize -> Split -> certifyProductive -> Analyze -> VerifiedGrammar`.
export
compileCoreGrammar : {nTok : Nat} -> CoreGrammar nTok ->
                     (coAccept : Vect nTok (BitMask nTok)) ->
                     Either (GrammarProblem (TokId nTok) Nat) (VerifiedGrammar nTok)
compileCoreGrammar core coAccept =
  let optCore = optimizeGrammar core
      flatG   = splitGrammar optCore
  in verifyFlatGrammar flatG coAccept

||| End-to-end structural compilation of any typed `GrammarSpec cfg lex`:
||| `lowerGrammarSpec -> Optimize -> Split -> certifyProductive -> Analyze -> VerifiedGrammar`.
export
compileStructure : (cfg : GrammarCfg) -> {0 lex : Type} ->
                   GrammarSpec cfg lex ->
                   (coAccept : Vect (cfgTokCard cfg) (BitMask (cfgTokCard cfg))) ->
                   Either (GrammarProblem (TokId (cfgTokCard cfg)) Nat)
                          (VerifiedGrammar (cfgTokCard cfg))
compileStructure cfg spec coAccept =
  compileCoreGrammar (lowerGrammarSpec cfg spec) coAccept

||| End-to-end structural compilation of an intrinsically LL(1) `EmbeddedDet`:
||| `lowerEmbeddedDet -> Optimize -> Split -> certifyProductive -> Analyze -> VerifiedGrammar`.
export
compileEmbeddedDet : {0 tk : Type} -> {auto tf : Finite tk} ->
                     {role : tk -> TokRole} ->
                     {t : LangTy (card @{tf})} -> {0 a : Type} ->
                     EmbeddedDet tk @{tf} role t a ->
                     (coAccept : Vect (card @{tf}) (BitMask (card @{tf}))) ->
                     Either (GrammarProblem (TokId (card @{tf})) Nat)
                            (VerifiedGrammar (card @{tf}))
compileEmbeddedDet ed coAccept =
  compileCoreGrammar (lowerEmbeddedDet ed) coAccept
