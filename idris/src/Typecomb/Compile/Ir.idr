-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lean `Fin`-indexed flat grammar IR (`FlatGrammar`), pure structural
||| erased-action AST (`SynAst` / `CoreGrammar`), typed `Syn` / `GrammarSpec` /
||| `EmbeddedDet` structural extractors, execution tiers (`ExecTier`), and
||| static analysis result types (`AnalysisResult`).
|||
||| Zero string identifiers, zero dead fields, zero non-erased `Type` fields,
||| zero wildcard holes on closed sums. Dual-compatible with stock Idris 2
||| (`--total -Werror`) and `idris-llvm-front` UIR lowering.
module Typecomb.Compile.Ir

import public Data.Bits
import public Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import public Data.Vect
import public Decidable.Equality
import public Typecomb.Core.BitMask
import public Typecomb.Core.DetSyn
import public Typecomb.Core.Error
import public Typecomb.Core.Finite
import public Typecomb.Core.Prec
import public Typecomb.Core.Syn

%default total

------------------------------------------------------------------------------
-- Execution Tiers (Only Tiers the Runtime Actually Executes)
------------------------------------------------------------------------------

||| Runtime execution tier selected by static grammar analysis.
public export
data ExecTier
  = Tier0A_Fused   -- Certified LL(1), no layout, no Select -> pull-lex direct codegen
  | Tier0B_Direct  -- LL(1)/Pratt + optional layout/scoped-regs -> Buffer SoA direct codegen
  | Tier1_Gll      -- General CFG + Leo + 1-tok FIRST batch guard + streaming ParseState

public export
Eq ExecTier where
  Tier0A_Fused == other = case other of
    Tier0A_Fused  => True
    Tier0B_Direct => False
    Tier1_Gll     => False
  Tier0B_Direct == other = case other of
    Tier0B_Direct => True
    Tier0A_Fused  => False
    Tier1_Gll     => False
  Tier1_Gll == other = case other of
    Tier1_Gll     => True
    Tier0A_Fused  => False
    Tier0B_Direct => False

public export
Ord ExecTier where
  compare Tier0A_Fused  Tier0A_Fused  = EQ
  compare Tier0A_Fused  Tier0B_Direct = LT
  compare Tier0A_Fused  Tier1_Gll     = LT
  compare Tier0B_Direct Tier0A_Fused  = GT
  compare Tier0B_Direct Tier0B_Direct = EQ
  compare Tier0B_Direct Tier1_Gll     = LT
  compare Tier1_Gll     Tier0A_Fused  = GT
  compare Tier1_Gll     Tier0B_Direct = GT
  compare Tier1_Gll     Tier1_Gll     = EQ

public export
DecEq ExecTier where
  decEq Tier0A_Fused  Tier0A_Fused  = Yes Refl
  decEq Tier0B_Direct Tier0B_Direct = Yes Refl
  decEq Tier1_Gll     Tier1_Gll     = Yes Refl
  decEq Tier0A_Fused  Tier0B_Direct = No (\case Refl impossible)
  decEq Tier0A_Fused  Tier1_Gll     = No (\case Refl impossible)
  decEq Tier0B_Direct Tier0A_Fused  = No (\case Refl impossible)
  decEq Tier0B_Direct Tier1_Gll     = No (\case Refl impossible)
  decEq Tier1_Gll     Tier0A_Fused  = No (\case Refl impossible)
  decEq Tier1_Gll     Tier0B_Direct = No (\case Refl impossible)

public export
Show ExecTier where
  show Tier0A_Fused  = "Tier0A_Fused"
  show Tier0B_Direct = "Tier0B_Direct"
  show Tier1_Gll     = "Tier1_Gll"

public export
Finite ExecTier where
  card = 3
  toFin Tier0A_Fused  = FZ
  toFin Tier0B_Direct = FS FZ
  toFin Tier1_Gll     = FS (FS FZ)
  fromFin FZ           = Tier0A_Fused
  fromFin (FS FZ)      = Tier0B_Direct
  fromFin (FS (FS FZ)) = Tier1_Gll
  toFrom FZ           = Refl
  toFrom (FS FZ)      = Refl
  toFrom (FS (FS FZ)) = Refl
  fromTo Tier0A_Fused  = Refl
  fromTo Tier0B_Direct = Refl
  fromTo Tier1_Gll     = Refl

------------------------------------------------------------------------------
-- Flat BNF Grammar IR (Strongly-Typed Fin IDs, Zero Strings)
------------------------------------------------------------------------------

||| Single symbol on the right-hand side of a lowered `FlatBranch`.
public export
data FlatSym : (nTok, nState : Nat) -> Type where
  SymTok     : (tok : TokId nTok) -> FlatSym nTok nState
  SymCall    : (target : StateId nState) -> FlatSym nTok nState
  SymGuard   : (positive : Bool) -> (mask : BitMask nTok) -> FlatSym nTok nState
  SymControl : (op : ControlOp) -> FlatSym nTok nState

||| Negative token-set lookahead guard (`notFollowedBy`).
public export
symForbidNext : BitMask nTok -> FlatSym nTok nState
symForbidNext = SymGuard False

||| Positive token-set lookahead guard (`followedBy`).
public export
symRequireNext : BitMask nTok -> FlatSym nTok nState
symRequireNext = SymGuard True

public export
Eq (FlatSym nTok nState) where
  SymTok a == other = case other of
    SymTok b       => a == b
    SymCall _      => False
    SymGuard _ _   => False
    SymControl _   => False
  SymCall a == other = case other of
    SymCall b      => a == b
    SymTok _       => False
    SymGuard _ _   => False
    SymControl _   => False
  SymGuard p1 m1 == other = case other of
    SymGuard p2 m2 => p1 == p2 && m1 == m2
    SymTok _       => False
    SymCall _      => False
    SymControl _   => False
  SymControl a == other = case other of
    SymControl b   => a == b
    SymTok _       => False
    SymCall _      => False
    SymGuard _ _   => False

||| One flattened BNF production branch inside a specialized `FlatRuleState`.
public export
record FlatBranch (nTok, nState : Nat) where
  constructor MkFlatBranch
  branchIdx  : Nat
  origRule   : Nat
  origBranch : Nat
  rhs        : List (FlatSym nTok nState)
  precInfo   : Maybe (Nat, Assoc)
  isNullable : Bool

public export
Eq (FlatBranch nTok nState) where
  a == b =
    a.branchIdx == b.branchIdx &&
    a.origRule == b.origRule &&
    a.origBranch == b.origBranch &&
    a.rhs == b.rhs &&
    a.precInfo == b.precInfo &&
    a.isNullable == b.isNullable

||| One specialized automaton rule-state in a `FlatGrammar`.
public export
record FlatRuleState (nTok, nState : Nat) where
  constructor MkFlatRuleState
  stateId    : StateId nState
  origRule   : Nat
  branches   : List (FlatBranch nTok nState)
  usesLayout : Bool
  hasCommit  : Bool

public export
Eq (FlatRuleState nTok nState) where
  a == b =
    a.stateId == b.stateId &&
    a.origRule == b.origRule &&
    a.branches == b.branches &&
    a.usesLayout == b.usesLayout &&
    a.hasCommit == b.hasCommit

||| Dense, `Fin`-indexed flattened grammar ready for certification, analysis,
||| runtime parsing (`Engine`), Lark projection (`Lark.Emit`), and codegen (`Bake`).
public export
record FlatGrammar (nTok : Nat) where
  constructor MkFlatGrammar
  nStates       : Nat
  origRuleCount : Nat
  entryState    : StateId nStates
  states        : Vect nStates (FlatRuleState nTok nStates)
  roleOf        : Fin nTok -> TokRole
  usesLayout    : Bool
  usesSelect    : Bool

||| O(1) lookup of a `FlatRuleState` by its typed `StateId`.
public export
flatStateAt : (g : FlatGrammar nTok) -> StateId g.nStates -> FlatRuleState nTok g.nStates
flatStateAt g sid = index (finOf sid) g.states

||| True iff `st` corresponds to an original user grammar rule (rather than a
||| compiler-synthesized helper rule such as a desugared `FoldMany` or sub-alt).
public export
isUserRuleState : FlatGrammar nTok -> FlatRuleState nTok nState -> Bool
isUserRuleState g st = st.origRule < g.origRuleCount

||| Bitmask of all non-skipped (`Parse`) tokens in `g`.
public export
parseTokMask : {nTok : Nat} -> FlatGrammar nTok -> BitMask nTok
parseTokMask {nTok} g =
  foldl (\acc, t => case g.roleOf t of
                      Parse => union acc (singleton t)
                      Skip  => acc)
        emptyMask
        (allFinsList nTok)

------------------------------------------------------------------------------
-- Pure Structural Erased-Action AST (`SynAst` & `CoreGrammar`)
------------------------------------------------------------------------------

||| Pure structural grammar AST with semantic actions erased.
||| Captures all 12 `Syn` combinators in a regular `Fin`-indexed sum with zero
||| `Type` fields — 100% pure data for `Optimize`, `Split`, `Analyze`, and UIR.
public export
data SynAst : (nTok, nRule : Nat) -> Type where
  AstFail     : SynAst nTok nRule
  AstPure     : SynAst nTok nRule
  AstTok      : (tok : TokId nTok) -> SynAst nTok nRule
  AstSeq      : (lhs, rhs : SynAst nTok nRule) -> SynAst nTok nRule
  AstAlt      : (lhs, rhs : SynAst nTok nRule) -> SynAst nTok nRule
  AstSelect   : (scrut, branch : SynAst nTok nRule) -> SynAst nTok nRule
  AstRef      : (rule : RuleId nRule) -> (forbidBr : Bits64) -> SynAst nTok nRule
  AstGuard    : (positive : Bool) -> (lookahead, body : SynAst nTok nRule) -> SynAst nTok nRule
  AstFoldMany : (body : SynAst nTok nRule) -> SynAst nTok nRule
  AstSpanned  : (inner : SynAst nTok nRule) -> SynAst nTok nRule
  AstControl  : (op : ControlOp) -> (inner : SynAst nTok nRule) -> SynAst nTok nRule

public export
Eq (SynAst nTok nRule) where
  AstFail == other = case other of
    AstFail         => True
    AstPure         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstPure == other = case other of
    AstPure         => True
    AstFail         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstTok a == other = case other of
    AstTok b        => a == b
    AstFail         => False
    AstPure         => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstSeq a1 a2 == other = case other of
    AstSeq b1 b2    => a1 == b1 && a2 == b2
    AstFail         => False
    AstPure         => False
    AstTok _        => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstAlt a1 a2 == other = case other of
    AstAlt b1 b2    => a1 == b1 && a2 == b2
    AstFail         => False
    AstPure         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstSelect a1 a2 == other = case other of
    AstSelect b1 b2 => a1 == b1 && a2 == b2
    AstFail         => False
    AstPure         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstRef r1 f1 == other = case other of
    AstRef r2 f2    => r1 == r2 && f1 == f2
    AstFail         => False
    AstPure         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstGuard p1 l1 b1 == other = case other of
    AstGuard p2 l2 b2 => p1 == p2 && l1 == l2 && b1 == b2
    AstFail           => False
    AstPure           => False
    AstTok _          => False
    AstSeq _ _        => False
    AstAlt _ _        => False
    AstSelect _ _     => False
    AstRef _ _        => False
    AstFoldMany _     => False
    AstSpanned _      => False
    AstControl _ _    => False
  AstFoldMany a == other = case other of
    AstFoldMany b   => a == b
    AstFail         => False
    AstPure         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstSpanned _    => False
    AstControl _ _  => False
  AstSpanned a == other = case other of
    AstSpanned b    => a == b
    AstFail         => False
    AstPure         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstControl _ _  => False
  AstControl o1 a == other = case other of
    AstControl o2 b => o1 == o2 && a == b
    AstFail         => False
    AstPure         => False
    AstTok _        => False
    AstSeq _ _      => False
    AstAlt _ _      => False
    AstSelect _ _   => False
    AstRef _ _      => False
    AstGuard _ _ _  => False
    AstFoldMany _   => False
    AstSpanned _    => False

||| Type-erased, `Fin nGroups`-indexed precedence DAG data extracted from a
||| certified `AcyclicDag g`.
public export
record CorePrecDag (nGroups : Nat) where
  constructor MkCorePrecDag
  assocs : Vect nGroups Assoc
  reach  : Vect nGroups (BitMask nGroups) -- reach[a] bit b set iff a strictly tighter than b
  incomp : IncomparablePolicy

||| O(1) strict precedence check on `CorePrecDag`.
public export
coreIsTighter : CorePrecDag nGroups -> Fin nGroups -> Fin nGroups -> Bool
coreIsTighter dag a b = member b (index a dag.reach)

||| O(1) strict looser check on `CorePrecDag`.
public export
coreIsLooser : CorePrecDag nGroups -> Fin nGroups -> Fin nGroups -> Bool
coreIsLooser dag a b = coreIsTighter dag b a

||| O(1) comparability check on `CorePrecDag`.
public export
coreIsComparable : CorePrecDag nGroups -> Fin nGroups -> Fin nGroups -> Bool
coreIsComparable dag a b = a == b || coreIsTighter dag a b || coreIsTighter dag b a

||| O(1) associativity lookup on `CorePrecDag`.
public export
coreAssocOf : CorePrecDag nGroups -> Fin nGroups -> Assoc
coreAssocOf dag a = index a dag.assocs

||| Convert any certified `AcyclicDag g` into its `Fin`-indexed `CorePrecDag`.
public export
corePrecDagFromAcyclic : {0 g : Type} -> Finite g =>
                         AcyclicDag g -> IncomparablePolicy -> CorePrecDag (card {t = g})
corePrecDagFromAcyclic @{fin} dag incomp =
  let assocs = map (assocOf @{fin} dag . fromFin @{fin}) (allFinsVect (card @{fin}))
      reach  = dagReachMatrix @{fin} dag
  in MkCorePrecDag assocs reach incomp

||| One precedence-annotated structural branch of a `CorePrec` rule.
public export
record CorePrecBranch (nTok, nRule, nGroups : Nat) where
  constructor MkCorePrecBranch
  origBranch : Nat
  prec       : PrecSpec (Fin nGroups)
  body       : SynAst nTok nRule

||| Structural body of a rule in a `CoreGrammar`.
public export
data CoreRuleBody : (nTok, nRule : Nat) -> Type where
  CorePlain : (body : SynAst nTok nRule) -> CoreRuleBody nTok nRule
  CorePrec  : (nGroups : Nat) ->
              (dag : CorePrecDag nGroups) ->
              (branches : List (CorePrecBranch nTok nRule nGroups)) ->
              CoreRuleBody nTok nRule

||| Complete pure structural grammar prior to optimization and state splitting.
public export
record CoreGrammar (nTok : Nat) where
  constructor MkCoreGrammar
  nRules        : Nat
  origRuleCount : Nat
  entryRule     : RuleId nRules
  origRuleOf    : Vect nRules Nat
  rules         : Vect nRules (CoreRuleBody nTok nRules)
  roleOf        : Fin nTok -> TokRole
  usesSelect    : Bool

||| Convenience constructor for a hand-built `CoreGrammar` where every rule is a
||| user rule (`origRuleCount = nRules`, `origRuleOf = [0..nRules-1]`).
public export
mkCoreGrammar : {nTok : Nat} -> (nRules : Nat) -> (entryRule : RuleId nRules) ->
                (rules : Vect nRules (CoreRuleBody nTok nRules)) ->
                (roleOf : Fin nTok -> TokRole) -> CoreGrammar nTok
mkCoreGrammar nRules entry rules roleOf =
  MkCoreGrammar nRules nRules entry (map finToNat (allFinsVect nRules)) rules roleOf False

------------------------------------------------------------------------------
-- Typed `Syn` / `RuleBody` / `GrammarSpec` / `EmbeddedDet` Structural Lowering
------------------------------------------------------------------------------

||| Extract the pure `SynAst` structure from any typed `Syn cfg n a` term
||| (erasing semantic functions while preserving all syntactic structure).
export
lowerSynStructure : (cfg : GrammarCfg) -> {n : Bool} -> {0 a : Type} ->
                    Syn cfg n a -> SynAst (cfgTokCard cfg) (cfgRuleCard cfg)
lowerSynStructure _   Fail               = AstFail
lowerSynStructure _   (Pure _)           = AstPure
lowerSynStructure cfg (Tok t)            = AstTok (MkTokId (toFin @{cfg.tokFin} t))
lowerSynStructure cfg (Map _ e)          = lowerSynStructure cfg e
lowerSynStructure cfg (Seq e1 e2)        = AstSeq (lowerSynStructure cfg e1) (lowerSynStructure cfg e2)
lowerSynStructure cfg (Alt e1 e2)        = AstAlt (lowerSynStructure cfg e1) (lowerSynStructure cfg e2)
lowerSynStructure cfg (Select _ _ u f)   = AstSelect (lowerSynStructure cfg u) (lowerSynStructure cfg f)
lowerSynStructure cfg (Ref r)            = AstRef (MkRuleId (toFin @{cfg.ruleFin} r)) 0
lowerSynStructure cfg (Guard pos l b)    = AstGuard pos (lowerSynStructure cfg l) (lowerSynStructure cfg b)
lowerSynStructure cfg (FoldMany _ _ b)   = AstFoldMany (lowerSynStructure cfg b)
lowerSynStructure cfg (Spanned e)        = AstSpanned (lowerSynStructure cfg e)
lowerSynStructure cfg (Control op e)     = AstControl op (lowerSynStructure cfg e)

lowerPrecBranches : (cfg : GrammarCfg) -> {0 g : Type} -> {auto gFin : Finite g} ->
                    {r : cfg.rule} -> Nat -> List (PrecBranch cfg g r) ->
                    List (CorePrecBranch (cfgTokCard cfg) (cfgRuleCard cfg) (card @{gFin}))
lowerPrecBranches _ _ [] = []
lowerPrecBranches cfg @{gFin} idx (MkPrecBranch prec body :: rest) =
  let finPrec = map (toFin @{gFin}) prec
      ast     = lowerSynStructure cfg body
  in MkCorePrecBranch idx finPrec ast :: lowerPrecBranches cfg @{gFin} (S idx) rest

||| Extract the pure `CoreRuleBody` from a typed `RuleBody cfg r`.
export
lowerRuleBody : (cfg : GrammarCfg) -> {r : cfg.rule} ->
                RuleBody cfg r -> CoreRuleBody (cfgTokCard cfg) (cfgRuleCard cfg)
lowerRuleBody cfg (Plain body) = CorePlain (lowerSynStructure cfg body)
lowerRuleBody cfg (PrecBody @{gFin} dag incomp branches) =
  CorePrec (card @{gFin})
           (corePrecDagFromAcyclic @{gFin} dag incomp)
           (lowerPrecBranches cfg @{gFin} 0 branches)

||| Extract the complete structural `CoreGrammar` from any typed `GrammarSpec cfg lex`.
export
lowerGrammarSpec : (cfg : GrammarCfg) -> {0 lex : Type} ->
                   GrammarSpec cfg lex -> CoreGrammar (cfgTokCard cfg)
lowerGrammarSpec cfg spec =
  let entry  = MkRuleId (toFin @{cfg.ruleFin} spec.entryRule)
      bodies = map (\i => lowerRuleBody cfg (spec.rules (fromFin @{cfg.ruleFin} i)))
                   (allFinsVect (cfgRuleCard cfg))
      roleFn = \ti => cfg.tokRole (fromFin @{cfg.tokFin} ti)
  in mkCoreGrammar (cfgRuleCard cfg) entry bodies roleFn

||| Remap every `RuleId` inside a `SynAst` via a total function `f`.
export
mapAstRules : (Fin nR1 -> Fin nR2) -> SynAst nTok nR1 -> SynAst nTok nR2
mapAstRules _ AstFail              = AstFail
mapAstRules _ AstPure              = AstPure
mapAstRules _ (AstTok t)           = AstTok t
mapAstRules f (AstSeq a b)         = AstSeq (mapAstRules f a) (mapAstRules f b)
mapAstRules f (AstAlt a b)         = AstAlt (mapAstRules f a) (mapAstRules f b)
mapAstRules f (AstSelect u br)     = AstSelect (mapAstRules f u) (mapAstRules f br)
mapAstRules f (AstRef r mask)      = AstRef (MkRuleId (f (finOf r))) mask
mapAstRules f (AstGuard p l b)     = AstGuard p (mapAstRules f l) (mapAstRules f b)
mapAstRules f (AstFoldMany b)      = AstFoldMany (mapAstRules f b)
mapAstRules f (AstSpanned e)       = AstSpanned (mapAstRules f e)
mapAstRules f (AstControl op e)    = AstControl op (mapAstRules f e)

||| Remap every `RuleId` inside a `CoreRuleBody` via a total function `f`.
export
mapRuleBodyRules : (Fin nR1 -> Fin nR2) -> CoreRuleBody nTok nR1 -> CoreRuleBody nTok nR2
mapRuleBodyRules f (CorePlain body) = CorePlain (mapAstRules f body)
mapRuleBodyRules f (CorePrec nG dag brs) =
  CorePrec nG dag (map (\b => MkCorePrecBranch b.origBranch b.prec (mapAstRules f b.body)) brs)

||| Extract a `CoreGrammar` directly from an `EmbeddedDet` (from `DetSyn.embedDet`),
||| placing `ed.entry` at rule `0` (`FZ`) and the `DFix` rules at `FS r`.
export
lowerEmbeddedDet : {0 tk : Type} -> {auto tf : Finite tk} ->
                   {role : tk -> TokRole} ->
                   {t : LangTy (card @{tf})} -> {0 a : Type} ->
                   EmbeddedDet tk @{tf} role t a -> CoreGrammar (card @{tf})
lowerEmbeddedDet {tk} {tf} {role} ed =
  let entryAst  = mapAstRules FS (lowerSynStructure (detCfg tk @{tf} role ed.ruleDefs) ed.entry)
      fixBodies = map (\r => mapRuleBodyRules FS
                               (lowerRuleBody (detCfg tk @{tf} role ed.ruleDefs) (ed.rules r)))
                      (allFinsVect ed.ruleCount)
      roleFn    = \ti => role (fromFin @{tf} ti)
  in mkCoreGrammar (S ed.ruleCount) (MkRuleId FZ) (CorePlain entryAst :: fixBodies) roleFn

------------------------------------------------------------------------------
-- Static Analysis Result & Conflict Diagnostics (Shared by Analyze/Engine/Bake)
------------------------------------------------------------------------------

||| Closed sum of deterministic-tier conflicts detected during static analysis.
public export
data ConflictKind
  = PredictOverlap        -- Competing branches share a lookahead token
  | NullableAmbiguity     -- Competing branches are both nullable
  | CoAcceptCollision     -- Competing branches accept co-accepting (Schrödinger) tokens
  | LeftRecursionNonPratt -- Left recursion outside certified Pratt operator form

public export
Eq ConflictKind where
  PredictOverlap == other = case other of
    PredictOverlap        => True
    NullableAmbiguity     => False
    CoAcceptCollision     => False
    LeftRecursionNonPratt => False
  NullableAmbiguity == other = case other of
    NullableAmbiguity     => True
    PredictOverlap        => False
    CoAcceptCollision     => False
    LeftRecursionNonPratt => False
  CoAcceptCollision == other = case other of
    CoAcceptCollision     => True
    PredictOverlap        => False
    NullableAmbiguity     => False
    LeftRecursionNonPratt => False
  LeftRecursionNonPratt == other = case other of
    LeftRecursionNonPratt => True
    PredictOverlap        => False
    NullableAmbiguity     => False
    CoAcceptCollision     => False

public export
Show ConflictKind where
  show PredictOverlap        = "PredictOverlap"
  show NullableAmbiguity     = "NullableAmbiguity"
  show CoAcceptCollision     = "CoAcceptCollision"
  show LeftRecursionNonPratt = "LeftRecursionNonPratt"

||| One conflict witness recorded at a specific rule-state and branch pair.
public export
record TierConflict (nTok, nSt : Nat) where
  constructor MkTierConflict
  stateId : StateId nSt
  branchA : Nat
  branchB : Nat
  kind    : ConflictKind
  tokens  : BitMask nTok

public export
Eq (TierConflict nTok nSt) where
  a == b =
    a.stateId == b.stateId &&
    a.branchA == b.branchA &&
    a.branchB == b.branchB &&
    a.kind == b.kind &&
    a.tokens == b.tokens

||| Complete static analysis bundle computed by `Typecomb.Compile.Analyze`.
public export
record AnalysisResult (nTok, nSt : Nat) where
  constructor MkAnalysisResult
  tier          : ExecTier
  nullableState : Vect nSt Bool
  firstState    : Vect nSt (BitMask nTok)
  followState   : Vect nSt (BitMask nTok)
  branchPredict : Vect nSt (List (BitMask nTok))
  adjMatrix     : Vect nTok (BitMask nTok)
  conflicts     : List (TierConflict nTok nSt)
  isPrattState  : Vect nSt Bool

||| Exact predict set `FIRST(rhs) ∪ (if nullable(rhs) then FOLLOW(st) else ∅)`
||| (filtered by token guards) for every branch of state `st`.
public export
branchFirst : {nTok, nSt : Nat} -> AnalysisResult nTok nSt -> Fin nSt -> List (BitMask nTok)
branchFirst res st = index st res.branchPredict
