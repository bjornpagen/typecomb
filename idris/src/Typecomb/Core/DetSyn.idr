-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Krishnaswami & Yallop (PLDI 2019) intrinsic typed LL(1) grammar layer
||| (`DetSyn`) with dual guarded/unguarded contexts `(gamma, delta)`,
||| type-level `(null, first, flast)` `LangTy` algebra over `BitMask`,
||| compile-time `ConflictFree` and `Apart` predicates, and total type-preserving
||| embedding `embedDet` into `Typecomb.Core.Syn`.
module Typecomb.Core.DetSyn

import public Data.Fin
import Data.List
import public Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import public Data.Vect
import Data.Vect.Elem as VElem
import public Decidable.Equality
import public Typecomb.Core.BitMask
import public Typecomb.Core.Cursor
import public Typecomb.Core.Finite
import public Typecomb.Core.Syn

%default total

------------------------------------------------------------------------------
-- LangTy: Krishnaswami & Yallop (null, first, flast) Type Algebra
------------------------------------------------------------------------------

||| LL(1) language type tracking nullability, `FIRST` token set, and
||| `FOLLOW_LAST` (`flast`) token set over a closed vocabulary of `nTok` tokens.
public export
record LangTy (nTok : Nat) where
  constructor MkLangTy
  null  : Bool
  first : BitMask nTok
  flast : BitMask nTok

public export
Eq (LangTy nTok) where
  MkLangTy n1 f1 l1 == MkLangTy n2 f2 l2 = n1 == n2 && f1 == f2 && l1 == l2

||| Type of the failing / empty language (`⊥`).
public export
tyFail : {0 nTok : Nat} -> LangTy nTok
tyFail = MkLangTy False emptyMask emptyMask

||| Type of the empty-string language (`ε`).
public export
tyPure : {0 nTok : Nat} -> LangTy nTok
tyPure = MkLangTy True emptyMask emptyMask

||| Type of a single token `i : Fin nTok`.
public export
tyTok : {nTok : Nat} -> Fin nTok -> LangTy nTok
tyTok i = MkLangTy False (singleton i) emptyMask

||| Type of a single token from any `Finite` token vocabulary.
public export
tyTokOf : {0 tk : Type} -> Finite tk => tk -> LangTy (card {t = tk})
tyTokOf t = tyTok (toFin t)

||| Type of an LL(1) alternation `e1 | e2`.
public export
tyAlt : LangTy nTok -> LangTy nTok -> LangTy nTok
tyAlt t1 t2 =
  MkLangTy
    (t1.null || t2.null)
    (union t1.first t2.first)
    (union t1.flast t2.flast)

||| Type of an LL(1) sequence `e1 · e2`.
public export
tySeq : LangTy nTok -> LangTy nTok -> LangTy nTok
tySeq t1 t2 =
  MkLangTy
    (t1.null && t2.null)
    (if t1.null then union t1.first t2.first else t1.first)
    (if t2.null then union t1.flast (union t2.first t2.flast) else t2.flast)

public export
tyFixGo : Nat -> (LangTy nTok -> LangTy nTok) -> LangTy nTok -> LangTy nTok
tyFixGo Z _ cur = cur
tyFixGo (S k) f cur =
  let next = f cur
  in if next == cur then cur else tyFixGo k f next

||| Least fixed point of a monotone `LangTy` operator, guaranteed to converge
||| within `2 * nTok + 2` steps (exact lattice height of `Bool × BitMask × BitMask`).
public export
tyFix : {nTok : Nat} -> (LangTy nTok -> LangTy nTok) -> LangTy nTok
tyFix {nTok} f = tyFixGo (2 * nTok + 2) f (tyFail {nTok})

------------------------------------------------------------------------------
-- Erased LL(1) Disjointness Predicates
------------------------------------------------------------------------------

||| Tokens that may legally continue `t1` (so cannot also start a following `t2`).
public export
seqConflictMask : LangTy nTok -> BitMask nTok
seqConflictMask t1 = if t1.null then union t1.first t1.flast else t1.flast

||| Erased LL(1) alternation condition (`t1 # t2`):
||| at most one branch is nullable, and their `FIRST` sets are disjoint.
public export
0 ConflictFree : LangTy nTok -> LangTy nTok -> Type
ConflictFree t1 t2 = (NotBothTrue t1.null t2.null, Disjoint t1.first t2.first)

||| Erased LL(1) sequence condition (`t1 • t2`):
||| tokens continuing `t1` (`flast(t1)`, plus `first(t1)` when `t1` is nullable)
||| are disjoint from `first(t2)`.
public export
0 Apart : LangTy nTok -> LangTy nTok -> Type
Apart t1 t2 = Disjoint (seqConflictMask t1) t2.first

||| Decision procedure for `ConflictFree t1 t2`.
public export
decConflictFree : (t1, t2 : LangTy nTok) -> Dec (ConflictFree t1 t2)
decConflictFree t1 t2 = case decNotBothTrue t1.null t2.null of
  No contraNull => No (\(okNull, _) => contraNull okNull)
  Yes okNull => case decDisjoint t1.first t2.first of
    Yes okDisj    => Yes (okNull, okDisj)
    No contraDisj => No (\(_, okDisj) => contraDisj okDisj)

||| Decision procedure for `Apart t1 t2`.
public export
decApart : (t1, t2 : LangTy nTok) -> Dec (Apart t1 t2)
decApart t1 t2 = decDisjoint (seqConflictMask t1) t2.first

------------------------------------------------------------------------------
-- Dual-Context Intrinsic Typed LL(1) Syntax (`DetSyn`)
------------------------------------------------------------------------------

||| Erased-type binding entry pairing a `LangTy` with an erased semantic result `Type`.
public export
record DetBinding (nTok : Nat) where
  constructor MkDetBinding
  langTy  : LangTy nTok
  0 valTy : Type

||| Typing context mapping recursive parser variables to `(LangTy, 0 result Type)`.
public export
DetCtx : (nTok : Nat) -> Type
DetCtx nTok = List (DetBinding nTok)

||| Context promotion for `DSeq`: when the left side is non-nullable (`False`),
||| guarded variables in `delta` unlock into `gamma`; otherwise `gamma` is unchanged.
public export
seqGamma : Bool -> DetCtx nTok -> DetCtx nTok -> DetCtx nTok
seqGamma True  gamma _     = gamma
seqGamma False gamma delta = gamma ++ delta

||| Guarded context after the left side of `DSeq`: cleared once unlocked (`False`).
public export
seqDelta : Bool -> DetCtx nTok -> DetCtx nTok
seqDelta True  delta = delta
seqDelta False _     = []

||| Intrinsically LL(1)-deterministic, guarded-recursive parser syntax:
||| - `gamma`: unguarded context (variables safe to invoke via `DVar`)
||| - `delta`: guarded context (bound by enclosing `DFix`, unlocked into `gamma`
|||            only after the left side of `DSeq` strictly consumes input)
||| - `ty`: exact static `(null, first, flast)` `LangTy`
||| - `a`: semantic result type
public export
data DetSyn : (tk : Type) -> {auto tf : Finite tk} ->
              (gamma : DetCtx (card @{tf})) ->
              (delta : DetCtx (card @{tf})) ->
              (ty : LangTy (card @{tf})) ->
              (a : Type) -> Type where
  DFail : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} -> {0 a : Type} ->
          DetSyn tk @{tf} gamma delta (DetSyn.tyFail {nTok = card @{tf}}) a
  DPure : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} -> {0 a : Type} ->
          (val : a) ->
          DetSyn tk @{tf} gamma delta (DetSyn.tyPure {nTok = card @{tf}}) a
  DTok  : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          (t : tk) ->
          DetSyn tk @{tf} gamma delta (tyTok (toFin @{tf} t)) TokSlice
  DMap  : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          {t : LangTy (card @{tf})} -> {0 a, b : Type} ->
          (f : a -> b) ->
          DetSyn tk @{tf} gamma delta t a ->
          DetSyn tk @{tf} gamma delta t b
  DAlt  : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          {t1, t2 : LangTy (card @{tf})} -> {0 a : Type} ->
          {auto 0 ok : ConflictFree t1 t2} ->
          DetSyn tk @{tf} gamma delta t1 a ->
          DetSyn tk @{tf} gamma delta t2 a ->
          DetSyn tk @{tf} gamma delta (tyAlt t1 t2) a
  DSeq  : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          {t1, t2 : LangTy (card @{tf})} -> {0 a, b : Type} ->
          {auto 0 ok : Apart t1 t2} ->
          DetSyn tk @{tf} gamma delta t1 a ->
          DetSyn tk @{tf} (seqGamma t1.null gamma delta)
                          (seqDelta t1.null delta) t2 b ->
          DetSyn tk @{tf} gamma delta (tySeq t1 t2) (a, b)
  DVar  : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          {t : LangTy (card @{tf})} -> {0 a : Type} ->
          (v : Elem (MkDetBinding t a) gamma) ->
          DetSyn tk @{tf} gamma delta t a
  DFix  : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          {t : LangTy (card @{tf})} -> {0 a : Type} ->
          DetSyn tk @{tf} gamma (MkDetBinding t a :: delta) t a ->
          DetSyn tk @{tf} gamma delta t a

------------------------------------------------------------------------------
-- Ergonomic Smart Constructors & Derived LL(1) Combinators
------------------------------------------------------------------------------

||| Invoke a guarded-unlocked variable from `gamma` via auto-search.
public export
dvar : {0 tk : Type} -> {auto tf : Finite tk} ->
       {0 gamma, delta : DetCtx (card @{tf})} ->
       {t : LangTy (card @{tf})} -> {0 a : Type} ->
       {auto v : Elem (MkDetBinding t a) gamma} ->
       DetSyn tk @{tf} gamma delta t a
dvar {v} = DVar v

||| LL(1) sequence keeping the right value.
public export
dseqR : {0 tk : Type} -> {auto tf : Finite tk} ->
        {0 gamma, delta : DetCtx (card @{tf})} ->
        {t1, t2 : LangTy (card @{tf})} -> {0 a, b : Type} ->
        {auto 0 ok : Apart t1 t2} ->
        DetSyn tk @{tf} gamma delta t1 a ->
        DetSyn tk @{tf} (seqGamma t1.null gamma delta)
                        (seqDelta t1.null delta) t2 b ->
        DetSyn tk @{tf} gamma delta (tySeq t1 t2) b
dseqR p q = DMap snd (DSeq p q)

||| LL(1) sequence keeping the left value.
public export
dseqL : {0 tk : Type} -> {auto tf : Finite tk} ->
        {0 gamma, delta : DetCtx (card @{tf})} ->
        {t1, t2 : LangTy (card @{tf})} -> {0 a, b : Type} ->
        {auto 0 ok : Apart t1 t2} ->
        DetSyn tk @{tf} gamma delta t1 a ->
        DetSyn tk @{tf} (seqGamma t1.null gamma delta)
                        (seqDelta t1.null delta) t2 b ->
        DetSyn tk @{tf} gamma delta (tySeq t1 t2) a
dseqL p q = DMap fst (DSeq p q)

||| LL(1) optional combinator (`p | pure Nothing`), requiring `p` to be non-nullable.
public export
dopt : {0 tk : Type} -> {auto tf : Finite tk} ->
       {0 gamma, delta : DetCtx (card @{tf})} ->
       {t : LangTy (card @{tf})} -> {0 a : Type} ->
       {auto 0 ok : ConflictFree t (DetSyn.tyPure {nTok = card @{tf}})} ->
       DetSyn tk @{tf} gamma delta t a ->
       DetSyn tk @{tf} gamma delta (tyAlt t (DetSyn.tyPure {nTok = card @{tf}})) (Maybe a)
dopt p = DAlt (DMap Just p) (DPure Nothing)

------------------------------------------------------------------------------
-- Embedding `DetSyn` into `Typecomb.Core.Syn` (Preserving All `DFix` Rules!)
------------------------------------------------------------------------------

||| Collect the `DetBinding` signature of every `DFix` binder in pre-order.
public export
fixSigs : {0 tk : Type} -> {auto tf : Finite tk} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          {t : LangTy (card @{tf})} -> {0 a : Type} ->
          DetSyn tk @{tf} gamma delta t a -> List (DetBinding (card @{tf}))
fixSigs DFail               = []
fixSigs (DPure _)           = []
fixSigs (DTok _)            = []
fixSigs (DMap _ e)          = fixSigs e
fixSigs (DAlt e1 e2)        = fixSigs e1 ++ fixSigs e2
fixSigs (DSeq e1 e2)        = fixSigs e1 ++ fixSigs e2
fixSigs (DVar _)            = []
fixSigs (DFix {t} {a} body) = MkDetBinding t a :: fixSigs body

||| Construct a `GrammarCfg` whose nonterminal rules are `Fin k`, typed and
||| nullability-indexed directly by `defs : Vect k (DetBinding (card @{tf}))`.
public export
detCfg : (0 tk : Type) -> {auto tf : Finite tk} ->
         (tokRole : tk -> TokRole) ->
         {k : Nat} -> (defs : Vect k (DetBinding (card @{tf}))) ->
         GrammarCfg
detCfg tk @{tf} role defs =
  MkGrammarCfg tk tf role (Fin k) %search
    (\i => (index i defs).valTy)
    (\i => (index i defs).langTy.null)

0 indexElemEq : (el : VElem.Elem x xs) -> index (elemToFin el) xs = x
indexElemEq Here      = Refl
indexElemEq (There e) = indexElemEq e

refFromElem : {0 tk : Type} -> {tf : Finite tk} -> {role : tk -> TokRole} ->
              {k : Nat} -> {defs : Vect k (DetBinding (card @{tf}))} ->
              {t : LangTy (card @{tf})} -> {0 a : Type} ->
              VElem.Elem (MkDetBinding t a) defs ->
              Syn (detCfg tk @{tf} role defs) t.null a
refFromElem {tk} {tf} {role} {defs} el =
  replace {p = \b => Syn (detCfg tk @{tf} role defs) b.langTy.null b.valTy}
          (indexElemEq el)
          (Ref (elemToFin el))

splitAll : {xs, ys : List u} -> All p (xs ++ ys) -> (All p xs, All p ys)
splitAll {xs = []}     zs        = ([], zs)
splitAll {xs = _ :: _} (z :: zs) =
  let (ls, rs) = splitAll zs
  in (z :: ls, rs)

appendAll : All p xs -> All p ys -> All p (xs ++ ys)
appendAll []        ys = ys
appendAll (x :: xs) ys = x :: appendAll xs ys

indexAllElem : Elem x xs -> All p xs -> p x
indexAllElem Here      (px :: _)  = px
indexAllElem (There e) (_  :: ps) = indexAllElem e ps

idElemsVect : (xs : List u) -> All (\x => VElem.Elem x (fromList xs)) xs
idElemsVect []        = []
idElemsVect (x :: xs) = Here :: mapProperty There (idElemsVect xs)

embedGo : {0 tk : Type} -> {tf : Finite tk} -> {role : tk -> TokRole} ->
          {k : Nat} -> {defs : Vect k (DetBinding (card @{tf}))} ->
          {0 gamma, delta : DetCtx (card @{tf})} ->
          {t : LangTy (card @{tf})} -> {0 a : Type} ->
          (e : DetSyn tk @{tf} gamma delta t a) ->
          All (\p => VElem.Elem p defs) gamma ->
          All (\p => VElem.Elem p defs) delta ->
          All (\p => VElem.Elem p defs) (fixSigs e) ->
          ( Syn (detCfg tk @{tf} role defs) t.null a
          , All (\p => Syn (detCfg tk @{tf} role defs) p.langTy.null p.valTy) (fixSigs e)
          )
embedGo DFail _ _ _ = (Fail, [])
embedGo (DPure x) _ _ _ = (Pure x, [])
embedGo (DTok tkVal) _ _ _ = (Tok tkVal, [])
embedGo (DMap f e) gEnv dEnv sub =
  let (s, bs) = embedGo e gEnv dEnv sub
  in (Map f s, bs)
embedGo (DAlt e1 e2) gEnv dEnv sub =
  let (sub1, sub2) = splitAll sub
      (s1, b1) = embedGo e1 gEnv dEnv sub1
      (s2, b2) = embedGo e2 gEnv dEnv sub2
  in (Alt s1 s2, appendAll b1 b2)
embedGo (DSeq {t1} e1 e2) gEnv dEnv sub =
  let (sub1, sub2) = splitAll sub
      (s1, b1) = embedGo e1 gEnv dEnv sub1
      (s2, b2) = goRight t1.null e2 gEnv dEnv sub2
  in (Seq s1 s2, appendAll b1 b2)
  where
    goRight : (b : Bool) ->
              {t2 : LangTy (card @{tf})} -> {0 c : Type} ->
              (rhs : DetSyn tk @{tf} (seqGamma b gamma delta)
                                     (seqDelta b delta) t2 c) ->
              All (\p => VElem.Elem p defs) gamma ->
              All (\p => VElem.Elem p defs) delta ->
              All (\p => VElem.Elem p defs) (fixSigs rhs) ->
              ( Syn (detCfg tk @{tf} role defs) t2.null c
              , All (\p => Syn (detCfg tk @{tf} role defs) p.langTy.null p.valTy) (fixSigs rhs)
              )
    goRight True  rhs gE dE sR = embedGo rhs gE dE sR
    goRight False rhs gE dE sR = embedGo rhs (appendAll gE dE) [] sR
embedGo (DVar v) gEnv _ _ =
  (refFromElem (indexAllElem v gEnv), [])
embedGo (DFix body) gEnv dEnv (selfEl :: bodySub) =
  let (bodySyn, bodyRules) = embedGo body gEnv (selfEl :: dEnv) bodySub
  in (refFromElem selfEl, bodySyn :: bodyRules)

lookupBody : {0 tk : Type} -> {tf : Finite tk} -> {role : tk -> TokRole} ->
             {k : Nat} -> {defs : Vect k (DetBinding (card @{tf}))} ->
             (xs : List (DetBinding (card @{tf}))) ->
             All (\p => Syn (detCfg tk @{tf} role defs) p.langTy.null p.valTy) xs ->
             (i : Fin (length xs)) ->
             Syn (detCfg tk @{tf} role defs)
                 (index i (fromList xs)).langTy.null
                 (index i (fromList xs)).valTy
lookupBody (x :: _)  (s :: _)  FZ     = s
lookupBody (_ :: xs) (_ :: ss) (FS i) = lookupBody xs ss i

lookupRuleBody : {0 tk : Type} -> {tf : Finite tk} -> {role : tk -> TokRole} ->
                 (xs : List (DetBinding (card @{tf}))) ->
                 All (\p => Syn (detCfg tk @{tf} role (fromList xs)) p.langTy.null p.valTy) xs ->
                 (i : Fin (length xs)) ->
                 RuleBody (detCfg tk @{tf} role (fromList xs)) i
lookupRuleBody xs bodies i = Plain (lookupBody xs bodies i)

||| Result of embedding a closed `DetSyn` (including any nested `DFix` binders)
||| into `Syn`: packages the generated rule signatures, entry `Syn`, and total
||| `rules` table over `detCfg tk role defs`.
public export
record EmbeddedDet (0 tk : Type) {auto tf : Finite tk}
                   (role : tk -> TokRole)
                   (t : LangTy (card @{tf}))
                   (0 a : Type) where
  constructor MkEmbeddedDet
  ruleCount : Nat
  ruleDefs  : Vect ruleCount (DetBinding (card @{tf}))
  entry     : Syn (detCfg tk @{tf} role ruleDefs) t.null a
  rules     : (r : Fin ruleCount) -> RuleBody (detCfg tk @{tf} role ruleDefs) r

||| Embed any closed `DetSyn` (with arbitrary nested `DFix` recursion) cleanly
||| into `Typecomb.Core.Syn` with zero type loss and zero escape hatches.
public export
embedDet : {0 tk : Type} -> {auto tf : Finite tk} ->
           (role : tk -> TokRole) ->
           {t : LangTy (card @{tf})} -> {0 a : Type} ->
           (e : DetSyn tk @{tf} [] [] t a) ->
           EmbeddedDet tk @{tf} role t a
embedDet {tk} {tf} role e =
  let (entrySyn, bodies) =
        embedGo {defs = fromList (fixSigs e)} {role} e [] [] (idElemsVect (fixSigs e))
  in MkEmbeddedDet (length (fixSigs e)) (fromList (fixSigs e)) entrySyn
                   (lookupRuleBody {role} (fixSigs e) bodies)

0 splitEmptyL : (xs, ys : List u) -> xs ++ ys = [] -> xs = []
splitEmptyL []       _ _  = Refl
splitEmptyL (_ :: _) _ eq = absurd eq

0 splitEmptyR : (xs, ys : List u) -> xs ++ ys = [] -> ys = []
splitEmptyR []       ys eq = eq
splitEmptyR (_ :: _) _  eq = absurd eq

||| Embed a `DFix`-free closed `DetSyn` directly into an arbitrary caller
||| `GrammarCfg` sharing the same token vocabulary `cfg.tok`.
public export
embedDetDirect : (cfg : GrammarCfg) ->
                 {t : LangTy (card @{cfg.tokFin})} -> {0 a : Type} ->
                 (e : DetSyn cfg.tok @{cfg.tokFin} [] [] t a) ->
                 {auto 0 noFix : fixSigs @{cfg.tokFin} e = []} ->
                 Syn cfg t.null a
embedDetDirect cfg DFail          = Fail
embedDetDirect cfg (DPure x)      = Pure x
embedDetDirect cfg (DTok tkVal)   = Tok tkVal
embedDetDirect cfg (DMap f e)     {noFix} = Map f (embedDetDirect cfg e {noFix})
embedDetDirect cfg (DAlt e1 e2)   {noFix} =
  Alt (embedDetDirect cfg e1 {noFix = splitEmptyL (fixSigs @{cfg.tokFin} e1) (fixSigs @{cfg.tokFin} e2) noFix})
      (embedDetDirect cfg e2 {noFix = splitEmptyR (fixSigs @{cfg.tokFin} e1) (fixSigs @{cfg.tokFin} e2) noFix})
embedDetDirect cfg (DSeq {t1} e1 e2) {noFix} =
  Seq (embedDetDirect cfg e1 {noFix = splitEmptyL (fixSigs @{cfg.tokFin} e1) (fixSigs @{cfg.tokFin} e2) noFix})
      (goR t1.null e2 (splitEmptyR (fixSigs @{cfg.tokFin} e1) (fixSigs @{cfg.tokFin} e2) noFix))
  where
    goR : (b : Bool) -> {t2 : LangTy (card @{cfg.tokFin})} -> {0 c : Type} ->
          (rhs : DetSyn cfg.tok @{cfg.tokFin} (seqGamma b [] [])
                                              (seqDelta b []) t2 c) ->
          (0 eq : fixSigs @{cfg.tokFin} rhs = []) ->
          Syn cfg t2.null c
    goR True  rhs eq = embedDetDirect cfg rhs {noFix = eq}
    goR False rhs eq = embedDetDirect cfg rhs {noFix = eq}
embedDetDirect _ (DVar v)                = absurd v
embedDetDirect _ (DFix _) {noFix = Refl} impossible
