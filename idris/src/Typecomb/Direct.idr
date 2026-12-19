-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General-purpose direct-style total indexed-cursor parser combinators over
||| flat `Typecomb.Core.Cursor.TokenTape`.
|||
||| Architecture:
||| - Machine-`Int` token index (`pos : Int`) with 3-slot `TOK_END_INPUT`
|||   sentinel padding on `TokenTape` (zero `Nat` indexing, zero `choose`).
||| - Erased progress proofs (`Step c rem' rem`) and `Accessible LT` termination
|||   witnesses (`%default total`, zero `assert_total`, zero `believe_me`).
||| - Persistent rollbackable side-log `log` (zero `Linear.Vec`, zero `Mark`
|||   allocation, O(1) free snapshot/rollback on speculative `alt0IO`).
||| - Zero-allocation structured error descriptors `err` (rendered only on failure)
|||   with `Commitment` (`Open | Committed`), `Severity` (`Recoverable | Fatal`),
|||   and furthest-position error merging.
module Typecomb.Direct

import public Control.WellFounded
import public Data.Bool
import public Data.List
import public Data.List1
import public Data.Nat
import public Data.Nat.Order.Properties
import public Typecomb.Core.Cursor

%default total

------------------------------------------------------------------------------
-- Commitment, Severity, DirectState, DirectRes, DirectCheck
------------------------------------------------------------------------------

||| Whether the current speculative branch has committed to its parse path.
public export
data Commitment = Open | Committed

||| Whether a parse error permits backtracking (`Recoverable`) or aborts
||| enclosing speculative alternatives (`Fatal`).
public export
data Severity = Recoverable | Fatal

||| Direct-style parser cursor state at erased remaining-token count `rem`.
||| Constructor is module-private so `pos` and `rem` stay locked in lockstep.
export
data DirectState : (lg : Type) -> (0 rem : Nat) -> Type where
  MkDirectState :
    (pos : Int) ->
    (remVal : Nat) ->
    (0 remEq : remVal = rem) ->
    (com : Commitment) ->
    (sideLog : lg) ->
    DirectState lg rem

||| Outcome of running a direct-style parser step with erased progress proof.
public export
data DirectRes : (0 c : Bool) -> (0 rem : Nat) -> (lg : Type) -> (err : Type) -> (a : Type) -> Type where
  DOk  : {0 rem' : Nat} -> (0 step : Step c rem' rem) ->
         (st : DirectState lg rem') -> (val : a) -> DirectRes c rem lg err a
  DErr : {0 rem' : Nat} -> (st : DirectState lg rem') ->
         (sev : Severity) -> (errs : List1 err) -> DirectRes c rem lg err a

||| Outcome of a zero-token lookahead or layout check (preserves `rem`).
public export
data DirectCheck : (0 rem : Nat) -> (lg : Type) -> (err : Type) -> Type where
  DCOk  : (st : DirectState lg rem) -> DirectCheck rem lg err
  DCErr : (st : DirectState lg rem) -> (sev : Severity) -> (errs : List1 err) -> DirectCheck rem lg err

||| Outcome of running a speculative open branch (`tryOpenIO`), preserving its
||| exact erased `Step c` progress witness on success while rolling back on
||| open recoverable failure.
public export
data SpecRes : (0 c : Bool) -> (0 rem : Nat) -> (lg : Type) -> (err : Type) -> (a : Type) -> Type where
  SpecOk   : {0 rem' : Nat} -> (0 step : Step c rem' rem) ->
             (st : DirectState lg rem') -> (val : a) -> SpecRes c rem lg err a
  SpecMiss : (st : DirectState lg rem) -> SpecRes c rem lg err a
  SpecErr  : {0 rem' : Nat} -> (st : DirectState lg rem') ->
             (sev : Severity) -> (errs : List1 err) -> SpecRes c rem lg err a

------------------------------------------------------------------------------
-- O(1) State Inspection & Side-Log Updates
------------------------------------------------------------------------------

||| Current machine-`Int` token index in `TokenTape`.
export %inline
dsPos : DirectState lg rem -> Int
dsPos (MkDirectState pos _ _ _ _) = pos

||| Current persistent side-log value.
export %inline
dsLog : DirectState lg rem -> lg
dsLog (MkDirectState _ _ _ _ lg) = lg

||| Mark the active branch as committed (disabling backtracking out of it).
export %inline
dsCommit : DirectState lg rem -> DirectState lg rem
dsCommit (MkDirectState pos r eq _ lg) = MkDirectState pos r eq Committed lg

||| Purely update the persistent side-log (automatically rolled back on failure).
export %inline
dsUpdateLog : (lg -> lg) -> DirectState lg rem -> DirectState lg rem
dsUpdateLog f (MkDirectState pos r eq com lg) = MkDirectState pos r eq com (f lg)

%inline
joinCom : Commitment -> Commitment -> Commitment
joinCom Committed _ = Committed
joinCom Open      c = c

------------------------------------------------------------------------------
-- Primitive Steps, Tag Matching, and Severity Helpers
------------------------------------------------------------------------------

export %inline
pureOk : a -> DirectState lg rem -> DirectRes False rem lg err a
pureOk v st = DOk StepSame st v

export %inline
weakenRes : {0 c : Bool} -> DirectRes c rem lg err a -> DirectRes False rem lg err a
weakenRes (DOk step st v) = DOk (stepWeaken step) st v
weakenRes (DErr st sev es) = DErr st sev es

export %inline
mustWorkRes : DirectRes c rem lg err a -> DirectRes c rem lg err a
mustWorkRes (DOk step st v) = DOk step st v
mustWorkRes (DErr st _ es)  = DErr st Fatal es

export %inline
tryRes : DirectRes c rem lg err a -> DirectRes c rem lg err a
tryRes (DOk step st v) = DOk step st v
tryRes (DErr st _ es)  = DErr st Recoverable es

export %inline
failWith : err -> DirectState lg r -> DirectRes c rem lg err a
failWith e st = DErr st Recoverable (e ::: [])

export %inline
fatalWith : err -> DirectState lg r -> DirectRes c rem lg err a
fatalWith e st = DErr st Fatal (e ::: [])

||| Advance cursor by 1 token, returning the consumed machine-`Int` index and
||| an erased `Step True` proof (zero `IO`, zero `choose`).
export %inline
stepTok : (onEof : err) -> DirectState lg rem -> DirectRes True rem lg err Int
stepTok onEof (MkDirectState pos Z eq com lg) =
  DErr (MkDirectState pos Z eq com lg) Recoverable (onEof ::: [])
stepTok _ (MkDirectState pos (S r) eq com lg) =
  let 0 lt : LT r rem = rewrite sym eq in reflexive in
  DOk (StepLt lt) (MkDirectState (pos + 1) r Refl com lg) pos

||| Match an exact 1-byte token tag in `TokenTape` and advance by 1 token.
export %inline
expectTagIO : TokenTape -> (want : Bits8) -> (onMismatch : Int -> IO err) ->
              DirectState lg rem -> IO (DirectRes True rem lg err Int)
expectTagIO _ _ onMismatch (MkDirectState pos Z eq com lg) = do
  e <- onMismatch pos
  pure (DErr (MkDirectState pos Z eq com lg) Recoverable (e ::: []))
expectTagIO tape want onMismatch (MkDirectState pos (S r) eq com lg) = do
  t <- tapeTagIO tape pos
  if t == want
    then
      let 0 lt : LT r rem = rewrite sym eq in reflexive in
      pure (DOk (StepLt lt) (MkDirectState (pos + 1) r Refl com lg) pos)
    else do
      e <- onMismatch pos
      pure (DErr (MkDirectState pos (S r) eq com lg) Recoverable (e ::: []))

------------------------------------------------------------------------------
-- Zero-Allocation Speculative Choice & Optional Combinators
------------------------------------------------------------------------------

||| Run a parser speculatively in an `Open` scope, rolling back O(1) on open
||| recoverable failure (`SpecMiss`) while preserving committed/fatal errors
||| (`SpecErr`) and the exact erased `Step c` witness on success (`SpecOk`).
export %inline
tryOpenIO : DirectState lg rem ->
            (DirectState lg rem -> IO (DirectRes c rem lg err a)) ->
            IO (SpecRes c rem lg err a)
tryOpenIO st@(MkDirectState sPos sRem sEq outerCom sLog) f =
  case !(f (MkDirectState sPos sRem sEq Open sLog)) of
    DOk sp (MkDirectState p1 r1 e1 _ l1) v =>
      pure (SpecOk sp (MkDirectState p1 r1 e1 outerCom l1) v)
    DErr (MkDirectState _ _ _ Open _) Recoverable _ =>
      pure (SpecMiss st)
    DErr (MkDirectState p1 r1 e1 c1 l1) sev es =>
      pure (SpecErr (MkDirectState p1 r1 e1 (joinCom outerCom c1) l1) sev es)

||| Speculative alternative with `Commitment`/`Severity`/furthest-position
||| error merging and O(1) free rollback (no `Mark` struct, no vector trim).
export %inline
alt0IO : {0 c1, c2 : Bool} ->
         DirectState lg rem ->
         (DirectState lg rem -> IO (DirectRes c1 rem lg err a)) ->
         (DirectState lg rem -> IO (DirectRes c2 rem lg err a)) ->
         IO (DirectRes (c1 && c2) rem lg err a)
alt0IO (MkDirectState sPos sRem sEq outerCom sLog) f g =
  case !(f (MkDirectState sPos sRem sEq Open sLog)) of
    DOk s1 (MkDirectState p1 r1 e1 _ l1) v1 =>
      pure (DOk (stepAltL {c1} {c2} s1) (MkDirectState p1 r1 e1 outerCom l1) v1)
    DErr (MkDirectState p1 r1 e1 Open _) Recoverable errs1 =>
      case !(g (MkDirectState sPos sRem sEq Open sLog)) of
        DOk s2 (MkDirectState p2 r2 e2 _ l2) v2 =>
          pure (DOk (stepAltR {c1} {c2} s2) (MkDirectState p2 r2 e2 outerCom l2) v2)
        DErr (MkDirectState p2 r2 e2 Open l2) Recoverable errs2 =>
          if p1 > p2 then
            pure (DErr (MkDirectState p1 r1 e1 outerCom l2) Recoverable errs1)
          else if p2 > p1 then
            pure (DErr (MkDirectState p2 r2 e2 outerCom l2) Recoverable errs2)
          else
            pure (DErr (MkDirectState p2 r2 e2 outerCom l2) Recoverable (errs1 ++ errs2))
        DErr (MkDirectState p2 r2 e2 c2' l2) sev2 errs2 =>
          pure (DErr (MkDirectState p2 r2 e2 (joinCom outerCom c2') l2) sev2 errs2)
    DErr (MkDirectState p1 r1 e1 c1' l1) sev1 errs1 =>
      pure (DErr (MkDirectState p1 r1 e1 (joinCom outerCom c1') l1) sev1 errs1)

||| Consuming speculative alternative (`c1 = True, c2 = True`).
export %inline
altIO : DirectState lg rem ->
        (DirectState lg rem -> IO (DirectRes True rem lg err a)) ->
        (DirectState lg rem -> IO (DirectRes True rem lg err a)) ->
        IO (DirectRes True rem lg err a)
altIO st f g = alt0IO {c1 = True} {c2 = True} st f g

export %inline
optWithIO : a -> DirectState lg rem ->
            (DirectState lg rem -> IO (DirectRes True rem lg err a)) ->
            IO (DirectRes False rem lg err a)
optWithIO def st f = alt0IO {c1 = True} {c2 = False} st f (\s => pure (DOk StepSame s def))

export %inline
optMaybeIO : DirectState lg rem ->
             (DirectState lg rem -> IO (DirectRes True rem lg err a)) ->
             IO (DirectRes False rem lg err (Maybe a))
optMaybeIO st f =
  alt0IO {c1 = True} {c2 = False} st
    (\s => case !(f s) of
             DOk sp s' v => pure (DOk sp s' (Just v))
             DErr s' sev es => pure (DErr s' sev es))
    (\s => pure (DOk StepSame s Nothing))

export %inline
altEitherIO : DirectState lg rem ->
              (DirectState lg rem -> IO (DirectRes True rem lg err a)) ->
              (DirectState lg rem -> IO (DirectRes True rem lg err b)) ->
              IO (DirectRes True rem lg err (Either a b))
altEitherIO st f g =
  altIO st
    (\s => case !(f s) of { DOk sp s' v => pure (DOk sp s' (Left v));  DErr s' sev es => pure (DErr s' sev es) })
    (\s => case !(g s) of { DOk sp s' v => pure (DOk sp s' (Right v)); DErr s' sev es => pure (DErr s' sev es) })

------------------------------------------------------------------------------
-- Tail-Recursive Total Repetition Combinators (`SnocList`, Erased `Accessible`)
------------------------------------------------------------------------------

||| Repeat a consuming parser zero or more times using a tail-recursive `SnocList`.
export
manyIO : {0 bound, rem : Nat} ->
         (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
         DirectState lg rem ->
         ({0 r : Nat} -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
         IO (DirectRes False rem lg err (List a))
manyIO acc le st item = go [<] StepSame (stepAccLe acc le) st
  where
    go : {0 cur : Nat} -> SnocList a -> (0 sp : Step False cur rem) ->
         (0 _ : Accessible LT cur) -> DirectState lg cur -> IO (DirectRes False rem lg err (List a))
    go sn sp (Access rec) (MkDirectState sPos sRem sEq outerCom sLog) =
      case !(item (stepLte sp) (MkDirectState sPos sRem sEq Open sLog)) of
        DOk sp1 (MkDirectState p1 r1 e1 _ l1) v =>
          go (sn :< v) (stepAddF sp sp1) (rec _ (stepLt sp1)) (MkDirectState p1 r1 e1 outerCom l1)
        DErr (MkDirectState _ _ _ Open _) Recoverable _ =>
          pure (DOk sp (MkDirectState sPos sRem sEq outerCom sLog) (sn <>> []))
        DErr (MkDirectState p1 r1 e1 c1 l1) sev es =>
          pure (DErr (MkDirectState p1 r1 e1 (joinCom outerCom c1) l1) sev es)

||| Repeat a consuming parser zero or more times while `canStart pos` holds.
export
manyWhileIO : {0 bound, rem : Nat} ->
              (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
              DirectState lg rem ->
              (canStart : Int -> IO Bool) ->
              ({0 r : Nat} -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
              IO (DirectRes False rem lg err (List a))
manyWhileIO acc le st canStart item = go [<] StepSame (stepAccLe acc le) st
  where
    go : {0 cur : Nat} -> SnocList a -> (0 sp : Step False cur rem) ->
         (0 _ : Accessible LT cur) -> DirectState lg cur -> IO (DirectRes False rem lg err (List a))
    go sn sp (Access rec) st0@(MkDirectState sPos sRem sEq outerCom sLog) = do
      ok <- canStart sPos
      if not ok then pure (DOk sp st0 (sn <>> []))
        else
          case !(item (stepLte sp) (MkDirectState sPos sRem sEq Open sLog)) of
            DOk sp1 (MkDirectState p1 r1 e1 _ l1) v =>
              go (sn :< v) (stepAddF sp sp1) (rec _ (stepLt sp1)) (MkDirectState p1 r1 e1 outerCom l1)
            DErr (MkDirectState _ _ _ Open _) Recoverable _ =>
              pure (DOk sp st0 (sn <>> []))
            DErr (MkDirectState p1 r1 e1 c1 l1) sev es =>
              pure (DErr (MkDirectState p1 r1 e1 (joinCom outerCom c1) l1) sev es)

||| Repeat a consuming parser one or more times.
export
someIO : {0 bound, rem : Nat} ->
         (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
         DirectState lg rem ->
         ({0 r : Nat} -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
         IO (DirectRes True rem lg err (List1 a))
someIO acc le st item =
  case !(item reflexive st) of
    DOk sp1 st1 x =>
      let 0 lt1 = stepLt sp1 in
      case !(manyIO acc (transitive (lteSuccLeft lt1) le) st1
               (\leStep, s' => item (transitive leStep (lteSuccLeft lt1)) s')) of
        DOk sp2 st2 xs => pure (DOk (stepAdd sp1 sp2) st2 (x ::: xs))
        DErr st2 sev es => pure (DErr st2 sev es)
    DErr st1 sev es => pure (DErr st1 sev es)

||| One or more items separated by `sep`.
export
sepBy1IO : {0 bound, rem : Nat} ->
           (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
           DirectState lg rem ->
           ({0 r : Nat} -> DirectState lg r -> IO (DirectRes True r lg err s)) ->
           ({0 r : Nat} -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
           IO (DirectRes True rem lg err (List1 a))
sepBy1IO acc le st sep item =
  case !(item reflexive st) of
    DOk sp1 st1 x =>
      let 0 le1 = stepLte sp1 in
      case !(manyIO acc (transitive le1 le) st1 (\leStep, s' =>
               case !(sep s') of
                 DOk spS s2 _ =>
                   case !(item (transitive (stepLte spS) (transitive leStep le1)) s2) of
                     DOk spI s3 v => pure (DOk (stepAdd spS spI) s3 v)
                     DErr s3 sev es => pure (DErr s3 sev es)
                 DErr s2 sev es => pure (DErr s2 sev es))) of
        DOk sp2 st2 xs => pure (DOk (stepAdd sp1 sp2) st2 (x ::: xs))
        DErr st2 sev es => pure (DErr st2 sev es)
    DErr st1 sev es => pure (DErr st1 sev es)

||| Zero or more items separated by `sep`.
export
sepByIO : {0 bound, rem : Nat} ->
          (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
          DirectState lg rem ->
          ({0 r : Nat} -> DirectState lg r -> IO (DirectRes True r lg err s)) ->
          ({0 r : Nat} -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
          IO (DirectRes False rem lg err (List a))
sepByIO acc le st sep item =
  optWithIO [] st (\s =>
    case !(sepBy1IO acc le s sep item) of
      DOk sp s' xs => pure (DOk sp s' (forget xs))
      DErr s' sev es => pure (DErr s' sev es))

------------------------------------------------------------------------------
-- Top-Level Direct Cursor Runner
------------------------------------------------------------------------------

||| Run a direct-style parser over a `TokenTape` with initial side-log `initLog`.
export
runDirectIO : {0 c : Bool} ->
              TokenTape -> (initLog : lg) ->
              ({0 rem : Nat} -> (0 acc : Accessible LT rem) -> DirectState lg rem -> IO (DirectRes c rem lg err a)) ->
              IO (Either (List1 err) (lg, a))
runDirectIO tape initLog entry =
  let n : Nat = if tape.count > 0 then cast tape.count else Z in
  case !(entry (wellFounded n) (MkDirectState 0 n Refl Open initLog)) of
    DOk _ st' val => pure (Right (dsLog st', val))
    DErr _ _ errs => pure (Left errs)
