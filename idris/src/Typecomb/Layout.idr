-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General-purpose offside-rule / indentation-sensitive layout combinators
||| over `Typecomb.Core.Cursor.TokenTape` and `Typecomb.Direct`.
|||
||| Parameterized by `LayoutConfig err` (open brace, close brace, semicolon,
||| terminator predicate, and error constructors) with zero language-specific
||| coupling.
module Typecomb.Layout

import public Typecomb.Core.Cursor
import public Typecomb.Direct

%default total

------------------------------------------------------------------------------
-- Layout Types & Language-Parameterized Configuration
------------------------------------------------------------------------------

public export
IndentInfo : Type
IndentInfo = Int

public export
initIndent : IndentInfo
initIndent = 0

public export
data ValidIndent
  = AnyIndent
  | AtPos Int
  | AfterPos Int
  | EndOfBlock

||| Language-specific delimiter tags and error callbacks for layout blocks.
public export
record LayoutConfig (err : Type) where
  constructor MkLayoutConfig
  lBraceTag       : Bits8
  rBraceTag       : Bits8
  semiTag         : Bits8
  isTermTag       : Bits8 -> Bool
  errEof          : err
  errExpectedEoi  : Int -> IO err
  errEndOfBlock   : Int -> IO err
  errInvalidInd   : Int -> IO err
  errNotEndBlock  : Int -> IO err
  errExpectRBrace : Int -> IO err
  errNeedNonEmpty : Int -> IO err

------------------------------------------------------------------------------
-- O(1) Lookahead & Block Termination Checks
------------------------------------------------------------------------------

export %inline
isAtEndIO : LayoutConfig err -> Int -> TokenTape -> Int -> IO Bool
isAtEndIO cfg indent tape pos = do
  t <- tapeTagIO tape pos
  if cfg.isTermTag t
    then pure True
    else do
      col <- tapeStartColIO tape pos
      pure (col <= indent)

export %inline
isAtEndIndentIO : Int -> TokenTape -> Int -> IO Bool
isAtEndIndentIO indent tape pos = do
  t <- tapeTagIO tape pos
  if t == TOK_END_INPUT
    then pure True
    else do
      col <- tapeStartColIO tape pos
      pure (col <= indent)

export %inline
checkEOIIO : LayoutConfig err -> TokenTape -> DirectState lg rem -> IO (DirectCheck rem lg err)
checkEOIIO cfg tape st = do
  let pos = dsPos st
  t <- tapeTagIO tape pos
  if t == TOK_END_INPUT
    then pure (DCOk st)
    else do
      e <- cfg.errExpectedEoi pos
      pure (DCErr st Recoverable (e ::: []))

export %inline
checkAtEndIO : LayoutConfig err -> Int -> TokenTape -> DirectState lg rem -> IO (DirectCheck rem lg err)
checkAtEndIO cfg indent tape st = do
  let pos = dsPos st
  ok <- isAtEndIO cfg indent tape pos
  if ok
    then pure (DCOk st)
    else do
      e <- cfg.errNotEndBlock pos
      pure (DCErr st Recoverable (e ::: []))

export %inline
checkAtEndIndentIO : LayoutConfig err -> Int -> TokenTape -> DirectState lg rem -> IO (DirectCheck rem lg err)
checkAtEndIndentIO cfg indent tape st = do
  let pos = dsPos st
  ok <- isAtEndIndentIO indent tape pos
  if ok
    then pure (DCOk st)
    else do
      e <- cfg.errNotEndBlock pos
      pure (DCErr st Recoverable (e ::: []))

------------------------------------------------------------------------------
-- Offside-Rule Block Combinators
------------------------------------------------------------------------------

isValidIndent : ValidIndent -> Int -> Bool
isValidIndent AnyIndent    _ = True
isValidIndent (AtPos x)    c = c == x
isValidIndent (AfterPos x) c = c >= x
isValidIndent EndOfBlock   _ = False

afterSemi : ValidIndent -> ValidIndent
afterSemi AnyIndent    = AnyIndent
afterSemi (AtPos c)    = AfterPos c
afterSemi (AfterPos c) = AfterPos c
afterSemi EndOfBlock   = EndOfBlock

afterDedent : ValidIndent -> Int -> Int -> ValidIndent
afterDedent AnyIndent    laststart col = if col <= laststart then AnyIndent else EndOfBlock
afterDedent (AfterPos c) laststart col = if col <= laststart then AtPos c   else EndOfBlock
afterDedent (AtPos c)    laststart col = if col <= laststart then AtPos c   else EndOfBlock
afterDedent EndOfBlock   _         _   = EndOfBlock

parseTerminatorIO : LayoutConfig err -> ValidIndent -> Int -> TokenTape ->
                    DirectState lg rem -> IO (DirectRes False rem lg err ValidIndent)
parseTerminatorIO cfg valid laststart tape st = do
  let pos = dsPos st
  t <- tapeTagIO tape pos
  if t == TOK_END_INPUT then pure (DOk StepSame st EndOfBlock)
    else if t == cfg.semiTag then
      case stepTok cfg.errEof st of
        DOk sp st1 _ => pure (DOk (stepWeaken sp) st1 (afterSemi valid))
        DErr st1 sev es => pure (DErr st1 sev es)
    else do
      col <- tapeStartColIO tape pos
      pure (DOk StepSame st (afterDedent valid laststart col))

parseBlockEntryIO : LayoutConfig err -> ValidIndent -> TokenTape ->
                    DirectState lg rem ->
                    (IndentInfo -> DirectState lg rem -> IO (DirectRes True rem lg err a)) ->
                    IO (DirectRes True rem lg err (a, ValidIndent))
parseBlockEntryIO cfg valid tape st rule = do
  let pos = dsPos st
  col <- tapeStartColIO tape pos
  if not (isValidIndent valid col) then do
    e <- case valid of
           EndOfBlock => cfg.errEndOfBlock pos
           _          => cfg.errInvalidInd pos
    pure (failWith e st)
    else
      case !(rule col st) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk sp1 st2 v =>
          case !(parseTerminatorIO cfg valid col tape st2) of
            DOk sp2 st3 valid' => pure (DOk (stepAdd sp1 sp2) st3 (v, valid'))
            DErr st3 sev es => pure (DErr st3 sev es)

||| Tail-recursive block entry loop handling both brace-delimited (`{ a; b }`)
||| and indentation-aligned offside-rule blocks.
export
parseBlockEntriesIO : {0 bound, rem : Nat} -> LayoutConfig err -> ValidIndent -> TokenTape ->
                      (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                      DirectState lg rem ->
                      ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
                      IO (DirectRes False rem lg err (List a))
parseBlockEntriesIO cfg initValid tape acc le st rule = go [<] initValid StepSame (stepAccLe acc le) st
  where
    go : {0 cur : Nat} -> SnocList a -> ValidIndent -> (0 sp : Step False cur rem) ->
         (0 _ : Accessible LT cur) -> DirectState lg cur -> IO (DirectRes False rem lg err (List a))
    go sn valid sp (Access rec) s = do
      let pos = dsPos s
      t <- tapeTagIO tape pos
      if t == TOK_END_INPUT then pure (DOk sp s (sn <>> []))
        else case valid of
        EndOfBlock => pure (DOk sp s (sn <>> []))
        _ =>
          case !(tryOpenIO s (\s1 => parseBlockEntryIO cfg valid tape s1 (\ind, s' => rule ind (stepLte sp) s'))) of
            SpecOk sp1 s2 (v, valid') =>
              go (sn :< v) valid' (stepAddF sp sp1) (rec _ (stepLt sp1)) s2
            SpecMiss sRest =>
              pure (DOk sp sRest (sn <>> []))
            SpecErr s2 sev es =>
              pure (DErr s2 sev es)

export
parseBlockIO : {0 bound, rem : Nat} -> LayoutConfig err -> TokenTape ->
               (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
               DirectState lg rem ->
               ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
               IO (DirectRes False rem lg err (List a))
parseBlockIO cfg tape acc le st item = do
  let pos = dsPos st
  t <- tapeTagIO tape pos
  if t == cfg.lBraceTag then
    case stepTok cfg.errEof st of
      DOk sp1 st1 _ =>
        let 0 le1 = stepLte sp1 in
        case !(parseBlockEntriesIO cfg AnyIndent tape acc (transitive le1 le) (dsCommit st1)
                 (\ind, leStep, s' => item ind (transitive leStep le1) s')) of
          DOk sp2 st2 ps =>
            case !(expectTagIO tape cfg.rBraceTag cfg.errExpectRBrace st2) of
              DOk sp3 st3 _ =>
                pure (DOk (stepWeaken (stepAdd (stepAdd sp1 sp2) sp3)) st3 ps)
              DErr st3 sev es => pure (DErr st3 sev es)
          DErr st2 sev es => pure (DErr st2 sev es)
      DErr st1 sev es => pure (DErr st1 sev es)
    else do
      col <- tapeStartColIO tape pos
      parseBlockEntriesIO cfg (AtPos col) tape acc le st item

export
parseBlockAfterIO : {0 bound, rem : Nat} -> LayoutConfig err -> Int -> TokenTape ->
                    (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                    DirectState lg rem ->
                    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
                    IO (DirectRes False rem lg err (List a))
parseBlockAfterIO cfg mincol tape acc le st item = do
  let pos = dsPos st
  t <- tapeTagIO tape pos
  if t == cfg.lBraceTag then
    parseBlockIO cfg tape acc le st item
    else do
      col <- tapeStartColIO tape pos
      if col <= mincol then pure (DOk StepSame st [])
        else parseBlockEntriesIO cfg (AtPos col) tape acc le st item

export
parseNonEmptyBlockIO : {0 bound, rem : Nat} -> LayoutConfig err -> TokenTape ->
                       (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                       DirectState lg rem ->
                       ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
                       IO (DirectRes True rem lg err (List1 a))
parseNonEmptyBlockIO cfg tape acc le st item = do
  let pos = dsPos st
  t <- tapeTagIO tape pos
  if t == cfg.lBraceTag then
    case stepTok cfg.errEof st of
      DOk sp1 st1 _ =>
        let 0 le1 = stepLte sp1 in
        case !(parseBlockEntryIO cfg AnyIndent tape (dsCommit st1) (\ind, s' => item ind le1 s')) of
          DOk sp2 st2 (x, v') =>
            let 0 sp12 = stepAdd sp1 sp2
                0 le12 = stepLte sp12
            in case !(parseBlockEntriesIO cfg v' tape acc (transitive le12 le) st2
                        (\ind, leStep, s' => item ind (transitive leStep le12) s')) of
                 DOk sp3 st3 xs =>
                   case !(expectTagIO tape cfg.rBraceTag cfg.errExpectRBrace st3) of
                     DOk sp4 st4 _ =>
                       pure (DOk (stepAdd (stepAdd sp12 sp3) sp4) st4 (x ::: xs))
                     DErr st4 sev es => pure (DErr st4 sev es)
                 DErr st3 sev es => pure (DErr st3 sev es)
          DErr st2 sev es => pure (DErr st2 sev es)
      DErr st1 sev es => pure (DErr st1 sev es)
    else do
      col <- tapeStartColIO tape pos
      case !(parseBlockEntryIO cfg (AtPos col) tape st (\ind, s' => item ind reflexive s')) of
        DOk sp1 st1 (x, v') =>
          let 0 le1 = stepLte sp1 in
          case !(parseBlockEntriesIO cfg v' tape acc (transitive le1 le) st1
                   (\ind, leStep, s' => item ind (transitive leStep le1) s')) of
            DOk sp2 st2 xs => pure (DOk (stepAdd sp1 sp2) st2 (x ::: xs))
            DErr st2 sev es => pure (DErr st2 sev es)
        DErr st1 sev es => pure (DErr st1 sev es)

export
parseNonEmptyBlockAfterIO : {0 bound, rem : Nat} -> LayoutConfig err -> Int -> TokenTape ->
                            (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                            DirectState lg rem ->
                            ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
                            IO (DirectRes True rem lg err (List1 a))
parseNonEmptyBlockAfterIO cfg mincol tape acc le st item = do
  let pos = dsPos st
  t <- tapeTagIO tape pos
  if t == cfg.lBraceTag then
    parseNonEmptyBlockIO cfg tape acc le st item
    else do
      col <- tapeStartColIO tape pos
      if col <= mincol then do
        e <- cfg.errNeedNonEmpty pos
        pure (fatalWith e st)
        else
          case !(parseBlockEntryIO cfg (AtPos col) tape st (\ind, s' => item ind reflexive s')) of
            DOk sp1 st1 (x, v') =>
              let 0 le1 = stepLte sp1 in
              case !(parseBlockEntriesIO cfg v' tape acc (transitive le1 le) st1
                       (\ind, leStep, s' => item ind (transitive leStep le1) s')) of
                DOk sp2 st2 xs => pure (DOk (stepAdd sp1 sp2) st2 (x ::: xs))
                DErr st2 sev es => pure (DErr st2 sev es)
            DErr st1 sev es => pure (DErr st1 sev es)

export
parseBlockWithOptHeaderAfterIO :
    {0 bound, rem : Nat} -> LayoutConfig err -> Int -> TokenTape ->
    (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
    DirectState lg rem ->
    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err hd)) ->
    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> DirectState lg r -> IO (DirectRes True r lg err a)) ->
    IO (DirectRes False rem lg err (Maybe hd, List a))
parseBlockWithOptHeaderAfterIO cfg mincol tape acc le st header item = do
  let pos = dsPos st
  t <- tapeTagIO tape pos
  if t == cfg.lBraceTag then
    case stepTok cfg.errEof st of
      DOk sp1 st1 _ =>
        let 0 le1 = stepLte sp1 in
        case !(optMaybeIO (dsCommit st1) (\s => parseBlockEntryIO cfg AnyIndent tape s (\ind, s' => header ind le1 s'))) of
          DOk sp2 st2 mhd =>
            let 0 sp12 = stepAdd sp1 sp2
                0 le12 = stepLte sp12
                nextV = maybe AnyIndent snd mhd
            in case !(parseBlockEntriesIO cfg nextV tape acc (transitive le12 le) st2
                        (\ind, leStep, s' => item ind (transitive leStep le12) s')) of
                 DOk sp3 st3 ps =>
                   case !(expectTagIO tape cfg.rBraceTag cfg.errExpectRBrace st3) of
                     DOk sp4 st4 _ =>
                       pure (DOk (stepWeaken (stepAdd (stepAdd sp12 sp3) sp4)) st4 (map fst mhd, ps))
                     DErr st4 sev es => pure (DErr st4 sev es)
                 DErr st3 sev es => pure (DErr st3 sev es)
          DErr st2 sev es => pure (DErr st2 sev es)
      DErr st1 sev es => pure (DErr st1 sev es)
    else do
      col <- tapeStartColIO tape pos
      if col <= mincol then pure (DOk StepSame st (Nothing, []))
        else
          case !(optMaybeIO st (\s => parseBlockEntryIO cfg (AtPos col) tape s (\ind, s' => header ind reflexive s'))) of
            DOk sp1 st1 mhd =>
              let 0 le1 = stepLte sp1 in
              case !(parseBlockEntriesIO cfg (AtPos col) tape acc (transitive le1 le) st1
                       (\ind, leStep, s' => item ind (transitive leStep le1) s')) of
                DOk sp2 st2 ps => pure (DOk (stepAdd sp1 sp2) st2 (map fst mhd, ps))
                DErr st2 sev es => pure (DErr st2 sev es)
            DErr st1 sev es => pure (DErr st1 sev es)
