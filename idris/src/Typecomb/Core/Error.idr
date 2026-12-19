-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed-sum structured diagnostics for grammar compilation, lexing, parsing,
||| and Lark projection. Zero stringly error kinds inside core types; human
||| rendering lives strictly at the outer formatting boundary.
module Typecomb.Core.Error

import Data.List

%default total

------------------------------------------------------------------------------
-- Closed-Sum Diagnostic Types
------------------------------------------------------------------------------

||| Static grammar validation problems detected during compilation.
public export
data GrammarProblem : (tok : Type) -> (rule : Type) -> Type where
  NullCycle        : (cycleRules : List rule) -> GrammarProblem tok rule
  UnreachableRule  : (ruleId : rule) -> GrammarProblem tok rule
  UnproductiveRule : (ruleId : rule) -> GrammarProblem tok rule
  PrecCycle        : (cycleGroupIds : List Nat) -> GrammarProblem tok rule
  ShadowedToken    : (shadowed : tok) -> (shadower : tok) -> GrammarProblem tok rule
  EmptyTokenRegex  : (tokenId : tok) -> GrammarProblem tok rule
  InvalidBranchRef : (ruleId : rule) -> (branchIdx : Nat) -> GrammarProblem tok rule

||| Lexer failure diagnostics with byte offset, line, and column.
public export
data LexError : Type where
  UnexpectedByte    : (byteOff : Int) -> (line : Int) -> (col : Int) -> (byte : Bits8) -> LexError
  UnclosedDelimiter : (byteOff : Int) -> (line : Int) -> (col : Int) -> LexError

||| Parser failure diagnostics parameterized by the closed token vocabulary.
public export
data ParseError : (tok : Type) -> Type where
  UnexpectedTok  : (byteOff : Int) -> (found : Maybe tok) -> (expected : List tok) -> ParseError tok
  UnexpectedEof  : (byteOff : Int) -> (expected : List tok) -> ParseError tok
  InvalidIndent  : (byteOff : Int) -> (expectedCol : Int) -> (actualCol : Int) -> ParseError tok
  AmbiguousParse : (startByteOff : Int) -> (endByteOff : Int) -> ParseError tok
  CustomDiag     : (byteOff : Int) -> (diagCode : Nat) -> ParseError tok

||| Static Lark serialization / lexical-equivalence certification failures.
public export
data LarkProblem : (tok : Type) -> (rule : Type) -> Type where
  LayoutNotProjected    : LarkProblem tok rule
  LexicalMergeConflict  : (leftTok : tok) -> (rightTok : tok) -> LarkProblem tok rule
  ShadowedConflict      : (shadowed : tok) -> (shadower : tok) -> LarkProblem tok rule
  UnrepresentableSelect : LarkProblem tok rule
  GrammarTooLarge       : (actual : Nat) -> (limit : Nat) -> LarkProblem tok rule

------------------------------------------------------------------------------
-- Exhaustive Structural Equality (zero wildcard holes on closed sums)
------------------------------------------------------------------------------

public export
(Eq tok, Eq rule) => Eq (GrammarProblem tok rule) where
  NullCycle a == other = case other of
    NullCycle b          => a == b
    UnreachableRule _    => False
    UnproductiveRule _   => False
    PrecCycle _          => False
    ShadowedToken _ _    => False
    EmptyTokenRegex _    => False
    InvalidBranchRef _ _ => False
  UnreachableRule a == other = case other of
    UnreachableRule b    => a == b
    NullCycle _          => False
    UnproductiveRule _   => False
    PrecCycle _          => False
    ShadowedToken _ _    => False
    EmptyTokenRegex _    => False
    InvalidBranchRef _ _ => False
  UnproductiveRule a == other = case other of
    UnproductiveRule b   => a == b
    NullCycle _          => False
    UnreachableRule _    => False
    PrecCycle _          => False
    ShadowedToken _ _    => False
    EmptyTokenRegex _    => False
    InvalidBranchRef _ _ => False
  PrecCycle a == other = case other of
    PrecCycle b          => a == b
    NullCycle _          => False
    UnreachableRule _    => False
    UnproductiveRule _   => False
    ShadowedToken _ _    => False
    EmptyTokenRegex _    => False
    InvalidBranchRef _ _ => False
  ShadowedToken a1 a2 == other = case other of
    ShadowedToken b1 b2  => a1 == b1 && a2 == b2
    NullCycle _          => False
    UnreachableRule _    => False
    UnproductiveRule _   => False
    PrecCycle _          => False
    EmptyTokenRegex _    => False
    InvalidBranchRef _ _ => False
  EmptyTokenRegex a == other = case other of
    EmptyTokenRegex b    => a == b
    NullCycle _          => False
    UnreachableRule _    => False
    UnproductiveRule _   => False
    PrecCycle _          => False
    ShadowedToken _ _    => False
    InvalidBranchRef _ _ => False
  InvalidBranchRef r1 n1 == other = case other of
    InvalidBranchRef r2 n2 => r1 == r2 && n1 == n2
    NullCycle _            => False
    UnreachableRule _      => False
    UnproductiveRule _     => False
    PrecCycle _            => False
    ShadowedToken _ _      => False
    EmptyTokenRegex _      => False

public export
Eq LexError where
  UnexpectedByte o1 l1 c1 b1 == other = case other of
    UnexpectedByte o2 l2 c2 b2 => o1 == o2 && l1 == l2 && c1 == c2 && b1 == b2
    UnclosedDelimiter _ _ _    => False
  UnclosedDelimiter o1 l1 c1 == other = case other of
    UnclosedDelimiter o2 l2 c2 => o1 == o2 && l1 == l2 && c1 == c2
    UnexpectedByte _ _ _ _     => False

public export
Eq tok => Eq (ParseError tok) where
  UnexpectedTok o1 f1 e1 == other = case other of
    UnexpectedTok o2 f2 e2 => o1 == o2 && f1 == f2 && e1 == e2
    UnexpectedEof _ _      => False
    InvalidIndent _ _ _    => False
    AmbiguousParse _ _     => False
    CustomDiag _ _         => False
  UnexpectedEof o1 e1 == other = case other of
    UnexpectedEof o2 e2    => o1 == o2 && e1 == e2
    UnexpectedTok _ _ _    => False
    InvalidIndent _ _ _    => False
    AmbiguousParse _ _     => False
    CustomDiag _ _         => False
  InvalidIndent o1 ex1 ac1 == other = case other of
    InvalidIndent o2 ex2 ac2 => o1 == o2 && ex1 == ex2 && ac1 == ac2
    UnexpectedTok _ _ _      => False
    UnexpectedEof _ _        => False
    AmbiguousParse _ _       => False
    CustomDiag _ _           => False
  AmbiguousParse s1 e1 == other = case other of
    AmbiguousParse s2 e2   => s1 == s2 && e1 == e2
    UnexpectedTok _ _ _    => False
    UnexpectedEof _ _      => False
    InvalidIndent _ _ _    => False
    CustomDiag _ _         => False
  CustomDiag o1 c1 == other = case other of
    CustomDiag o2 c2       => o1 == o2 && c1 == c2
    UnexpectedTok _ _ _    => False
    UnexpectedEof _ _      => False
    InvalidIndent _ _ _    => False
    AmbiguousParse _ _     => False

public export
Eq tok => Eq (LarkProblem tok rule) where
  LayoutNotProjected == other = case other of
    LayoutNotProjected       => True
    LexicalMergeConflict _ _ => False
    ShadowedConflict _ _     => False
    UnrepresentableSelect    => False
    GrammarTooLarge _ _      => False
  LexicalMergeConflict a1 a2 == other = case other of
    LexicalMergeConflict b1 b2 => a1 == b1 && a2 == b2
    LayoutNotProjected         => False
    ShadowedConflict _ _       => False
    UnrepresentableSelect      => False
    GrammarTooLarge _ _        => False
  ShadowedConflict a1 a2 == other = case other of
    ShadowedConflict b1 b2     => a1 == b1 && a2 == b2
    LayoutNotProjected         => False
    LexicalMergeConflict _ _   => False
    UnrepresentableSelect      => False
    GrammarTooLarge _ _        => False
  UnrepresentableSelect == other = case other of
    UnrepresentableSelect      => True
    LayoutNotProjected         => False
    LexicalMergeConflict _ _   => False
    ShadowedConflict _ _       => False
    GrammarTooLarge _ _        => False
  GrammarTooLarge a1 l1 == other = case other of
    GrammarTooLarge a2 l2      => a1 == a2 && l1 == l2
    LayoutNotProjected         => False
    LexicalMergeConflict _ _   => False
    ShadowedConflict _ _       => False
    UnrepresentableSelect      => False

------------------------------------------------------------------------------
-- Outer Boundary Renderers & Show Instances
------------------------------------------------------------------------------

joinWith : String -> List String -> String
joinWith _ [] = ""
joinWith _ [x] = x
joinWith sep (x :: xs) = x ++ sep ++ joinWith sep xs

||| Format a `GrammarProblem` for human output at the outer boundary.
export
renderGrammarProblem : (tok -> String) -> (rule -> String) -> GrammarProblem tok rule -> String
renderGrammarProblem _ fmtRule (NullCycle rs) =
  "nullable rule cycle: " ++ joinWith " -> " (map fmtRule rs)
renderGrammarProblem _ fmtRule (UnreachableRule r) =
  "unreachable grammar rule: " ++ fmtRule r
renderGrammarProblem _ fmtRule (UnproductiveRule r) =
  "unproductive grammar rule (empty language): " ++ fmtRule r
renderGrammarProblem _ _ (PrecCycle gs) =
  "precedence DAG cycle over group indices: " ++ joinWith " -> " (map show gs)
renderGrammarProblem fmtTok _ (ShadowedToken a b) =
  "token " ++ fmtTok a ++ " is shadowed by higher-priority token " ++ fmtTok b
renderGrammarProblem fmtTok _ (EmptyTokenRegex t) =
  "token " ++ fmtTok t ++ " accepts the empty string"
renderGrammarProblem _ fmtRule (InvalidBranchRef r idx) =
  "invalid branch index " ++ show idx ++ " in rule " ++ fmtRule r

||| Format a `LexError` for human output at the outer boundary.
export
renderLexError : LexError -> String
renderLexError (UnexpectedByte off line col b) =
  "unexpected byte 0x" ++ show (cast {to = Nat} b)
    ++ " at byte " ++ show off ++ " (" ++ show line ++ ":" ++ show col ++ ")"
renderLexError (UnclosedDelimiter off line col) =
  "unclosed delimiter starting at byte " ++ show off
    ++ " (" ++ show line ++ ":" ++ show col ++ ")"

||| Format a `ParseError` for human output at the outer boundary.
export
renderParseError : (tok -> String) -> ParseError tok -> String
renderParseError fmtTok (UnexpectedTok off found expected) =
  let foundStr = case found of
        Nothing => "unknown token"
        Just t  => fmtTok t
      expStr = case expected of
        [] => "nothing"
        xs => joinWith ", " (map fmtTok xs)
  in "unexpected " ++ foundStr ++ " at byte " ++ show off ++ "; expected: " ++ expStr
renderParseError fmtTok (UnexpectedEof off expected) =
  let expStr = case expected of
        [] => "nothing"
        xs => joinWith ", " (map fmtTok xs)
  in "unexpected end of input at byte " ++ show off ++ "; expected: " ++ expStr
renderParseError _ (InvalidIndent off expCol actCol) =
  "invalid indentation at byte " ++ show off
    ++ ": expected column " ++ show expCol ++ ", got " ++ show actCol
renderParseError _ (AmbiguousParse s e) =
  "ambiguous parse over byte range " ++ show s ++ ".." ++ show e
renderParseError _ (CustomDiag off code) =
  "parse diagnostic #" ++ show code ++ " at byte " ++ show off

||| Format a `LarkProblem` for human output at the outer boundary.
export
renderLarkProblem : (tok -> String) -> (rule -> String) -> LarkProblem tok rule -> String
renderLarkProblem _ _ LayoutNotProjected =
  "layout-sensitive grammar cannot be projected to context-free Lark"
renderLarkProblem fmtTok _ (LexicalMergeConflict a b) =
  "lexical merge conflict when concatenating " ++ fmtTok a ++ " and " ++ fmtTok b
renderLarkProblem fmtTok _ (ShadowedConflict a b) =
  "Lark lexical priority conflict: " ++ fmtTok a ++ " shadowed by " ++ fmtTok b
renderLarkProblem _ _ UnrepresentableSelect =
  "data-dependent Select branch cannot be projected to context-free Lark"
renderLarkProblem _ _ (GrammarTooLarge actual limit) =
  "emitted Lark grammar size (" ++ show actual ++ " bytes) exceeds maxBytes limit (" ++ show limit ++ " bytes)"

public export
(Show tok, Show rule) => Show (GrammarProblem tok rule) where
  show = renderGrammarProblem show show

public export
Show LexError where
  show = renderLexError

public export
Show tok => Show (ParseError tok) where
  show = renderParseError show

public export
(Show tok, Show rule) => Show (LarkProblem tok rule) where
  show = renderLarkProblem show show
