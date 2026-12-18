-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed total grammar AST (`Syn`) combining Danielsson (ICFP 2010)
||| type-level productivity enforcement, Willis/Wu/Pickering (PLDI 2020)
||| selective combinators (`Select`), zero-allocation `FoldMany`, scoped
||| layout/control operators, partial-order precedence rules (`PrecBody`),
||| and `GrammarSpec`.
module Typecomb.Core.Syn

import Data.List
import public Data.List1
import Data.SnocList
import Data.String
import public Decidable.Equality
import public Typecomb.Core.BitMask
import public Typecomb.Core.Cursor
import public Typecomb.Core.Finite
import public Typecomb.Core.Prec

%default total

------------------------------------------------------------------------------
-- Grammar Configuration & Zero-Allocation Token Slice View
------------------------------------------------------------------------------

||| Closed static configuration of a typed grammar: finite token vocabulary,
||| token roles (`Parse` vs `Skip`), finite rule vocabulary, and per-rule
||| result types and declared nullability flags.
public export
record GrammarCfg where
  constructor MkGrammarCfg
  0 tok    : Type
  tokFin   : Finite tok
  tokRole  : tok -> TokRole
  0 rule   : Type
  ruleFin  : Finite rule
  0 ruleTy : rule -> Type
  ruleNull : rule -> Bool

||| Ergonomic constructor for `GrammarCfg` resolving `Finite` instances via auto-search.
public export
mkGrammarCfg : (0 tok : Type) -> Finite tok => (tokRole : tok -> TokRole) ->
               (0 rule : Type) -> Finite rule => (0 ruleTy : rule -> Type) ->
               (ruleNull : rule -> Bool) -> GrammarCfg
mkGrammarCfg tok @{tf} role rule @{rf} rTy rNull =
  MkGrammarCfg tok tf role rule rf rTy rNull

||| Number of token kinds in `cfg`.
public export
cfgTokCard : GrammarCfg -> Nat
cfgTokCard cfg = card @{cfg.tokFin}

||| Number of nonterminal rules in `cfg`.
public export
cfgRuleCard : GrammarCfg -> Nat
cfgRuleCard cfg = card @{cfg.ruleFin}

||| Pure token slice handed to `Syn` semantic actions.
||| Carries the exact byte span, 32-bit lexer aux payload, and UTF-8 token text
||| (empty `""` for discarded punctuation/keywords when elided by the engine),
||| so semantic actions remain 100% pure across native `IO` and Wasm64 `--library`.
public export
record TokSlice where
  constructor MkTokSlice
  span : ByteSpan
  aux  : Bits32
  text : String

||| Token's UTF-8 text.
public export
tokText : TokSlice -> String
tokText s = s.text

||| Pure direct decimal `Int64` decode of `tokText s` (zero `IO`, zero `List Char`).
export
tokInt64 : TokSlice -> Int64
tokInt64 s = strParseInt64 s.text 0 (strLength s.text)

||| Pure direct decimal `Integer` decode of `tokText s` (zero `IO`, zero `List Char`).
export
tokInteger : TokSlice -> Integer
tokInteger s = strParseInteger s.text 0 (strLength s.text)

||| Exact byte span of a `TokSlice`.
public export
tokSpan : TokSlice -> ByteSpan
tokSpan s = s.span

||| Byte length of a `TokSlice`.
public export
tokByteLen : TokSlice -> Int
tokByteLen s = spanLen s.span

------------------------------------------------------------------------------
-- Scoped Layout & Control Operators (Closed Sums, Zero Stringly Typing)
------------------------------------------------------------------------------

||| Offside/indentation layout primitives (3-instruction layout machine).
public export
data LayoutOp
  = Block
  | BlockAfter
  | NonEmptyBlock
  | NonEmptyBlockAfter
  | CheckAtEnd
  | CheckContinue
  | MustContinue

public export
Eq LayoutOp where
  Block == other = case other of
    Block              => True
    BlockAfter         => False
    NonEmptyBlock      => False
    NonEmptyBlockAfter => False
    CheckAtEnd         => False
    CheckContinue      => False
    MustContinue       => False
  BlockAfter == other = case other of
    BlockAfter         => True
    Block              => False
    NonEmptyBlock      => False
    NonEmptyBlockAfter => False
    CheckAtEnd         => False
    CheckContinue      => False
    MustContinue       => False
  NonEmptyBlock == other = case other of
    NonEmptyBlock      => True
    Block              => False
    BlockAfter         => False
    NonEmptyBlockAfter => False
    CheckAtEnd         => False
    CheckContinue      => False
    MustContinue       => False
  NonEmptyBlockAfter == other = case other of
    NonEmptyBlockAfter => True
    Block              => False
    BlockAfter         => False
    NonEmptyBlock      => False
    CheckAtEnd         => False
    CheckContinue      => False
    MustContinue       => False
  CheckAtEnd == other = case other of
    CheckAtEnd         => True
    Block              => False
    BlockAfter         => False
    NonEmptyBlock      => False
    NonEmptyBlockAfter => False
    CheckContinue      => False
    MustContinue       => False
  CheckContinue == other = case other of
    CheckContinue      => True
    Block              => False
    BlockAfter         => False
    NonEmptyBlock      => False
    NonEmptyBlockAfter => False
    CheckAtEnd         => False
    MustContinue       => False
  MustContinue == other = case other of
    MustContinue       => True
    Block              => False
    BlockAfter         => False
    NonEmptyBlock      => False
    NonEmptyBlockAfter => False
    CheckAtEnd         => False
    CheckContinue      => False

public export
DecEq LayoutOp where
  decEq Block              Block              = Yes Refl
  decEq BlockAfter         BlockAfter         = Yes Refl
  decEq NonEmptyBlock      NonEmptyBlock      = Yes Refl
  decEq NonEmptyBlockAfter NonEmptyBlockAfter = Yes Refl
  decEq CheckAtEnd         CheckAtEnd         = Yes Refl
  decEq CheckContinue      CheckContinue      = Yes Refl
  decEq MustContinue       MustContinue       = Yes Refl
  decEq Block              BlockAfter         = No (\case Refl impossible)
  decEq Block              NonEmptyBlock      = No (\case Refl impossible)
  decEq Block              NonEmptyBlockAfter = No (\case Refl impossible)
  decEq Block              CheckAtEnd         = No (\case Refl impossible)
  decEq Block              CheckContinue      = No (\case Refl impossible)
  decEq Block              MustContinue       = No (\case Refl impossible)
  decEq BlockAfter         Block              = No (\case Refl impossible)
  decEq BlockAfter         NonEmptyBlock      = No (\case Refl impossible)
  decEq BlockAfter         NonEmptyBlockAfter = No (\case Refl impossible)
  decEq BlockAfter         CheckAtEnd         = No (\case Refl impossible)
  decEq BlockAfter         CheckContinue      = No (\case Refl impossible)
  decEq BlockAfter         MustContinue       = No (\case Refl impossible)
  decEq NonEmptyBlock      Block              = No (\case Refl impossible)
  decEq NonEmptyBlock      BlockAfter         = No (\case Refl impossible)
  decEq NonEmptyBlock      NonEmptyBlockAfter = No (\case Refl impossible)
  decEq NonEmptyBlock      CheckAtEnd         = No (\case Refl impossible)
  decEq NonEmptyBlock      CheckContinue      = No (\case Refl impossible)
  decEq NonEmptyBlock      MustContinue       = No (\case Refl impossible)
  decEq NonEmptyBlockAfter Block              = No (\case Refl impossible)
  decEq NonEmptyBlockAfter BlockAfter         = No (\case Refl impossible)
  decEq NonEmptyBlockAfter NonEmptyBlock      = No (\case Refl impossible)
  decEq NonEmptyBlockAfter CheckAtEnd         = No (\case Refl impossible)
  decEq NonEmptyBlockAfter CheckContinue      = No (\case Refl impossible)
  decEq NonEmptyBlockAfter MustContinue       = No (\case Refl impossible)
  decEq CheckAtEnd         Block              = No (\case Refl impossible)
  decEq CheckAtEnd         BlockAfter         = No (\case Refl impossible)
  decEq CheckAtEnd         NonEmptyBlock      = No (\case Refl impossible)
  decEq CheckAtEnd         NonEmptyBlockAfter = No (\case Refl impossible)
  decEq CheckAtEnd         CheckContinue      = No (\case Refl impossible)
  decEq CheckAtEnd         MustContinue       = No (\case Refl impossible)
  decEq CheckContinue      Block              = No (\case Refl impossible)
  decEq CheckContinue      BlockAfter         = No (\case Refl impossible)
  decEq CheckContinue      NonEmptyBlock      = No (\case Refl impossible)
  decEq CheckContinue      NonEmptyBlockAfter = No (\case Refl impossible)
  decEq CheckContinue      CheckAtEnd         = No (\case Refl impossible)
  decEq CheckContinue      MustContinue       = No (\case Refl impossible)
  decEq MustContinue       Block              = No (\case Refl impossible)
  decEq MustContinue       BlockAfter         = No (\case Refl impossible)
  decEq MustContinue       NonEmptyBlock      = No (\case Refl impossible)
  decEq MustContinue       NonEmptyBlockAfter = No (\case Refl impossible)
  decEq MustContinue       CheckAtEnd         = No (\case Refl impossible)
  decEq MustContinue       CheckContinue      = No (\case Refl impossible)

public export
Show LayoutOp where
  show Block              = "Block"
  show BlockAfter         = "BlockAfter"
  show NonEmptyBlock      = "NonEmptyBlock"
  show NonEmptyBlockAfter = "NonEmptyBlockAfter"
  show CheckAtEnd         = "CheckAtEnd"
  show CheckContinue      = "CheckContinue"
  show MustContinue       = "MustContinue"

public export
Finite LayoutOp where
  card = 7
  toFin Block              = FZ
  toFin BlockAfter         = FS FZ
  toFin NonEmptyBlock      = FS (FS FZ)
  toFin NonEmptyBlockAfter = FS (FS (FS FZ))
  toFin CheckAtEnd         = FS (FS (FS (FS FZ)))
  toFin CheckContinue      = FS (FS (FS (FS (FS FZ))))
  toFin MustContinue       = FS (FS (FS (FS (FS (FS FZ)))))
  fromFin FZ = Block
  fromFin (FS FZ) = BlockAfter
  fromFin (FS (FS FZ)) = NonEmptyBlock
  fromFin (FS (FS (FS FZ))) = NonEmptyBlockAfter
  fromFin (FS (FS (FS (FS FZ)))) = CheckAtEnd
  fromFin (FS (FS (FS (FS (FS FZ))))) = CheckContinue
  fromFin (FS (FS (FS (FS (FS (FS FZ)))))) = MustContinue
  toFrom FZ = Refl
  toFrom (FS FZ) = Refl
  toFrom (FS (FS FZ)) = Refl
  toFrom (FS (FS (FS FZ))) = Refl
  toFrom (FS (FS (FS (FS FZ)))) = Refl
  toFrom (FS (FS (FS (FS (FS FZ))))) = Refl
  toFrom (FS (FS (FS (FS (FS (FS FZ)))))) = Refl
  fromTo Block              = Refl
  fromTo BlockAfter         = Refl
  fromTo NonEmptyBlock      = Refl
  fromTo NonEmptyBlockAfter = Refl
  fromTo CheckAtEnd         = Refl
  fromTo CheckContinue      = Refl
  fromTo MustContinue       = Refl

||| Scoped parser control/annotation operations (all closed/indexed, zero `String`).
public export
data ControlOp
  = Commit
  | Layout LayoutOp
  | WithFlag Nat Bool
  | Label Nat
  | Hide
  | EmitSide Nat

public export
Eq ControlOp where
  Commit == other = case other of
    Commit       => True
    Layout _     => False
    WithFlag _ _ => False
    Label _      => False
    Hide         => False
    EmitSide _   => False
  Layout a == other = case other of
    Layout b     => a == b
    Commit       => False
    WithFlag _ _ => False
    Label _      => False
    Hide         => False
    EmitSide _   => False
  WithFlag i1 v1 == other = case other of
    WithFlag i2 v2 => i1 == i2 && v1 == v2
    Commit         => False
    Layout _       => False
    Label _        => False
    Hide           => False
    EmitSide _     => False
  Label a == other = case other of
    Label b      => a == b
    Commit       => False
    Layout _     => False
    WithFlag _ _ => False
    Hide         => False
    EmitSide _   => False
  Hide == other = case other of
    Hide         => True
    Commit       => False
    Layout _     => False
    WithFlag _ _ => False
    Label _      => False
    EmitSide _   => False
  EmitSide a == other = case other of
    EmitSide b   => a == b
    Commit       => False
    Layout _     => False
    WithFlag _ _ => False
    Label _      => False
    Hide         => False

public export
Show ControlOp where
  show Commit         = "Commit"
  show (Layout op)    = "Layout(" ++ show op ++ ")"
  show (WithFlag f v) = "WithFlag(" ++ show f ++ ", " ++ show v ++ ")"
  show (Label lid)    = "Label(" ++ show lid ++ ")"
  show Hide           = "Hide"
  show (EmitSide sid) = "EmitSide(" ++ show sid ++ ")"

------------------------------------------------------------------------------
-- Core Grammar AST (12 Constructors, Danielsson Productivity Indexed)
------------------------------------------------------------------------------

||| Typed grammar combinator AST indexed by:
||| - `cfg`: closed token/rule configuration
||| - `nullable`: static nullability upper bound (`False` = strictly consumes >= 1 token)
||| - `a`: semantic result type
public export
data Syn : (cfg : GrammarCfg) -> (nullable : Bool) -> (a : Type) -> Type where
  Fail     : Syn cfg False a
  Pure     : (val : a) -> Syn cfg True a
  Tok      : (t : cfg.tok) -> Syn cfg False TokSlice
  Map      : {n : Bool} -> (f : a -> b) -> Syn cfg n a -> Syn cfg n b
  Seq      : {n1, n2 : Bool} -> Syn cfg n1 a -> Syn cfg n2 b -> Syn cfg (n1 && n2) (a, b)
  Alt      : {n1, n2 : Bool} -> Syn cfg n1 a -> Syn cfg n2 a -> Syn cfg (n1 || n2) a
  Select   : {n1, n2 : Bool} -> {0 u, f, a, b : Type} ->
             (split : u -> Either a b) -> (apply : f -> a -> b) ->
             Syn cfg n1 u -> Syn cfg n2 f -> Syn cfg n1 b
  Ref      : (r : cfg.rule) -> Syn cfg (cfg.ruleNull r) (cfg.ruleTy r)
  Guard    : {n1, n2 : Bool} -> {0 u : Type} -> (positive : Bool) ->
             (lookahead : Syn cfg n1 u) -> (body : Syn cfg n2 a) -> Syn cfg n2 a
  FoldMany : {0 el : Type} -> (init : b) -> (step : b -> el -> b) ->
             (body : Syn cfg False el) -> Syn cfg True b
  Spanned  : {n : Bool} -> Syn cfg n a -> Syn cfg n (Spanned a)
  Control  : {n : Bool} -> ControlOp -> Syn cfg n a -> Syn cfg n a

||| O(1) static nullability query on any `Syn` term.
public export
synNull : {n : Bool} -> Syn cfg n a -> Bool
synNull {n} _ = n

------------------------------------------------------------------------------
-- Smart Constructors & Derived Combinators (Danielsson Productivity Checked)
------------------------------------------------------------------------------

||| Failing parser (empty language, non-nullable).
public export
fail : Syn cfg False a
fail = Fail

||| Succeed without consuming input.
public export
succeed : a -> Syn cfg True a
succeed = Pure

||| Match a non-skipped token `t`, statically rejecting `Skip` tokens.
public export
tok : {cfg : GrammarCfg} -> (t : cfg.tok) ->
      {auto 0 isParse : cfg.tokRole t = Parse} -> Syn cfg False TokSlice
tok t = Tok t

||| Reference a grammar nonterminal `r`.
public export
ref : {cfg : GrammarCfg} -> (r : cfg.rule) -> Syn cfg (cfg.ruleNull r) (cfg.ruleTy r)
ref = Ref

export infixr 4 <$>
export infixr 4 <$
export infixl 3 <*>
export infixl 3 *>
export infixl 3 <*
export infixr 2 <|>

||| Map a pure semantic action over a parser result.
public export
(<$>) : {n : Bool} -> (a -> b) -> Syn cfg n a -> Syn cfg n b
(<$>) = Map

||| Replace the parsed result with a constant value.
public export
(<$) : {n : Bool} -> b -> Syn cfg n a -> Syn cfg n b
x <$ p = Map (const x) p

||| Applicative sequence applying left function to right value.
public export
(<*>) : {n1, n2 : Bool} -> Syn cfg n1 (a -> b) -> Syn cfg n2 a -> Syn cfg (n1 && n2) b
pf <*> pa = Map (\(f, x) => f x) (Seq pf pa)

||| Sequence keeping only the right result.
public export
(*>) : {n1, n2 : Bool} -> Syn cfg n1 a -> Syn cfg n2 b -> Syn cfg (n1 && n2) b
pa *> pb = Map snd (Seq pa pb)

||| Sequence keeping only the left result.
public export
(<*) : {n1, n2 : Bool} -> Syn cfg n1 a -> Syn cfg n2 b -> Syn cfg (n1 && n2) a
pa <* pb = Map fst (Seq pa pb)

||| Ordered/general choice between two parsers.
public export
(<|>) : {n1, n2 : Bool} -> Syn cfg n1 a -> Syn cfg n2 a -> Syn cfg (n1 || n2) a
(<|>) = Alt

||| Selective branch: run `p`; on `Right b` skip `q`, on `Left a` run `q` and apply.
public export
select : {n1, n2 : Bool} -> Syn cfg n1 (Either a b) -> Syn cfg n2 (a -> b) -> Syn cfg n1 b
select = Select id id

||| Zero-allocation left-folding repetition of a strictly non-nullable body.
public export
foldMany : b -> (b -> a -> b) -> Syn cfg False a -> Syn cfg True b
foldMany = FoldMany

||| Zero or more repetitions of a strictly non-nullable body (`many (opt x)` is a type error!).
public export
many : Syn cfg False a -> Syn cfg True (List a)
many p = Map (<>> []) (FoldMany [<] (:<) p)

||| One or more repetitions of a strictly non-nullable body.
public export
some : Syn cfg False a -> Syn cfg False (List1 a)
some p = Map (\(x, xs) => x ::: xs) (Seq p (many p))

||| Optional match of a strictly non-nullable body (`opt (opt x)` is a type error!).
public export
opt : Syn cfg False a -> Syn cfg True (Maybe a)
opt p = Alt (Map Just p) (Pure Nothing)

||| One or more `item`s separated by `sep` (compile-time error if `item` is nullable).
public export
sepBy1 : {nSep : Bool} -> Syn cfg False a -> Syn cfg nSep sep -> Syn cfg False (List1 a)
sepBy1 {nSep = False} item sep = Map (\(x, xs) => x ::: xs) (Seq item (many (sep *> item)))
sepBy1 {nSep = True}  item sep = Map (\(x, xs) => x ::: xs) (Seq item (many (sep *> item)))

||| Zero or more `item`s separated by `sep`.
public export
sepBy : {nSep : Bool} -> Syn cfg False a -> Syn cfg nSep sep -> Syn cfg True (List a)
sepBy item sep = Alt (Map forget (sepBy1 item sep)) (Pure [])

||| Parse `body` delimited by `lDelim` and `rDelim`.
public export
between : {nOpen, nBody, nClose : Bool} ->
          Syn cfg nOpen o -> Syn cfg nClose c -> Syn cfg nBody a ->
          Syn cfg ((nOpen && nBody) && nClose) a
between lDelim rDelim body = (lDelim *> body) <* rDelim

||| Fold zero or more `item`s separated by `sep` directly into an accumulator.
public export
foldSepBy : {nSep : Bool} -> b -> (b -> a -> b) ->
            Syn cfg False a -> Syn cfg nSep sep -> Syn cfg True b
foldSepBy {nSep = False} init step item sep =
  Alt (Map (\(x, xs) => foldl step (step init x) xs) (Seq item (many (sep *> item))))
      (Pure init)
foldSepBy {nSep = True} init step item sep =
  Alt (Map (\(x, xs) => foldl step (step init x) xs) (Seq item (many (sep *> item))))
      (Pure init)

||| Negative lookahead predicate succeeding without consuming input iff `p` fails.
public export
notFollowedBy : {n : Bool} -> Syn cfg n u -> Syn cfg True ()
notFollowedBy p = Guard False p (Pure ())

||| Negative lookahead guarding a following parser `body`.
public export
notFollowedByThen : {n1, n2 : Bool} -> Syn cfg n1 u -> Syn cfg n2 a -> Syn cfg n2 a
notFollowedByThen = Guard False

||| Positive lookahead predicate succeeding without consuming input iff `p` matches.
public export
followedBy : {n : Bool} -> Syn cfg n u -> Syn cfg True ()
followedBy p = Guard True p (Pure ())

||| Positive lookahead guarding a following parser `body`.
public export
followedByThen : {n1, n2 : Bool} -> Syn cfg n1 u -> Syn cfg n2 a -> Syn cfg n2 a
followedByThen = Guard True

||| Commit to the current alternative (cuts backtracking past this point).
public export
commit : {n : Bool} -> Syn cfg n a -> Syn cfg n a
commit = Control Commit

||| Capture the exact source `ByteSpan` covered by `p`.
public export
spanned : {n : Bool} -> Syn cfg n a -> Syn cfg n (Spanned a)
spanned = Spanned

||| Attach a closed diagnostic label ID to `p`.
public export
label : {n : Bool} -> Nat -> Syn cfg n a -> Syn cfg n a
label lid = Control (Label lid)

||| Suppress expected-token reporting inside `p`.
public export
hide : {n : Bool} -> Syn cfg n a -> Syn cfg n a
hide = Control Hide

||| Temporarily set boolean parser flag `flagId` to `val` while parsing `p`.
public export
withFlag : {n : Bool} -> Nat -> Bool -> Syn cfg n a -> Syn cfg n a
withFlag fid val = Control (WithFlag fid val)

||| Emit a closed side-channel event tag when `p` succeeds.
public export
emitSide : {n : Bool} -> Nat -> Syn cfg n a -> Syn cfg n a
emitSide sid = Control (EmitSide sid)

||| Layout-scoped block combinators.
public export
block : {n : Bool} -> Syn cfg n a -> Syn cfg n a
block = Control (Layout Block)

public export
blockAfter : {n : Bool} -> Syn cfg n a -> Syn cfg n a
blockAfter = Control (Layout BlockAfter)

public export
nonEmptyBlock : {n : Bool} -> Syn cfg n a -> Syn cfg n a
nonEmptyBlock = Control (Layout NonEmptyBlock)

public export
nonEmptyBlockAfter : {n : Bool} -> Syn cfg n a -> Syn cfg n a
nonEmptyBlockAfter = Control (Layout NonEmptyBlockAfter)

public export
checkAtEnd : Syn cfg True ()
checkAtEnd = Control (Layout CheckAtEnd) (Pure ())

public export
checkContinue : Syn cfg True ()
checkContinue = Control (Layout CheckContinue) (Pure ())

public export
mustContinue : Syn cfg True ()
mustContinue = Control (Layout MustContinue) (Pure ())

------------------------------------------------------------------------------
-- Rule Bodies, Precedence Branches & Complete GrammarSpec
------------------------------------------------------------------------------

||| One precedence-tagged branch of a rule `r`.
||| Enforces at compile time that a nullable branch (`bNull = True`) cannot
||| inhabit a non-nullable rule (`cfg.ruleNull r = False`).
public export
data PrecBranch : (cfg : GrammarCfg) -> (g : Type) -> (r : cfg.rule) -> Type where
  MkPrecBranch :
    {bNull : Bool} ->
    {auto 0 nullOk : (bNull && not (cfg.ruleNull r)) = False} ->
    (prec : PrecSpec g) ->
    (body : Syn cfg bNull (cfg.ruleTy r)) ->
    PrecBranch cfg g r

||| Body of a grammar nonterminal `r`: either a plain `Syn` production or a
||| precedence-disambiguated set of branches governed by a certified `AcyclicDag`.
public export
data RuleBody : (cfg : GrammarCfg) -> (r : cfg.rule) -> Type where
  Plain :
    (body : Syn cfg (cfg.ruleNull r) (cfg.ruleTy r)) ->
    RuleBody cfg r
  PrecBody :
    {g : Type} -> {auto gFin : Finite g} ->
    (dag : AcyclicDag g) ->
    (incomp : IncomparablePolicy) ->
    (branches : List (PrecBranch cfg g r)) ->
    RuleBody cfg r

||| Convenience constructor for `PrecBody` defaulting to `RejectIncomparable`.
public export
precBody : {g : Type} -> Finite g => AcyclicDag g -> List (PrecBranch cfg g r) -> RuleBody cfg r
precBody dag branches = PrecBody dag RejectIncomparable branches

||| Complete total grammar specification pairing lexer specification `lex`,
||| designated `entryRule`, and total rule definitions for every `r : cfg.rule`.
public export
record GrammarSpec (cfg : GrammarCfg) (lex : Type) where
  constructor MkGrammarSpec
  lexSpec   : lex
  entryRule : cfg.rule
  rules     : (r : cfg.rule) -> RuleBody cfg r
