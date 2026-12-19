-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typecomb: total, multi-tier typed parser combinators for Idris 2.
|||
||| Umbrella module re-exporting the verified algebraic core, symbolic Boolean
||| derivative lexer & SWAR scanner, unified compiler pipeline, deterministic
||| & GLL+Leo runtime engines, certified Lark emitter, TCB1
||| byte grammar exporter, and AOT unboxed code generator.
|||
||| Depends exclusively on `base` and compiles under `--total -Werror` on both
||| upstream stock Idris 2 and `idris-llvm`.
module Typecomb

import public Typecomb.Core.Finite
import public Typecomb.Core.BitMask
import public Typecomb.Core.Cursor
import public Typecomb.Core.Prec
import public Typecomb.Core.Error
import public Typecomb.Core.Syn
import public Typecomb.Core.DetSyn
import public Typecomb.Compile.Graph
import public Typecomb.Compile.Ir
import public Typecomb.Compile.Optimize
import public Typecomb.Compile.Split
import public Typecomb.Compile.Analyze
import public Typecomb.Compile.ByteGrammar
import public Typecomb.Compile.Bake
import public Typecomb.Lex.Rx
import public Typecomb.Lex.Dfa
import public Typecomb.Lex.Scan
import public Typecomb.Lex.Swar
import public Typecomb.Direct
import public Typecomb.Layout
import public Typecomb.Engine.Sppf
import public Typecomb.Engine.Det
import public Typecomb.Engine.Gll
import public Typecomb.Core.Digest
import public Typecomb.Engine.Event
import public Typecomb.Lark.RegexEmit
import public Typecomb.Lark.Emit

%default total
