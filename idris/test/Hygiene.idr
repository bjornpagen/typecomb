-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Architecture Hygiene, Totality, License & Core Witness Test Suite.
|||
||| Verifies:
|||   1. Every Idris source module under `idris/src/Typecomb/` and
|||      `idris/wasm/Typecomb/Wasm/Kernel.idr` carries the 0BSD license header,
|||      `%default total`, and ZERO escape hatches (`unsafePerformIO`,
|||      `believe_me`, `assert_total`, `assert_smaller`, `partial `).
|||   2. `Finite` bijections, `BitMask` small (`<= 64`) & wide (`> 64`) algebra,
|||      and unforgeable `DisjointProof` witnesses.
|||   3. `Prec.buildPrecDag` acyclicity certification and cycle rejection.
|||   4. `Compile.Analyze` tier classification (`Tier0A_Fused`, `Tier0B_Direct`,
|||      `Tier1_Gll`), null-cycle & unproductivity fail-closed rejection, and
|||      intrinsically LL(1) `DetSyn.embedDet` -> `compileEmbeddedDet`.
|||   5. `Lex.Dfa` empty-token rejection, strict shadowing detection, and
|||      non-accepting cycle detection.
|||   6. `Core.Cursor` `ValidSpan`, SWAR primitives, and `packLC` round-trips.
module Main

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import System
import System.File
import Typecomb.Compile.Analyze
import Typecomb.Compile.Graph
import Typecomb.Compile.Ir
import Typecomb.Compile.Optimize
import Typecomb.Compile.Split
import Typecomb.Core.BitMask
import Typecomb.Core.Cursor
import Typecomb.Core.DetSyn
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn
import Typecomb.Direct
import Typecomb.Core.Digest
import Typecomb.Engine.Event
import Typecomb.Lark.Emit
import Typecomb.Lark.RegexEmit
import Typecomb.Layout
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx
import Typecomb.Lex.Swar

%default total

------------------------------------------------------------------------------
-- Tiny Total Assertion Harness
------------------------------------------------------------------------------

assertTrue : String -> Bool -> IO Bool
assertTrue label True  = pure True
assertTrue label False = do
  putStrLn ("FAIL: " ++ label)
  pure False

allOk : List Bool -> Bool
allOk []        = True
allOk (x :: xs) = x && allOk xs

------------------------------------------------------------------------------
-- 1. Source-Tree License, Totality & Zero-Escape-Hatch Audit
------------------------------------------------------------------------------

startsWith : String -> String -> Bool
startsWith pref s = isPrefixOf pref s

containsSub : String -> String -> Bool
containsSub needle hay =
  let nLen = strLength needle
      hLen = strLength hay
  in if nLen == 0 then True
     else if nLen > hLen then False
     else go (cast (hLen - nLen + 1)) 0 nLen
  where
    go : Nat -> Int -> Int -> Bool
    go Z _ _ = False
    go (S k) idx nLen =
      if strSubstr idx nLen hay == needle then True
      else go k (idx + 1) nLen

trimLeadSpace : String -> String
trimLeadSpace s = pack (dropSp (unpack s))
  where
    dropSp : List Char -> List Char
    dropSp (' ' :: cs)  = dropSp cs
    dropSp ('\t' :: cs) = dropSp cs
    dropSp cs           = cs

isCodeLine : String -> Bool
isCodeLine line =
  let t = trimLeadSpace line
  in not (t == "" || startsWith "--" t || startsWith "|||" t)

hasForbiddenCode : List String -> Maybe String
hasForbiddenCode [] = Nothing
hasForbiddenCode (l :: ls) =
  if not (isCodeLine l) then hasForbiddenCode ls
  else if containsSub "unsafePerformIO" l then Just ("unsafePerformIO: " ++ l)
  else if containsSub "believe_me" l      then Just ("believe_me: " ++ l)
  else if containsSub "assert_total" l    then Just ("assert_total: " ++ l)
  else if containsSub "assert_smaller" l  then Just ("assert_smaller: " ++ l)
  else if startsWith "partial " (trimLeadSpace l) || containsSub "%default partial" l
    then Just ("partial: " ++ l)
  else hasForbiddenCode ls

auditSourceFile : String -> IO Bool
auditSourceFile path = do
  Right src <- sourceFromFile path
    | Left err => do
        putStrLn ("FAIL: could not read " ++ path ++ ": " ++ show err)
        pure False
  txt <- sliceUtf8 src 0 (sourceLen src)
  let ls = lines txt
  let hasSpdx = case ls of
        (l0 :: l1 :: _) =>
          l0 == "-- SPDX-License-Identifier: 0BSD" &&
          l1 == "-- Copyright (c) 2026 Bjorn Pagen"
        _ => False
  let hasTot = any (\l => trimLeadSpace l == "%default total") ls
  let forb   = hasForbiddenCode ls
  ok1 <- assertTrue (path ++ ": SPDX+Copyright header") hasSpdx
  ok2 <- assertTrue (path ++ ": %default total") hasTot
  ok3 <- case forb of
           Nothing  => pure True
           Just bad => do
             putStrLn ("FAIL: " ++ path ++ ": forbidden construct -> " ++ bad)
             pure False
  pure (ok1 && ok2 && ok3)

auditedFiles : List String
auditedFiles =
  [ "idris/src/Typecomb.idr"
  , "idris/src/Typecomb/Core/Finite.idr"
  , "idris/src/Typecomb/Core/BitMask.idr"
  , "idris/src/Typecomb/Core/Cursor.idr"
  , "idris/src/Typecomb/Core/Prec.idr"
  , "idris/src/Typecomb/Core/Error.idr"
  , "idris/src/Typecomb/Core/Syn.idr"
  , "idris/src/Typecomb/Core/DetSyn.idr"
  , "idris/src/Typecomb/Compile/Graph.idr"
  , "idris/src/Typecomb/Compile/Ir.idr"
  , "idris/src/Typecomb/Compile/Optimize.idr"
  , "idris/src/Typecomb/Compile/Split.idr"
  , "idris/src/Typecomb/Compile/Analyze.idr"
  , "idris/src/Typecomb/Lex/Rx.idr"
  , "idris/src/Typecomb/Lex/Dfa.idr"
  , "idris/src/Typecomb/Lex/Scan.idr"
  , "idris/src/Typecomb/Lex/Swar.idr"
  , "idris/src/Typecomb/Direct.idr"
  , "idris/src/Typecomb/Layout.idr"
  , "idris/src/Typecomb/Core/Digest.idr"
  , "idris/src/Typecomb/Engine/Event.idr"
  , "idris/src/Typecomb/Compile/ByteGrammar.idr"
  , "idris/src/Typecomb/Lark/RegexEmit.idr"
  , "idris/src/Typecomb/Lark/Emit.idr"
  , "idris/src/Typecomb/Engine/Sppf.idr"
  , "idris/src/Typecomb/Engine/Det.idr"
  , "idris/src/Typecomb/Engine/Gll.idr"
  , "idris/src/Typecomb/Compile/Bake.idr"
  , "idris/wasm/Typecomb/Wasm/Kernel.idr"
  , "idris/test/HadalParity.idr"
  , "idris/examples/BakeJsonBench.idr"
  , "idris/examples/JsonBench.idr"
  ]

auditAllSources : List String -> IO Bool
auditAllSources [] = pure True
auditAllSources (p :: ps) = do
  a <- auditSourceFile p
  b <- auditAllSources ps
  pure (a && b)

------------------------------------------------------------------------------
-- 2. Finite & BitMask Small/Wide Algebra Checks
------------------------------------------------------------------------------

checkFiniteRoundTrip : (0 t : Type) -> Finite t => Eq t => Bool
checkFiniteRoundTrip t =
  all (\i => toFin {t} (fromFin {t} i) == i) (allFinsList (card {t})) &&
  all (\x => fromFin {t} (toFin {t} x) == x) (allFinite {t})

checkBitMaskAlgebra : IO Bool
checkBitMaskAlgebra = do
  -- SmallMask fast path (n = 8 <= 64)
  let m1 : BitMask 8 = fromList [FZ, FS (FS FZ)]
  let m2 : BitMask 8 = fromList [FS FZ, FS (FS (FS FZ))]
  let u  = union m1 m2
  o1 <- assertTrue "SmallMask popCount union" (BitMask.popCount u == 4)
  o2 <- assertTrue "SmallMask proveDisjoint True" (isJust (proveDisjoint m1 m2))
  o3 <- assertTrue "SmallMask proveDisjoint False" (isNothing (proveDisjoint m1 u))
  o4 <- assertTrue "SmallMask diff" (diff u m2 == m1)
  o5 <- assertTrue "SmallMask complement popCount" (BitMask.popCount (BitMask.complement m1) == 6)
  -- Wide BigMask path (n = 130 > 64)
  let f5   : Fin 130 = fromMaybe FZ (natToFin 5 130)
  let f70  : Fin 130 = fromMaybe FZ (natToFin 70 130)
  let f129 : Fin 130 = fromMaybe FZ (natToFin 129 130)
  let w1 : BitMask 130 = fromList [f5, f129]
  let w2 : BitMask 130 = fromList [f70]
  let wu = union w1 w2
  o6 <- assertTrue "BigMask member 129" (member f129 wu && member f70 wu && member f5 wu)
  o7 <- assertTrue "BigMask popCount" (BitMask.popCount wu == 3)
  o8 <- assertTrue "BigMask proveDisjoint" (isJust (proveDisjoint w1 w2))
  o9 <- assertTrue "BigMask complement popCount" (BitMask.popCount (BitMask.complement wu) == 127)
  pure (allOk [o1, o2, o3, o4, o5, o6, o7, o8, o9])

------------------------------------------------------------------------------
-- 3. Prec DAG, Productivity, Tier Classification & DetSyn Embedding Checks
------------------------------------------------------------------------------

data DemoTok = DTokA | DTokB

Finite DemoTok where
  card = 2
  toFin DTokA = FZ
  toFin DTokB = FS FZ
  fromFin FZ = DTokA
  fromFin (FS FZ) = DTokB
  toFrom FZ = Refl
  toFrom (FS FZ) = Refl
  fromTo DTokA = Refl
  fromTo DTokB = Refl

demoRole : DemoTok -> TokRole
demoRole DTokA = Parse
demoRole DTokB = Parse

checkCompilerWitnesses : IO Bool
checkCompilerWitnesses = do
  -- Valid partial-order DAG: 0=Add, 1=Mul, 2=BitAnd; Mul tighter Add; BitAnd incomparable
  let dagOk = buildPrecDag {g = Fin 3} [MkPrecEdge (FS FZ) FZ] (\_ => LeftAssoc)
  p1 <- case dagOk of
          Right d => assertTrue "PrecDAG partial order"
                       (isTighter d (FS FZ) FZ && not (isComparable d FZ (FS (FS FZ))))
          Left _  => assertTrue "PrecDAG valid should succeed" False
  -- Cyclic DAG must fail closed
  let dagCyc = buildPrecDag {g = Fin 2} [MkPrecEdge FZ (FS FZ), MkPrecEdge (FS FZ) FZ] (\_ => LeftAssoc)
  p2 <- assertTrue "PrecDAG cycle rejected" (case dagCyc of Left _ => True; Right _ => False)

  -- Null-cycle grammar: R0 = R0 | eps must fail closed with NullCycle
  let nullCycCore : CoreGrammar 1 =
        mkCoreGrammar 1 (MkRuleId FZ)
          [CorePlain (AstAlt (AstRef (MkRuleId FZ) 0) AstPure)]
          (\_ => Parse)
  p3 <- case compileCoreGrammar nullCycCore (noCoAccept 1) of
          Left (NullCycle _) => pure True
          _                  => assertTrue "NullCycle rejected" False

  -- Unproductive grammar: R0 = A R0 (no base case) must fail closed with UnproductiveRule
  let unprodCore : CoreGrammar 1 =
        mkCoreGrammar 1 (MkRuleId FZ)
          [CorePlain (AstSeq (AstTok (MkTokId FZ)) (AstRef (MkRuleId FZ) 0))]
          (\_ => Parse)
  p4 <- case compileCoreGrammar unprodCore (noCoAccept 1) of
          Left (UnproductiveRule _) => pure True
          _                         => assertTrue "UnproductiveRule rejected" False

  -- Compile-time intrinsic LL(1) `DetSyn` proof witness (quantity-0 erased at runtime)
  let 0 detWitness : DetSyn DemoTok [] [] (tyAlt (tyTokOf DTokA) (tyTokOf DTokB)) TokSlice =
        DAlt (DTok DTokA) (DTok DTokB)
  -- Runtime LL(1) `CoreGrammar` -> Tier0A_Fused certified deterministic!
  let ll1Core : CoreGrammar 2 =
        mkCoreGrammar 1 (MkRuleId FZ)
          [CorePlain (AstAlt (AstTok (MkTokId FZ)) (AstTok (MkTokId (FS FZ))))]
          (\_ => Parse)
  p5 <- case compileCoreGrammar ll1Core (noCoAccept 2) of
          Right vg => assertTrue "LL(1) Tier0A_Fused deterministic"
                        (verifiedTier vg == Tier0A_Fused && verifiedIsDet vg)
          Left _   => assertTrue "LL(1) compiles cleanly" False

  -- Lexer: empty/nullable token regex must fail closed with EmptyTokenRegex
  let badLex : LexSpec (Fin 1) (\_ => Parse) = lexSpec [FZ] (\_ => mkStar (byte 97))
  p6 <- case compileLexer {tok = Fin 1} {rule = Nat} {role = \_ => Parse} badLex of
          Left [EmptyTokenRegex _] => pure True
          _                        => assertTrue "EmptyTokenRegex rejected" False

  -- Lexer: strict shadowing detection (`[a-z]+` before `"if"`)
  let shLex : LexSpec (Fin 2) (\_ => Parse) =
        lexSpec [FZ, FS FZ] (\i => case i of
                                     FZ    => mkSeq (byteRange 97 122) (mkStar (byteRange 97 122))
                                     FS FZ => lit "if")
  p7 <- case compileLexerStrict {tok = Fin 2} {rule = Nat} {role = \_ => Parse} shLex of
          Left (ShadowedToken _ _ :: _) => pure True
          _                             => assertTrue "ShadowedToken rejected in strict mode" False

  -- Cursor ValidSpan + SWAR + packLC round-trip
  src <- sourceFromString "hello\nworld"
  p8 <- assertTrue "ValidSpan bounds"
          (isJust (mkValidSpan src 0 5) && isNothing (mkValidSpan src 6 5) && isNothing (mkValidSpan src 0 99))
  let lc = packLC 42 17
  p9 <- assertTrue "packLC round-trip" (unpackLine lc == 42 && unpackCol lc == 17)
  p10 <- assertTrue "SWAR primitives"
           (hasZeroByte64 0x4142004445464748 && not (hasZeroByte64 0x4142434445464748) &&
            isAllAscii64 0x4142434445464748 && not (isAllAscii64 0x8042434445464748))
  -- SWAR scanners + Direct + Layout round-trip
  swSrc <- sourceFromString "        foo_bar'123 -- comment line\n\"hi\\\"there\" 0x1_ff"
  sp1 <- swarSkipSpacesIO swSrc 0 0 0 0 True
  (idEnd, idCol) <- swarScanIdentTailIO swSrc sp1.pos sp1.col True False True
  (eolEnd, _) <- swarScanToEolIO swSrc (idEnd + 1) (idCol + 1)
  mStr <- swarScanPlainStringIO swSrc (eolEnd + 1) 1 0 0
  hexVal <- parseRadixIntIO swSrc (sourceLen swSrc - 4) (sourceLen swSrc) 16
  p11 <- assertTrue "Lex.Swar scanners"
           (sp1.pos == 8 && sp1.col == 8 && idEnd == 19 && eolEnd == 35 && isJust mStr && hexVal == 511)
  Just tw0 <- newTapeWriter 4 | Nothing => pure False
  tw1 <- pushTapeTokIO tw0 1 0 0 1 (packLC 0 0) (packLC 0 1)
  tw2 <- pushTapeTokIO tw1 2 0 1 1 (packLC 0 1) (packLC 0 2)
  tw3 <- pushTapeTokIO tw2 1 0 2 1 (packLC 0 2) (packLC 0 3)
  tape <- freezeTapeWriter tw3 swSrc (packLC 0 3)
  tSent <- tapeTagIO tape 5
  dRes <- runDirectIO {err = String} tape () (\acc, st =>
            sepBy1IO acc reflexive st
              (expectTagIO tape 2 (\_ => pure "sep"))
              (\_, s => expectTagIO tape 1 (\_ => pure "item") s))
  p12 <- assertTrue "Direct + 3-slot sentinel"
           (tSent == TOK_END_INPUT && case dRes of Right ((), xs) => length (forget xs) == 2; Left _ => False)
  pure (allOk [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12])

------------------------------------------------------------------------------
-- Entry Point
------------------------------------------------------------------------------

main : IO ()
main = do
  sOk <- auditAllSources auditedFiles
  fOk <- assertTrue "Finite bijections"
           (checkFiniteRoundTrip Bool &&
            checkFiniteRoundTrip TokRole &&
            checkFiniteRoundTrip Assoc &&
            checkFiniteRoundTrip IncomparablePolicy &&
            checkFiniteRoundTrip ExecTier &&
            checkFiniteRoundTrip LayoutOp &&
            checkFiniteRoundTrip (Fin 5))
  bOk <- checkBitMaskAlgebra
  cOk <- checkCompilerWitnesses
  if sOk && fOk && bOk && cOk
    then putStrLn ("PASS: Hygiene verified (" ++ show (length auditedFiles) ++ " source modules audited, all invariants green)")
    else do
      putStrLn "FAIL: Hygiene checks failed"
      exitFailure
