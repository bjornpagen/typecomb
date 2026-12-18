-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| AOT Code Generator for the `JsonBench` Native ARM64 Benchmark.
|||
||| Compiles declarative Typecomb JSON (LL(1), `Tier0A_Fused`) and Arithmetic
||| Expression (`PrecDag`, `Tier0B_Direct`) grammars through the full verified
||| pipeline (`Lex.Dfa` + `Compile.Analyze` + `Compile.Bake`) and emits two
||| standalone, `%default total`, zero-`AllocCaf` Idris 2 parser modules:
|||   - `<outDir>/BakedJsonEval.idr`
|||   - `<outDir>/BakedExprEval.idr`
module Main

import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import System
import System.File
import Typecomb.Compile.Analyze
import Typecomb.Compile.Bake
import Typecomb.Compile.Ir
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx

%default total

------------------------------------------------------------------------------
-- 1. JSON Grammar (12 Tokens, 6 Rules -> Tier0A_Fused)
------------------------------------------------------------------------------

jsonRole : Fin 12 -> TokRole
jsonRole i = if finToNat i == 11 then Skip else Parse

jsonRx : Fin 12 -> Rx
jsonRx i = case finToNat i of
  0  => lit "{"
  1  => lit "}"
  2  => lit "["
  3  => lit "]"
  4  => lit ":"
  5  => lit ","
  6  => lit "true"
  7  => lit "false"
  8  => lit "null"
  9  => mkSeq (mkAlt RxEps (lit "-")) (mkSeq (byteRange 0x30 0x39) (mkStar (byteRange 0x30 0x39)))
  10 =>
    let plainCh = mkBytes (diffBS (diffBS (rangeBS 0x20 0x7e) (singleBS 0x22)) (singleBS 0x5c))
        escCh   = mkSeq (byte 0x5c) (byteRange 0x20 0x7e)
    in seqAll [lit "\"", mkStar (mkAlt plainCh escCh), lit "\""]
  _  =>
    let ws = altAll [byte 32, byte 9, byte 13, byte 11, byte 12]
    in mkSeq ws (mkStar ws)

tJson : Nat -> SynAst 12 6
tJson k = AstTok (MkTokId (fromMaybe FZ (natToFin k 12)))

rJson : Nat -> SynAst 12 6
rJson k = AstRef (MkRuleId (fromMaybe FZ (natToFin k 6))) 0

jsonCore : CoreGrammar 12
jsonCore =
  let valueBody =
        AstAlt (tJson 10)
          (AstAlt (tJson 9)
            (AstAlt (tJson 6)
              (AstAlt (tJson 7)
                (AstAlt (tJson 8)
                  (AstAlt (rJson 1) (rJson 4))))))
      objBody     = AstSeq (tJson 0) (rJson 2)
      objTailBody = AstAlt (tJson 1) (AstSeq (rJson 3) (AstSeq (AstFoldMany (AstSeq (tJson 5) (rJson 3))) (tJson 1)))
      pairBody    = AstSeq (tJson 10) (AstSeq (tJson 4) (rJson 0))
      arrBody     = AstSeq (tJson 2) (rJson 5)
      arrTailBody = AstAlt (tJson 3) (AstSeq (rJson 0) (AstSeq (AstFoldMany (AstSeq (tJson 5) (rJson 0))) (tJson 3)))
  in mkCoreGrammar 6 (MkRuleId FZ)
       [CorePlain valueBody, CorePlain objBody, CorePlain objTailBody, CorePlain pairBody, CorePlain arrBody, CorePlain arrTailBody]
       jsonRole

jsonActionSpec : CustomActionSpec
jsonActionSpec =
  MkCustomActionSpec
    []
    "()"
    (\_ => "()")
    (\tid => case tid of
      0  => "incJsonSize ctx"
      2  => "incJsonSize ctx"
      4  => "decJsonSize ctx"
      6  => "incJsonSize ctx"
      7  => "incJsonSize ctx"
      8  => "incJsonSize ctx"
      9  => "addJsonNum ctx buf tokS tokE"
      10 => "incJsonSize ctx"
      _  => "")
    (\_, _ => "")
    (unlines
      [ "incJsonSize : Buffer -> IO ()"
      , "incJsonSize ctx = do"
      , "  sz <- getInt64 ctx 16"
      , "  setInt64 ctx 16 (sz + 1)"
      , ""
      , "decJsonSize : Buffer -> IO ()"
      , "decJsonSize ctx = do"
      , "  sz <- getInt64 ctx 16"
      , "  setInt64 ctx 16 (sz - 1)"
      , ""
      , "addJsonNum : Buffer -> Buffer -> Int -> Int -> IO ()"
      , "addJsonNum ctx buf s e = do"
      , "  v <- readInt64Buf buf s e"
      , "  sz <- getInt64 ctx 16"
      , "  setInt64 ctx 16 (sz + 1)"
      , "  sm <- getInt64 ctx 24"
      , "  setInt64 ctx 24 (sm + v)"
      ])

------------------------------------------------------------------------------
-- 2. Arithmetic Expression PrecDag Grammar (8 Tokens, 1 CorePrec Rule)
------------------------------------------------------------------------------

exprRole : Fin 8 -> TokRole
exprRole i = if finToNat i == 7 then Skip else Parse

exprRx : Fin 8 -> Rx
exprRx i = case finToNat i of
  0 => mkSeq (byteRange 0x30 0x39) (mkStar (byteRange 0x30 0x39))
  1 => lit "+"
  2 => lit "-"
  3 => lit "*"
  4 => lit "/"
  5 => lit "("
  6 => lit ")"
  _ =>
    let ws = altAll [byte 32, byte 9, byte 13, byte 11, byte 12]
    in mkSeq ws (mkStar ws)

tExprTok : Nat -> SynAst 8 1
tExprTok k = AstTok (MkTokId (fromMaybe FZ (natToFin k 8)))

mkExprCore : Either String (CoreGrammar 8)
mkExprCore =
  case buildPrecDag {g = Fin 2} [MkPrecEdge (FS FZ) FZ] (\_ => LeftAssoc) of
    Left _ => Left "unexpected precedence cycle"
    Right dag =>
      let cDag = corePrecDagFromAcyclic {g = Fin 2} dag RejectIncomparable
          r0   = AstRef {nTok = 8} {nRule = 1} (MkRuleId FZ) 0
          brs  : List (CorePrecBranch 8 1 2) =
            [ MkCorePrecBranch 0 (InGroup FZ)      (AstSeq r0 (AstSeq (tExprTok 1) r0))
            , MkCorePrecBranch 1 (InGroup FZ)      (AstSeq r0 (AstSeq (tExprTok 2) r0))
            , MkCorePrecBranch 2 (InGroup (FS FZ)) (AstSeq r0 (AstSeq (tExprTok 3) r0))
            , MkCorePrecBranch 3 (InGroup (FS FZ)) (AstSeq r0 (AstSeq (tExprTok 4) r0))
            , MkCorePrecBranch 4 Closed            (tExprTok 0)
            , MkCorePrecBranch 5 Closed            (AstSeq (tExprTok 5) (AstSeq r0 (tExprTok 6)))
            ]
      in Right (mkCoreGrammar 1 (MkRuleId FZ) [CorePrec 2 cDag brs] exprRole)

exprActionSpec : CustomActionSpec
exprActionSpec =
  MkCustomActionSpec
    []
    "Int64"
    (\_ => "Int64")
    (\tid => if tid == 0 then "readInt64Buf buf tokS tokE" else "")
    (\r, b => if r /= 0 then "" else case b of
      0 => "addE"
      1 => "subE"
      2 => "mulE"
      3 => "divE"
      4 => "idE"
      5 => "parenE"
      _ => "")
    (unlines
      [ "addE : Int64 -> () -> Int64 -> Int64"
      , "addE l _ r = l + r"
      , ""
      , "subE : Int64 -> () -> Int64 -> Int64"
      , "subE l _ r = l - r"
      , ""
      , "mulE : Int64 -> () -> Int64 -> Int64"
      , "mulE l _ r = l * r"
      , ""
      , "uDivRem64 : Depth -> Int -> Bits64 -> Bits64 -> Bits64 -> Bits64 -> (Bits64, Bits64)"
      , "uDivRem64 DZ _ _ _ q r = (q, r)"
      , "uDivRem64 (DS d) bit num den q r ="
      , "  if bit < 0 then (q, r)"
      , "  else let sh : Bits64 = cast bit"
      , "           nb : Bits64 = prim__and_Bits64 (prim__shr_Bits64 num sh) 1"
      , "           r1 : Bits64 = prim__or_Bits64 (prim__shl_Bits64 r 1) nb"
      , "       in if r1 >= den"
      , "            then uDivRem64 d (bit - 1) num den (prim__or_Bits64 q (prim__shl_Bits64 1 sh)) (r1 - den)"
      , "            else uDivRem64 d (bit - 1) num den q r1"
      , ""
      , "divE : Int64 -> () -> Int64 -> Int64"
      , "divE a _ b ="
      , "  if b == 0 then 0"
      , "  else let negA = a < 0"
      , "           negB = b < 0"
      , "           ua : Bits64 = cast (if negA then negate a else a)"
      , "           ub : Bits64 = cast (if negB then negate b else b)"
      , "           (uq, ur) = uDivRem64 (makeDepth64 1) 63 ua ub 0 0"
      , "           q0 : Int64 = if negA /= negB then negate (cast uq) else cast uq"
      , "       in if negA && ur /= 0 then (if negB then q0 + 1 else q0 - 1) else q0"
      , ""
      , "idE : Int64 -> Int64"
      , "idE x = x"
      , ""
      , "parenE : () -> Int64 -> () -> Int64"
      , "parenE _ x _ = x"
      ])

------------------------------------------------------------------------------
-- Main Entry Point
------------------------------------------------------------------------------

writeOut : String -> String -> IO Bool
writeOut path content = do
  Right () <- writeFile path content
    | Left err => do
        putStrLn ("FAIL: writeFile " ++ path ++ ": " ++ show err)
        pure False
  pure True

main : IO ()
main = do
  args <- getArgs
  let outDir = case args of
        (_ :: dir :: _) => dir
        _               => ".build/bench"

  -- 1. Bake JSON evaluator
  Right jDfa <- pure (compileLexer {tok = Fin 12} {rule = Nat} {role = jsonRole} (lexSpec (allFinsVect 12) jsonRx))
    | Left _ => do putStrLn "FAIL: json compileLexer"; exitFailure
  Right jVg <- pure (compileCoreGrammar jsonCore jDfa.coAccept)
    | Left _ => do putStrLn "FAIL: json compileCoreGrammar"; exitFailure
  let jOpts = MkBakeOptions "BakedJsonEval" TargetBufferIO ModeTier0AFused (ActionCustom jsonActionSpec) Nothing
  Right jSrc <- pure (bakeModule jOpts jVg jDfa)
    | Left e => do putStrLn ("FAIL: bakeModule JSON: " ++ show e); exitFailure

  -- 2. Bake Expr evaluator
  Right eCore <- pure mkExprCore
    | Left msg => do putStrLn ("FAIL: " ++ msg); exitFailure
  Right eDfa <- pure (compileLexer {tok = Fin 8} {rule = Nat} {role = exprRole} (lexSpec (allFinsVect 8) exprRx))
    | Left _ => do putStrLn "FAIL: expr compileLexer"; exitFailure
  Right eVg <- pure (compileCoreGrammar eCore eDfa.coAccept)
    | Left _ => do putStrLn "FAIL: expr compileCoreGrammar"; exitFailure
  let eOpts = MkBakeOptions "BakedExprEval" TargetBufferIO ModeTier0AFused (ActionCustom exprActionSpec) Nothing
  Right eSrc <- pure (bakeModule eOpts eVg eDfa)
    | Left e => do putStrLn ("FAIL: bakeModule Expr: " ++ show e); exitFailure

  ok1 <- writeOut (outDir ++ "/BakedJsonEval.idr") jSrc
  ok2 <- writeOut (outDir ++ "/BakedExprEval.idr") eSrc
  if ok1 && ok2
    then putStrLn ("BakedJsonEval.idr & BakedExprEval.idr written to " ++ outDir)
    else exitFailure
