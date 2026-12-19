-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| End-to-End Hadal `"HDT1"` + Certified Lark + 3-Engine Parity Test Suite.
|||
||| Verifies:
|||   1. FIPS 180-4 SHA-256 standard vectors (`""`, `"abc"`).
|||   2. Expr `PrecDag` (`+` left, `*` left, `*` tighter `+`):
|||      - Tier 0 `Engine.Det.parseDetHdt1`
|||      - Tier 1 `Engine.Gll.runGllBatch` -> `Engine.Sppf.encodeSppfHdt1`
|||      - Pure Streaming `Engine.Gll.initStream`/`feedStream` -> `encodeSppfHdt1`
|||      ALL THREE produce BYTE-FOR-BYTE IDENTICAL `"HDT1"` binary tapes,
|||      verified by `Hadal.Tape.verifyTape (larkGrammarHash hadalCert)`, and
|||      zero-parse `Hadal.Tape.foldTape` evaluates:
|||        `"1 + 2 * 3" == 7`, `"(1 + 2) * 3" == 9`,
|||        `"1 + 2 + 3 * 4 + 5" == 20`, `"10 * 2 + 3 * 4" == 32`.
|||   3. JSON `Tier0A_Fused` grammar: byte-for-byte `"HDT1"` parity across
|||      `Det`, `GllBatch`, and `GllStream` + `verifyTape` + `extractText`.
|||   4. Fail-closed `Hadal.Tape` corruption tests (truncated header, bad magic,
|||      1-bit flipped SHA-256, length mismatch, out-of-bounds span, ambiguous fold).
|||   5. Ambiguous CFG (`S = S S | a`) fails closed in `encodeSppfHdt1`.
|||   6. Certified `Lark.Emit` lexical-merge separation (`ws_req` vs fail-closed
|||      `LexicalMergeConflict`) and multi-byte UTF-8 (`αβγ`) span extraction.
module Main

import Data.Bits
import Data.Buffer
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import System
import Typecomb.Compile.Analyze
import Typecomb.Compile.Ir
import Typecomb.Core.BitMask
import Typecomb.Core.Cursor
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Core.Prec
import Typecomb.Core.Syn
import Typecomb.Engine.Det
import Typecomb.Engine.Gll
import Typecomb.Engine.Sppf
import Typecomb.Hadal.Tape
import Typecomb.Lark.Emit
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx
import Typecomb.Lex.Scan

%default total

------------------------------------------------------------------------------
-- Assertion & Byte-for-Byte Buffer Equality Helpers
------------------------------------------------------------------------------

assertTrue : String -> Bool -> IO Bool
assertTrue _ True = pure True
assertTrue label False = do
  putStrLn ("FAIL: " ++ label)
  pure False

allOk : List Bool -> Bool
allOk []        = True
allOk (x :: xs) = x && allOk xs

buffersEqual : Buffer -> Int -> Buffer -> Int -> IO Bool
buffersEqual b1 n1 b2 n2 =
  if n1 /= n2 then pure False
  else do
    res <- forIntRange 0 n1 True $ \i, eq =>
      case eq of
        False => pure (Left False)
        True  => do
          x <- getBits8 b1 i
          y <- getBits8 b2 i
          if x == y then pure (Right True) else pure (Left False)
    pure (case res of Left b => b; Right b => b)

feedTapeToStream : {nTok : Nat} -> ParseState nTok -> TokenTape -> IO (ParseState nTok)
feedTapeToStream {nTok} st0 tape = do
  res <- forIntRange 0 tape.count st0 $ \i, st => do
    tag <- tapeTag tape i
    aux <- tapeAux tape i
    off <- tapeOff tape i
    end <- tapeEndOff tape i
    case natToFin (cast tag) nTok of
      Nothing => pure (Left st)
      Just f  => pure (Right (feedStreamAux st (MkTokId f) aux off end))
  pure (case res of Left s => s; Right s => s)

------------------------------------------------------------------------------
-- 1. Expr Precedence DAG Grammar (6 Tokens, 1 CorePrec Rule)
------------------------------------------------------------------------------

exprRole : Fin 6 -> TokRole
exprRole (FS (FS (FS (FS (FS FZ))))) = Skip
exprRole _                           = Parse

exprTokName : Fin 6 -> String
exprTokName FZ                               = "INT"
exprTokName (FS FZ)                          = "PLUS"
exprTokName (FS (FS FZ))                     = "STAR"
exprTokName (FS (FS (FS FZ)))                = "LPAREN"
exprTokName (FS (FS (FS (FS FZ))))           = "RPAREN"
exprTokName (FS (FS (FS (FS (FS FZ)))))      = "WS"

exprRx : Fin 6 -> Rx
exprRx FZ                          = mkSeq (byteRange 0x30 0x39) (mkStar (byteRange 0x30 0x39))
exprRx (FS FZ)                     = lit "+"
exprRx (FS (FS FZ))                = lit "*"
exprRx (FS (FS (FS FZ)))           = lit "("
exprRx (FS (FS (FS (FS FZ))))      = lit ")"
exprRx (FS (FS (FS (FS (FS FZ))))) =
  let wsByte = altAll [byte 32, byte 9, byte 10, byte 13]
  in mkSeq wsByte (mkStar wsByte)

exprLexSpec : LexSpec (Fin 6) exprRole
exprLexSpec = lexSpec (allFinsVect 6) exprRx

mkExprCore : Either String (CoreGrammar 6)
mkExprCore =
  case buildPrecDag {g = Fin 2} [MkPrecEdge (FS FZ) FZ] (\_ => LeftAssoc) of
    Left _ => Left "unexpected cycle"
    Right dag =>
      let cDag = corePrecDagFromAcyclic {g = Fin 2} dag RejectIncomparable
          r0   = AstRef {nTok = 6} {nRule = 1} (MkRuleId FZ) 0
          tInt = AstTok {nTok = 6} {nRule = 1} (MkTokId FZ)
          tPl  = AstTok {nTok = 6} {nRule = 1} (MkTokId (FS FZ))
          tSt  = AstTok {nTok = 6} {nRule = 1} (MkTokId (FS (FS FZ)))
          tLp  = AstTok {nTok = 6} {nRule = 1} (MkTokId (FS (FS (FS FZ))))
          tRp  = AstTok {nTok = 6} {nRule = 1} (MkTokId (FS (FS (FS (FS FZ)))))
          brs  : List (CorePrecBranch 6 1 2) =
            [ MkCorePrecBranch 0 (InGroup FZ)      (AstSeq r0 (AstSeq tPl r0))
            , MkCorePrecBranch 1 (InGroup (FS FZ)) (AstSeq r0 (AstSeq tSt r0))
            , MkCorePrecBranch 2 Closed            tInt
            , MkCorePrecBranch 3 Closed            (AstSeq tLp (AstSeq r0 tRp))
            ]
      in Right (mkCoreGrammar 1 (MkRuleId FZ) [CorePrec 2 cDag brs] exprRole)

evalExprTape : ValidTape -> IO (Either String Int64)
evalExprTape vt = do
  res <- foldTape vt (the (List Int64) []) $ \stk, ev =>
    case ev of
      TapeTok tid _ sb eb =>
        if tid == 0
          then do
            Right s <- extractSpanText vt sb eb
              | Left e => pure (Left (show e))
            pure (Right (strParseInt64 s 0 (strLength s) :: stk))
          else pure (Right (0 :: stk))
      TapeReduce _ br _ _ =>
        if br == 0 then
          case stk of
            (r :: _ :: l :: rest) => pure (Right ((l + r) :: rest))
            _                     => pure (Left "stack underflow on ADD")
        else if br == 1 then
          case stk of
            (r :: _ :: l :: rest) => pure (Right ((l * r) :: rest))
            _                     => pure (Left "stack underflow on MUL")
        else if br == 2 then
          case stk of
            (n :: rest) => pure (Right (n :: rest))
            _           => pure (Left "stack underflow on INT")
        else if br == 3 then
          case stk of
            (_ :: v :: _ :: rest) => pure (Right (v :: rest))
            _                     => pure (Left "stack underflow on PAREN")
        else pure (Left ("unexpected branch " ++ show br))
  case res of
    Left (Left te)   => pure (Left (show te))
    Left (Right msg) => pure (Left msg)
    Right [ans]      => pure (Right ans)
    Right stk        => pure (Left ("unexpected final stack length " ++ show (length stk)))

checkExprCase : FastDfaBuf 6 -> DetTables 6 -> GllTable 6 -> Sha256Digest ->
                String -> Int64 -> IO Bool
checkExprCase fastDfa detTbl gllTbl sha input expectedVal = do
  Right tape <- lexStringToTape fastDfa input
    | Left err => assertTrue ("Expr lex " ++ input ++ ": " ++ show err) False
  -- 1. Tier 0 Det -> HDT1
  Right (detBuf, detLen) <- parseDetHdt1 detTbl sha tape
    | Left err => assertTrue ("Expr Det " ++ input ++ ": " ++ renderParseError (\t => exprTokName (finOf t)) err) False
  -- 2. Tier 1 GLL Batch -> HDT1
  Right gllForest <- runGllBatchWithTable gllTbl tape
    | Left err => assertTrue ("Expr GllBatch " ++ input ++ ": " ++ renderParseError (\t => exprTokName (finOf t)) err) False
  Right (gllBuf, gllLen) <- encodeSppfHdt1 sha gllForest
    | Left _ => assertTrue ("Expr GllBatch ambiguous " ++ input) False
  -- 3. Pure Streaming GLL -> HDT1
  stDone <- feedTapeToStream (initStreamWithTable gllTbl) tape
  Right strForest <- finishStreamWithSource stDone tape.src
    | Left err => assertTrue ("Expr GllStream " ++ input ++ ": " ++ renderParseError (\t => exprTokName (finOf t)) err) False
  Right (strBuf, strLen) <- encodeSppfHdt1 sha strForest
    | Left _ => assertTrue ("Expr GllStream ambiguous " ++ input) False

  eq1 <- buffersEqual detBuf detLen gllBuf gllLen
  eq2 <- buffersEqual detBuf detLen strBuf strLen
  o1 <- assertTrue ("Expr HDT1 Det==GllBatch: " ++ input) eq1
  o2 <- assertTrue ("Expr HDT1 Det==GllStream: " ++ input) eq2
  -- 4. Verify HDT1 with cryptographic SHA-256 + zero-parse foldTape evaluation
  Right vt <- verifyTape sha detBuf detLen
    | Left err => assertTrue ("Expr verifyTape " ++ input ++ ": " ++ show err) False
  txt <- extractText vt
  o3 <- assertTrue ("Expr extractText: " ++ input) (txt == input)
  Right gotVal <- evalExprTape vt
    | Left msg => assertTrue ("Expr foldTape " ++ input ++ ": " ++ msg) False
  o4 <- assertTrue ("Expr value " ++ input ++ " == " ++ show expectedVal) (gotVal == expectedVal)
  pure (allOk [o1, o2, o3, o4])

------------------------------------------------------------------------------
-- 2. JSON LL(1) Grammar (12 Tokens, 6 Rules -> Tier0A_Fused)
------------------------------------------------------------------------------

jsonRole : Fin 12 -> TokRole
jsonRole i = if finToNat i == 11 then Skip else Parse

jsonTokName : Fin 12 -> String
jsonTokName i = case finToNat i of
  0  => "LBRACE"
  1  => "RBRACE"
  2  => "LBRACK"
  3  => "RBRACK"
  4  => "COLON"
  5  => "COMMA"
  6  => "TRUE"
  7  => "FALSE"
  8  => "NULL"
  9  => "NUMBER"
  10 => "STRING"
  _  => "WS"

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
    let ch = mkBytes (diffBS (diffBS (rangeBS 0x20 0x7e) (singleBS 0x22)) (singleBS 0x5c))
    in seqAll [lit "\"", mkStar ch, lit "\""]
  _  =>
    let ws = altAll [byte 32, byte 9, byte 10, byte 13]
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

checkJsonParity : IO Bool
checkJsonParity = do
  Right dfa <- pure (compileLexer {tok = Fin 12} {rule = Nat} {role = jsonRole} (lexSpec (allFinsVect 12) jsonRx))
    | Left _ => assertTrue "JSON compileLexer" False
  Right vg <- pure (compileCoreGrammar jsonCore dfa.coAccept)
    | Left _ => assertTrue "JSON compileCoreGrammar" False
  o0 <- assertTrue "JSON Tier0A_Fused deterministic" (verifiedTier vg == Tier0A_Fused && verifiedIsDet vg)
  o0a <- assertTrue "JSON checkAmbiguity -> AmbiguityProvenDet"
           (checkAmbiguity vg 16 200 == AmbiguityProvenDet)
  let larkOpts = MkLarkOptions HadalLark False Nothing jsonTokName (\r => "jrule_" ++ show r) GluingStrict Nothing
  Right cert <- pure (emitLarkFin larkOpts vg dfa jsonRx)
    | Left _ => assertTrue "JSON emitLarkFin" False
  let jStats = larkStats cert
  o0b <- assertTrue "JSON larkStats exact bytes/rules/terminals"
           (jStats.bytes == length (encodeStringUtf8 (larkGrammarText cert)) &&
            jStats.rules == length (larkTapeMap cert).ruleIdOfName &&
            jStats.terminals == length (larkTapeMap cert).tokIdOfName &&
            jStats.bytes > 0 && jStats.rules > 0 && jStats.terminals > 0)
  let jTooSmallOpts = MkLarkOptions HadalLark False Nothing jsonTokName (\r => "jrule_" ++ show r) GluingStrict (Just 10)
  let jTooSmall = emitLarkFin jTooSmallOpts vg dfa jsonRx
  o0c <- assertTrue "JSON maxBytes=10 fails closed with GrammarTooLarge"
           (case jTooSmall of
              Left [GrammarTooLarge actual 10] => actual == jStats.bytes && actual > 10
              _ => False)
  let jExactLimitOpts = MkLarkOptions HadalLark False Nothing jsonTokName (\r => "jrule_" ++ show r) GluingStrict (Just jStats.bytes)
  let jExactLimit = emitLarkFin jExactLimitOpts vg dfa jsonRx
  o0d <- assertTrue "JSON maxBytes==actual succeeds"
           (case jExactLimit of Right _ => True; Left _ => False)
  let sha = larkGrammarHash cert
  Just fastDfa <- buildFastDfa dfa
    | Nothing => assertTrue "JSON buildFastDfa" False
  Right detTbl <- buildDetTables vg
    | Left _ => assertTrue "JSON buildDetTables" False
  let gllTbl = buildGllTable vg
  let sample = "{\"a\":[1,-42,true,false,null,\"hi\"],\"b\":{}}"
  Right tape <- lexStringToTape fastDfa sample
    | Left err => assertTrue ("JSON lex: " ++ show err) False
  Right (detBuf, detLen) <- parseDetHdt1 detTbl sha tape
    | Left err => assertTrue ("JSON Det: " ++ renderParseError (\t => jsonTokName (finOf t)) err) False
  Right gllF <- runGllBatchWithTable gllTbl tape
    | Left err => assertTrue ("JSON GllBatch: " ++ renderParseError (\t => jsonTokName (finOf t)) err) False
  Right (gllBuf, gllLen) <- encodeSppfHdt1 sha gllF
    | Left _ => assertTrue "JSON GllBatch unambiguous" False
  stDone <- feedTapeToStream (initStreamWithTable gllTbl) tape
  Right strF <- finishStreamWithSource stDone tape.src
    | Left err => assertTrue ("JSON GllStream: " ++ renderParseError (\t => jsonTokName (finOf t)) err) False
  Right (strBuf, strLen) <- encodeSppfHdt1 sha strF
    | Left _ => assertTrue "JSON GllStream unambiguous" False
  eq1 <- buffersEqual detBuf detLen gllBuf gllLen
  eq2 <- buffersEqual detBuf detLen strBuf strLen
  o1 <- assertTrue "JSON HDT1 Det==GllBatch" eq1
  o2 <- assertTrue "JSON HDT1 Det==GllStream" eq2
  Right vt <- verifyTape sha detBuf detLen
    | Left err => assertTrue ("JSON verifyTape: " ++ show err) False
  txt <- extractText vt
  o3 <- assertTrue "JSON extractText matches" (txt == sample)
  Right evs <- decodeEvents vt
    | Left err => assertTrue ("JSON decodeEvents: " ++ show err) False
  o4 <- assertTrue "JSON non-empty event stream" (length evs > 20)
  pure (allOk [o0, o0a, o0b, o0c, o0d, o1, o2, o3, o4])

------------------------------------------------------------------------------
-- 3. Fail-Closed Hadal.Tape Corruption & Ambiguity & Lexical-Merge Tests
------------------------------------------------------------------------------

checkFailClosedAndLark : Sha256Digest -> Buffer -> Int -> IO Bool
checkFailClosedAndLark goodSha goodBuf goodLen = do
  -- Truncated header (< 48 bytes)
  r1 <- verifyTape goodSha goodBuf 20
  o1 <- assertTrue "verifyTape rejects truncated header"
          (case r1 of Left (ErrTruncatedHeader _) => True; _ => False)

  -- Bad magic
  Just badMagicBuf <- newBuffer goodLen | Nothing => assertTrue "alloc badMagicBuf" False
  copyBufBytes goodBuf 0 goodLen badMagicBuf 0
  setBits8 badMagicBuf 0 0x00
  r2 <- verifyTape goodSha badMagicBuf goodLen
  o2 <- assertTrue "verifyTape rejects bad magic"
          (case r2 of Left (ErrBadMagic _) => True; _ => False)

  -- 1-bit flipped SHA-256
  Just badHashBuf <- newBuffer goodLen | Nothing => assertTrue "alloc badHashBuf" False
  copyBufBytes goodBuf 0 goodLen badHashBuf 0
  b10 <- getBits8 badHashBuf 10
  setBits8 badHashBuf 10 (prim__xor_Bits8 b10 1)
  r3 <- verifyTape goodSha badHashBuf goodLen
  o3 <- assertTrue "verifyTape rejects 1-bit flipped SHA-256"
          (case r3 of Left (ErrHashMismatch _ _) => True; _ => False)

  -- Length mismatch
  r4 <- verifyTape goodSha goodBuf (goodLen - 1)
  o4 <- assertTrue "verifyTape rejects length mismatch"
          (case r4 of Left (ErrLengthMismatch _ _) => True; _ => False)

  -- Out-of-bounds event span + ambiguous fold rejection
  let badEvs = [TapeTok 0 0 5 2]
  Right (badSpanBuf, badSpanLen) <- encodeTapeText hdt1FlagUnambiguous goodSha badEvs "abcdef"
    | Left _ => assertTrue "encode badSpanBuf" False
  r5 <- verifyTape goodSha badSpanBuf badSpanLen
  o5 <- assertTrue "verifyTape rejects reversed event span"
          (case r5 of Left (ErrInvalidEventSpan _ _ _ _) => True; _ => False)

  -- Ambiguous tape (`flags = 0`) fails closed on `foldTape`
  Right (ambBuf, ambLen) <- encodeTapeText 0 goodSha [TapeTok 0 0 0 3] "abc"
    | Left _ => assertTrue "encode ambBuf" False
  Right ambVt <- verifyTape goodSha ambBuf ambLen
    | Left _ => assertTrue "verifyTape accepts structurally valid ambiguous tape" False
  r6 <- foldTapeEvents ambVt (the Nat 0) (\n, _ => S n)
  o6 <- assertTrue "foldTapeEvents refuses ambiguous tape"
          (case r6 of Left ErrAmbiguousTape => True; _ => False)

  -- Multi-byte UTF-8 ("αβγ" = 6 UTF-8 bytes) span extraction
  Right (utfBuf, utfLen) <- encodeTapeText hdt1FlagUnambiguous goodSha [TapeTok 0 0 0 6, TapeTok 0 0 2 4] "αβγ"
    | Left _ => assertTrue "encode utfBuf" False
  Right utfVt <- verifyTape goodSha utfBuf utfLen
    | Left _ => assertTrue "verify utfVt" False
  Right midChar <- extractSpanText utfVt 2 4
    | Left _ => assertTrue "extractSpanText UTF-8" False
  o7 <- assertTrue "UTF-8 byte span 2..4 == β" (midChar == "β")

  -- Ambiguous CFG (`S = S S | a`) fails closed on `"a a a"` in `encodeSppfHdt1`
  let ambRole : Fin 2 -> TokRole = \i => case i of FZ => Parse; FS FZ => Skip
  let ambRx : Fin 2 -> Rx = \i => case i of FZ => lit "a"; FS FZ => mkSeq (byte 32) (mkStar (byte 32))
  Right ambDfa <- pure (compileLexer {tok = Fin 2} {rule = Nat} {role = ambRole} (lexSpec [FZ, FS FZ] ambRx))
    | Left _ => assertTrue "Ambig lex compile" False
  let ambCore : CoreGrammar 2 =
        mkCoreGrammar 1 (MkRuleId FZ)
          [CorePlain (AstAlt (AstSeq (AstRef (MkRuleId FZ) 0) (AstRef (MkRuleId FZ) 0)) (AstTok (MkTokId FZ)))]
          ambRole
  Right ambVg <- pure (compileCoreGrammar ambCore ambDfa.coAccept)
    | Left _ => assertTrue "Ambig grammar compile" False
  Just ambFast <- buildFastDfa ambDfa
    | Nothing => assertTrue "Ambig fast dfa" False
  Right ambTape <- lexStringToTape ambFast "a a a"
    | Left _ => assertTrue "Ambig lex a a a" False
  Right ambForest <- runGllBatch ambVg ambTape
    | Left _ => assertTrue "Ambig GLL batch" False
  ambEnc <- encodeSppfHdt1 zeroSha256 ambForest
  o8 <- assertTrue "Ambiguous S=SS|a rejected in encodeSppfHdt1"
          (case ambEnc of Left _ => True; Right _ => False)

  -- Static pure `checkAmbiguity` on ambiguous `S = S S | a` must find `[a, a, a]` (count=2)
  let ambRep = checkAmbiguity ambVg 16 500
  o8a <- assertTrue "checkAmbiguity finds S=SS|a witness [a,a,a] with count=2"
           (ambRep == AmbiguityFound [MkTokId FZ, MkTokId FZ, MkTokId FZ] 2)

  -- Deeply buried ambiguity: S -> a a a a a Y | a a a a a Z, Y -> b, Z -> b (min witness len = 6)
  let deepRole : Fin 2 -> TokRole = \_ => Parse
  let deepRx : Fin 2 -> Rx = \i => case i of FZ => lit "a"; FS FZ => lit "b"
  Right deepDfa <- pure (compileLexer {tok = Fin 2} {rule = Nat} {role = deepRole} (lexSpec [FZ, FS FZ] deepRx))
    | Left _ => assertTrue "Deep ambig dfa" False
  let ta : SynAst 2 3 = AstTok (MkTokId FZ)
  let tb : SynAst 2 3 = AstTok (MkTokId (FS FZ))
  let a5 : SynAst 2 3 = AstSeq ta (AstSeq ta (AstSeq ta (AstSeq ta ta)))
  let rY : SynAst 2 3 = AstRef (MkRuleId (FS FZ)) 0
  let rZ : SynAst 2 3 = AstRef (MkRuleId (FS (FS FZ))) 0
  let deepCore : CoreGrammar 2 =
        mkCoreGrammar 3 (MkRuleId FZ)
          [ CorePlain (AstAlt (AstSeq a5 rY) (AstSeq a5 rZ))
          , CorePlain tb
          , CorePlain tb
          ]
          deepRole
  Right deepVg <- pure (compileCoreGrammar deepCore deepDfa.coAccept)
    | Left _ => assertTrue "Deep ambig grammar" False
  let deepShort = checkAmbiguity deepVg 4 200
  o8b <- assertTrue "checkAmbiguity reports AmbiguityUnproven when witness exceeds maxWitnessLength"
           (deepShort == AmbiguityUnproven 4 200)
  let deepLong = checkAmbiguity deepVg 8 200
  o8c <- assertTrue "checkAmbiguity finds buried witness when maxWitnessLength=8"
           (deepLong == AmbiguityFound
              [MkTokId FZ, MkTokId FZ, MkTokId FZ, MkTokId FZ, MkTokId FZ, MkTokId (FS FZ)] 2)

  -- Unambiguous non-LL(1) Tier1_Gll grammar (S = a b | a c): zero false positives -> AmbiguityUnproven
  let prefRole : Fin 3 -> TokRole = \_ => Parse
  let prefRx : Fin 3 -> Rx = \i => case i of FZ => lit "a"; FS FZ => lit "b"; FS (FS FZ) => lit "c"
  Right prefDfa <- pure (compileLexer {tok = Fin 3} {rule = Nat} {role = prefRole} (lexSpec [FZ, FS FZ, FS (FS FZ)] prefRx))
    | Left _ => assertTrue "Pref non-LL1 dfa" False
  let prefCore : CoreGrammar 3 =
        mkCoreGrammar 1 (MkRuleId FZ)
          [CorePlain (AstAlt (AstSeq (AstTok (MkTokId FZ)) (AstTok (MkTokId (FS FZ))))
                             (AstSeq (AstTok (MkTokId FZ)) (AstTok (MkTokId (FS (FS FZ))))))]
          prefRole
  Right prefVg <- pure (compileCoreGrammar prefCore prefDfa.coAccept)
    | Left _ => assertTrue "Pref non-LL1 grammar" False
  o8d <- assertTrue "Unambiguous non-LL(1) S=ab|ac reports AmbiguityUnproven (zero false positives)"
           (not (verifiedIsDet prefVg) && checkAmbiguity prefVg 8 100 == AmbiguityUnproven 8 100)

  -- Lexical merge conflict without skip separator must fail closed in `GluingStrict`
  -- and succeed honestly (`lexEquiv=False`, `tapeBijection=False`, `certifiedExact=False`) in `GluingAllowUnsafe`
  let idRx : Fin 1 -> Rx = \_ => mkSeq (byteRange 97 122) (mkStar (byteRange 97 122))
  Right idDfa <- pure (compileLexer {tok = Fin 1} {rule = Nat} {role = \_ => Parse} (lexSpec [FZ] idRx))
    | Left _ => assertTrue "ID merge dfa" False
  let idCore : CoreGrammar 1 =
        mkCoreGrammar 1 (MkRuleId FZ)
          [CorePlain (AstSeq (AstTok (MkTokId FZ)) (AstTok (MkTokId FZ)))]
          (\_ => Parse)
  Right idVg <- pure (compileCoreGrammar idCore idDfa.coAccept)
    | Left _ => assertTrue "ID merge grammar" False
  let idLark = emitLarkFin (defaultLarkOptions HadalLark) idVg idDfa idRx
  o9 <- assertTrue "Adjacent ID without skip fails closed with LexicalMergeConflict in GluingStrict"
          (case idLark of Left (LexicalMergeConflict _ _ :: _) => True; _ => False)
  let idUnsafeOpts = MkLarkOptions OpenAiLark True Nothing (\_ => "ID") (\_ => "pair") GluingAllowUnsafe Nothing
  let idUnsafeRes = emitLarkFin idUnsafeOpts idVg idDfa idRx
  o10 <- assertTrue "Adjacent ID succeeds in GluingAllowUnsafe with honest uncertified guarantees"
           (case idUnsafeRes of
              Right c =>
                let g = larkGuarantees c
                    st = larkStats c
                in not g.lexEquiv && g.syntaxEquiv && not g.tapeBijection && not (certifiedExact g) &&
                   st.bytes == length (encodeStringUtf8 (larkGrammarText c)) &&
                   st.rules == 2 && st.terminals == 1
              Left _ => False)

  -- Adjacent ID WITH skip separator: GluingStrict uses ws/sp + certifiedExact=True;
  -- GluingAllowUnsafe uses %ignore + certifiedExact=False and is strictly smaller!
  let idWsRole : Fin 2 -> TokRole = \i => case i of FZ => Parse; FS FZ => Skip
  let idWsRx : Fin 2 -> Rx = \i => case i of
        FZ    => mkSeq (byteRange 97 122) (mkStar (byteRange 97 122))
        FS FZ => mkSeq (byte 32) (mkStar (byte 32))
  Right idWsDfa <- pure (compileLexer {tok = Fin 2} {rule = Nat} {role = idWsRole} (lexSpec [FZ, FS FZ] idWsRx))
    | Left _ => assertTrue "ID+WS dfa" False
  let idWsCore : CoreGrammar 2 =
        mkCoreGrammar 1 (MkRuleId FZ)
          [CorePlain (AstSeq (AstTok (MkTokId FZ)) (AstTok (MkTokId FZ)))]
          idWsRole
  Right idWsVg <- pure (compileCoreGrammar idWsCore idWsDfa.coAccept)
    | Left _ => assertTrue "ID+WS grammar" False
  let idWsName : Fin 2 -> String = \i => case i of FZ => "ID"; FS FZ => "WS"
  let strictOpts : LarkOptions 2 = MkLarkOptions OpenAiLark True Nothing idWsName (\_ => "pair") GluingStrict Nothing
  let unsafeOpts : LarkOptions 2 = MkLarkOptions OpenAiLark True Nothing idWsName (\_ => "pair") GluingAllowUnsafe Nothing
  Right strictCert <- pure (emitLarkFin strictOpts idWsVg idWsDfa idWsRx)
    | Left _ => assertTrue "ID+WS strict emit" False
  Right unsafeCert <- pure (emitLarkFin unsafeOpts idWsVg idWsDfa idWsRx)
    | Left _ => assertTrue "ID+WS unsafe emit" False
  let sg = larkGuarantees strictCert
  let ug = larkGuarantees unsafeCert
  o11 <- assertTrue "ID+WS GluingStrict certifiedExact vs GluingAllowUnsafe compact %ignore"
           (sg.lexEquiv && sg.syntaxEquiv && sg.tapeBijection && certifiedExact sg &&
            not ug.lexEquiv && ug.syntaxEquiv && not ug.tapeBijection && not (certifiedExact ug) &&
            (larkStats unsafeCert).bytes < (larkStats strictCert).bytes &&
            GluingStrict /= GluingAllowUnsafe &&
            fromFin {t = GluingStrategy} (toFin GluingStrict) == GluingStrict &&
            fromFin {t = GluingStrategy} (toFin GluingAllowUnsafe) == GluingAllowUnsafe)

  pure (allOk [o1, o2, o3, o4, o5, o6, o7, o8, o8a, o8b, o8c, o8d, o9, o10, o11])

------------------------------------------------------------------------------
-- Entry Point
------------------------------------------------------------------------------

main : IO ()
main = do
  -- FIPS 180-4 SHA-256 test vectors
  s0 <- assertTrue "SHA-256 empty string"
          (sha256ToHex (sha256String "") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  s1 <- assertTrue "SHA-256 abc"
          (sha256ToHex (sha256String "abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")

  -- Compile Expr PrecDag
  Right exprCore <- pure mkExprCore
    | Left msg => do putStrLn ("FAIL: " ++ msg); exitFailure
  Right exprDfa <- pure (compileLexer {tok = Fin 6} {rule = Nat} {role = exprRole} exprLexSpec)
    | Left _ => do putStrLn "FAIL: expr compileLexer"; exitFailure
  Right exprVg <- pure (compileCoreGrammar exprCore exprDfa.coAccept)
    | Left _ => do putStrLn "FAIL: expr compileCoreGrammar"; exitFailure
  e0 <- assertTrue "Expr Tier0B_Direct deterministic"
          (verifiedTier exprVg == Tier0B_Direct && verifiedIsDet exprVg &&
           checkAmbiguity exprVg 16 200 == AmbiguityProvenDet)

  let oaOpts = MkLarkOptions OpenAiLark False Nothing exprTokName (\_ => "expr") GluingStrict Nothing
  let hdOpts = MkLarkOptions HadalLark  False Nothing exprTokName (\_ => "expr") GluingStrict Nothing
  Right oaCert <- pure (emitLarkFin oaOpts exprVg exprDfa exprRx)
    | Left _ => do putStrLn "FAIL: expr emitLarkFin OpenAI"; exitFailure
  Right hdCert <- pure (emitLarkFin hdOpts exprVg exprDfa exprRx)
    | Left _ => do putStrLn "FAIL: expr emitLarkFin Hadal"; exitFailure
  let g = larkGuarantees hdCert
  e1 <- assertTrue "Expr Lark guarantees"
          (g.lexEquiv && g.syntaxEquiv && g.tapeBijection && certifiedExact g &&
           larkGrammarHash oaCert == larkGrammarHash hdCert)

  Just fastExpr <- buildFastDfa exprDfa
    | Nothing => do putStrLn "FAIL: expr buildFastDfa"; exitFailure
  Right detExpr <- buildDetTables exprVg
    | Left _ => do putStrLn "FAIL: expr buildDetTables"; exitFailure
  let gllExpr = buildGllTable exprVg
  let exprSha = larkGrammarHash hdCert

  c1 <- checkExprCase fastExpr detExpr gllExpr exprSha "1 + 2 * 3" 7
  c2 <- checkExprCase fastExpr detExpr gllExpr exprSha "(1 + 2) * 3" 9
  c3 <- checkExprCase fastExpr detExpr gllExpr exprSha "1 + 2 + 3 * 4 + 5" 20
  c4 <- checkExprCase fastExpr detExpr gllExpr exprSha "10 * 2 + 3 * 4" 32

  -- Grab one good HDT1 buffer for corruption suite
  Right goodTape <- lexStringToTape fastExpr "1 + 2 * 3"
    | Left _ => do putStrLn "FAIL: goodTape lex"; exitFailure
  Right (goodBuf, goodLen) <- parseDetHdt1 detExpr exprSha goodTape
    | Left _ => do putStrLn "FAIL: goodTape det"; exitFailure

  jOk <- checkJsonParity
  fOk <- checkFailClosedAndLark exprSha goodBuf goodLen

  if allOk [s0, s1, e0, e1, c1, c2, c3, c4, jOk, fOk]
    then putStrLn "PASS: HadalParity verified (SHA-256, Expr/JSON Det==GllBatch==GllStream HDT1 parity, fail-closed tape checks, UTF-8, ambiguity, lexical-merge)"
    else do
      putStrLn "FAIL: HadalParity checks failed"
      exitFailure
