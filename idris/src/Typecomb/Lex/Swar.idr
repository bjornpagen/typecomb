-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General-purpose 8-byte SWAR UTF-8 byte-scanning and integer decoding
||| primitives over sentinel-padded `SourceBuf`.
|||
||| All hot loops run over raw machine `Int` offsets with algebraic structural
||| `Fuel` (zero `Nat` arithmetic, zero `List Char`, zero `String` allocation)
||| and compile under `--total -Werror` on both stock Idris 2 and `idris-llvm`.
module Typecomb.Lex.Swar

import Data.Bits
import Data.Buffer
import Typecomb.Core.Cursor

%default total

------------------------------------------------------------------------------
-- Zero-BigInt Structural Fuel (Covers > 1B Bytes with Zero Nat in Hot Loops)
------------------------------------------------------------------------------

data SwarFuel : Type where
  SFZ : SwarFuel
  SFS : SwarFuel -> SwarFuel

mkSFuel : Nat -> SwarFuel
mkSFuel Z = SFZ
mkSFuel (S k) = SFS (mkSFuel k)

sFuel256 : SwarFuel
sFuel256 = mkSFuel 256

mkSRamp : Nat -> SwarFuel -> List SwarFuel
mkSRamp Z _ = []
mkSRamp (S k) f = f :: mkSRamp k (SFS f)

sRamp22 : List SwarFuel
sRamp22 = mkSRamp 22 SFZ

------------------------------------------------------------------------------
-- Scan Position (Unboxed 3-Int Product)
------------------------------------------------------------------------------

||| Mutable-free unboxed byte offset and `(line, col)` cursor position.
public export
record ScanPos where
  constructor MkScanPos
  pos  : Int
  line : Int
  col  : Int

------------------------------------------------------------------------------
-- Validated UTF-8 Scalar Width & Classification Helpers
------------------------------------------------------------------------------

%inline
isUtf8Cont : Bits8 -> Bool
isUtf8Cont b = prim__and_Bits8 b 0xC0 == 0x80

||| Validated UTF-8 byte width (`1..4`) of the scalar starting at `pos` with
||| lead byte `b0` (`b0 >= 0x80`). Safe at any `pos < sourceLen src` thanks to
||| the 16-byte zero sentinel.
export
utf8ScalarWidthIO : SourceBuf -> Int -> Bits8 -> IO Int
utf8ScalarWidthIO src pos b0 =
  if b0 >= 0xC2 && b0 <= 0xDF then do
    b1 <- byteAtIO src (pos + 1)
    pure (if isUtf8Cont b1 then 2 else 1)
  else if b0 >= 0xE0 && b0 <= 0xEF then do
    b1 <- byteAtIO src (pos + 1)
    b2 <- byteAtIO src (pos + 2)
    let ok = if b0 == 0xE0 then b1 >= 0xA0 && b1 <= 0xBF && isUtf8Cont b2
               else if b0 == 0xED then b1 >= 0x80 && b1 <= 0x9F && isUtf8Cont b2
               else isUtf8Cont b1 && isUtf8Cont b2
    pure (if ok then 3 else 1)
  else if b0 >= 0xF0 && b0 <= 0xF4 then do
    b1 <- byteAtIO src (pos + 1)
    b2 <- byteAtIO src (pos + 2)
    b3 <- byteAtIO src (pos + 3)
    let ok = if b0 == 0xF0 then b1 >= 0x90 && b1 <= 0xBF && isUtf8Cont b2 && isUtf8Cont b3
               else if b0 == 0xF4 then b1 >= 0x80 && b1 <= 0x8F && isUtf8Cont b2 && isUtf8Cont b3
               else isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3
    pure (if ok then 4 else 1)
  else pure 1

||| True iff bytes at `pos` encode UTF-8 NBSP (`U+00A0` = `0xC2 0xA0`).
export %inline
isUtf8NbspIO : SourceBuf -> Int -> Bits8 -> IO Bool
isUtf8NbspIO src pos b0 =
  if b0 == 0xC2
    then do
      b1 <- byteAtIO src (pos + 1)
      pure (b1 == 0xA0)
    else pure False

||| True iff bytes at `pos` encode a valid UTF-8 scalar strictly above `U+00A0` (160).
export
isUtf8Above160IO : SourceBuf -> Int -> Bits8 -> IO Bool
isUtf8Above160IO src pos b0 =
  if b0 == 0xC2 then do
    b1 <- byteAtIO src (pos + 1)
    pure (b1 >= 0xA1 && b1 <= 0xBF)
  else if b0 >= 0xC3 && b0 <= 0xDF then do
    b1 <- byteAtIO src (pos + 1)
    pure (isUtf8Cont b1)
  else if b0 >= 0xE0 && b0 <= 0xEF then do
    w <- utf8ScalarWidthIO src pos b0
    pure (w == 3)
  else if b0 >= 0xF0 && b0 <= 0xF4 then do
    w <- utf8ScalarWidthIO src pos b0
    pure (w == 4)
  else pure False

||| Advance `pos` by one UTF-8 scalar, updating `(line, col)` (`'\n'` increments
||| `line` and resets `col` to `colReset`).
export
stepScalarIO : SourceBuf -> (pos, line, col, colReset : Int) -> IO ScanPos
stepScalarIO src pos line col colReset = do
  b <- byteAtIO src pos
  if b == 10 then pure (MkScanPos (pos + 1) (line + 1) colReset)
    else if b < 0x80 then pure (MkScanPos (pos + 1) line (col + 1))
    else do
      w <- utf8ScalarWidthIO src pos b
      pure (MkScanPos (pos + w) line (col + 1))

------------------------------------------------------------------------------
-- 8-Byte SWAR Consecutive Byte Run Counter
------------------------------------------------------------------------------

countByteLeaf : SwarFuel -> SourceBuf -> Int -> Bits8 -> Bits64 -> Int -> IO (Int, Bool)
countByteLeaf SFZ _ _ _ _ p = pure (p, True)
countByteLeaf (SFS k) src len ch splat p =
  if p + 8 <= len then do
    w <- u64AtIO src p
    if w == splat
      then countByteLeaf k src len ch splat (p + 8)
      else do
        b <- byteAtIO src p
        if b == ch
          then countByteLeaf k src len ch splat (p + 1)
          else pure (p, False)
  else if p < len then do
    b <- byteAtIO src p
    if b == ch
      then countByteLeaf k src len ch splat (p + 1)
      else pure (p, False)
  else pure (p, False)

countByteBin : SwarFuel -> SourceBuf -> Int -> Bits8 -> Bits64 -> Int -> IO (Int, Bool)
countByteBin SFZ src len ch splat p = countByteLeaf sFuel256 src len ch splat p
countByteBin (SFS k) src len ch splat p = do
  (p1, cont) <- countByteBin k src len ch splat p
  if cont then countByteBin k src len ch splat p1 else pure (p1, False)

countByteExp : List SwarFuel -> SourceBuf -> Int -> Bits8 -> Bits64 -> Int -> IO Int
countByteExp [] _ _ _ _ p = pure p
countByteExp (f :: fs) src len ch splat p = do
  (p1, cont) <- countByteBin f src len ch splat p
  if cont then countByteExp fs src len ch splat p1 else pure p1

||| Count consecutive occurrences of ASCII byte `ch` starting at `pos` using an
||| 8-byte SWAR fast path (`u64 == splatByte64 ch`).
export
swarCountByteIO : SourceBuf -> (pos : Int) -> (ch : Bits8) -> IO Int
swarCountByteIO src pos ch = do
  let len = sourceLen src
  if pos >= len
    then pure 0
    else do
      endP <- countByteExp sRamp22 src len ch (splatByte64 ch) pos
      pure (endP - pos)

------------------------------------------------------------------------------
-- 8-Byte SWAR Whitespace Skipper with Exact (Line, Col) Tracking
------------------------------------------------------------------------------

%inline
isAsciiSpaceByte : Bits8 -> Bool
isAsciiSpaceByte b = b == 32 || (b >= 9 && b <= 13)

skipSpaceLeaf : SwarFuel -> SourceBuf -> Int -> Bool -> Int -> Int -> Int -> Int -> IO (ScanPos, Bool)
skipSpaceLeaf SFZ _ _ _ _ p l c = pure (MkScanPos p l c, True)
skipSpaceLeaf (SFS k) src len skipNbsp colReset p l c =
  if p >= len then pure (MkScanPos p l c, False)
  else if p + 8 <= len then do
    w <- u64AtIO src p
    if w == 0x2020202020202020
      then skipSpaceLeaf k src len skipNbsp colReset (p + 8) l (c + 8)
      else stepOne
  else stepOne
  where
    stepOne : IO (ScanPos, Bool)
    stepOne = do
      b <- byteAtIO src p
      if b == 10 then skipSpaceLeaf k src len skipNbsp colReset (p + 1) (l + 1) colReset
        else if isAsciiSpaceByte b then skipSpaceLeaf k src len skipNbsp colReset (p + 1) l (c + 1)
        else if skipNbsp && b == 0xC2 then do
          nbsp <- isUtf8NbspIO src p b
          if nbsp && p + 2 <= len
            then skipSpaceLeaf k src len skipNbsp colReset (p + 2) l (c + 1)
            else pure (MkScanPos p l c, False)
        else pure (MkScanPos p l c, False)

skipSpaceBin : SwarFuel -> SourceBuf -> Int -> Bool -> Int -> ScanPos -> IO (ScanPos, Bool)
skipSpaceBin SFZ src len skipNbsp colReset (MkScanPos p l c) =
  skipSpaceLeaf sFuel256 src len skipNbsp colReset p l c
skipSpaceBin (SFS k) src len skipNbsp colReset sp = do
  (sp1, cont) <- skipSpaceBin k src len skipNbsp colReset sp
  if cont then skipSpaceBin k src len skipNbsp colReset sp1 else pure (sp1, False)

skipSpaceExp : List SwarFuel -> SourceBuf -> Int -> Bool -> Int -> ScanPos -> IO ScanPos
skipSpaceExp [] _ _ _ _ sp = pure sp
skipSpaceExp (f :: fs) src len skipNbsp colReset sp = do
  (sp1, cont) <- skipSpaceBin f src len skipNbsp colReset sp
  if cont then skipSpaceExp fs src len skipNbsp colReset sp1 else pure sp1

||| Skip ASCII whitespace (`0x09..0x0D`, `0x20`) and optionally UTF-8 NBSP
||| (`0xC2 0xA0`), using an 8-byte SWAR fast path for runs of `' '`.
||| `colReset` is the column number after a `'\n'` (`0` for 0-based, `1` for 1-based).
export
swarSkipSpacesIO : SourceBuf -> (pos, line, col, colReset : Int) -> (skipNbsp : Bool) -> IO ScanPos
swarSkipSpacesIO src pos line col colReset skipNbsp =
  skipSpaceExp sRamp22 src (sourceLen src) skipNbsp colReset (MkScanPos pos line col)

------------------------------------------------------------------------------
-- 8-Byte SWAR Scan-to-EOL (Line Comments & Doc Comments)
------------------------------------------------------------------------------

scanEolLeaf : SwarFuel -> SourceBuf -> Int -> Int -> Int -> IO (Int, Int, Bool)
scanEolLeaf SFZ _ _ p c = pure (p, c, True)
scanEolLeaf (SFS k) src len p c =
  if p >= len then pure (p, c, False)
  else if p + 8 <= len then do
    w <- u64AtIO src p
    if isAllAscii64 w && not (hasByte64 w 10)
      then scanEolLeaf k src len (p + 8) (c + 8)
      else stepOne
  else stepOne
  where
    stepOne : IO (Int, Int, Bool)
    stepOne = do
      b <- byteAtIO src p
      if b == 10 then pure (p, c, False)
        else if b < 0x80 then scanEolLeaf k src len (p + 1) (c + 1)
        else do
          w <- utf8ScalarWidthIO src p b
          let nxt = p + w
          if nxt <= len
            then scanEolLeaf k src len nxt (c + 1)
            else pure (len, c + 1, False)

scanEolBin : SwarFuel -> SourceBuf -> Int -> Int -> Int -> IO (Int, Int, Bool)
scanEolBin SFZ src len p c = scanEolLeaf sFuel256 src len p c
scanEolBin (SFS k) src len p c = do
  (p1, c1, cont) <- scanEolBin k src len p c
  if cont then scanEolBin k src len p1 c1 else pure (p1, c1, False)

scanEolExp : List SwarFuel -> SourceBuf -> Int -> Int -> Int -> IO (Int, Int)
scanEolExp [] _ _ p c = pure (p, c)
scanEolExp (f :: fs) src len p c = do
  (p1, c1, cont) <- scanEolBin f src len p c
  if cont then scanEolExp fs src len p1 c1 else pure (p1, c1)

||| Scan forward until `'\n'` or EOF (without consuming `'\n'`), counting Unicode
||| scalars into `col` via an 8-byte SWAR ASCII fast path.
export
swarScanToEolIO : SourceBuf -> (pos, col : Int) -> IO (Int, Int)
swarScanToEolIO src pos col = scanEolExp sRamp22 src (sourceLen src) pos col

------------------------------------------------------------------------------
-- 8-Byte SWAR Identifier Tail Scanner (ASCII SWAR + UTF-8 > 160 Fallback)
------------------------------------------------------------------------------

-- Borrow-free 8-lane SWAR range check: high bit of each lane is 1 iff lo <= b <= hi
-- (requires all 8 bytes < 0x80).
%inline
inRangeMask64 : Bits64 -> Bits8 -> Bits8 -> Bits64
inRangeMask64 w lo hi =
  let a = w + splatByte64 (127 - hi)
      b = prim__xor_Bits64 0xffffffffffffffff (w + splatByte64 (128 - lo))
  in prim__and_Bits64 (prim__and_Bits64 a b) 0x8080808080808080

-- True iff every byte in `w` is in `[A-Z] | [a-z] | [0-9] | '_'`.
%inline
isAllIdentCore64 : Bits64 -> Bool
isAllIdentCore64 w =
  if not (isAllAscii64 w) then False
  else
    let lo  = inRangeMask64 w 97 122
        hi  = inRangeMask64 w 65 90
        dig = inRangeMask64 w 48 57
        und = inRangeMask64 w 95 95
        ok  = prim__or_Bits64 (prim__or_Bits64 lo hi) (prim__or_Bits64 dig und)
    in ok == 0x8080808080808080

%inline
isIdentTrailByte : Bool -> Bool -> Bits8 -> Bool
isIdentTrailByte allowPrime allowDash b =
     (b >= 97 && b <= 122)
  || (b >= 65 && b <= 90)
  || (b >= 48 && b <= 57)
  || b == 95
  || (allowPrime && b == 39)
  || (allowDash && b == 45)

scanIdentLeaf : SwarFuel -> SourceBuf -> Int -> Bool -> Bool -> Bool -> Int -> Int -> IO (Int, Int, Bool)
scanIdentLeaf SFZ _ _ _ _ _ p c = pure (p, c, True)
scanIdentLeaf (SFS k) src len allowPrime allowDash allowUtf8 p c =
  if p >= len then pure (p, c, False)
  else if p + 8 <= len then do
    w <- u64AtIO src p
    if isAllIdentCore64 w
      then scanIdentLeaf k src len allowPrime allowDash allowUtf8 (p + 8) (c + 8)
      else stepOne
  else stepOne
  where
    stepOne : IO (Int, Int, Bool)
    stepOne = do
      b <- byteAtIO src p
      if b < 0x80 then
        if isIdentTrailByte allowPrime allowDash b
          then scanIdentLeaf k src len allowPrime allowDash allowUtf8 (p + 1) (c + 1)
          else pure (p, c, False)
        else if allowUtf8 then do
          ok <- isUtf8Above160IO src p b
          if ok then do
            w <- utf8ScalarWidthIO src p b
            let nxt = p + w
            if nxt <= len
              then scanIdentLeaf k src len allowPrime allowDash allowUtf8 nxt (c + 1)
              else pure (len, c + 1, False)
            else pure (p, c, False)
        else pure (p, c, False)

scanIdentBin : SwarFuel -> SourceBuf -> Int -> Bool -> Bool -> Bool -> Int -> Int -> IO (Int, Int, Bool)
scanIdentBin SFZ src len ap ad au p c = scanIdentLeaf sFuel256 src len ap ad au p c
scanIdentBin (SFS k) src len ap ad au p c = do
  (p1, c1, cont) <- scanIdentBin k src len ap ad au p c
  if cont then scanIdentBin k src len ap ad au p1 c1 else pure (p1, c1, False)

scanIdentExp : List SwarFuel -> SourceBuf -> Int -> Bool -> Bool -> Bool -> Int -> Int -> IO (Int, Int)
scanIdentExp [] _ _ _ _ _ p c = pure (p, c)
scanIdentExp (f :: fs) src len ap ad au p c = do
  (p1, c1, cont) <- scanIdentBin f src len ap ad au p c
  if cont then scanIdentExp fs src len ap ad au p1 c1 else pure (p1, c1)

||| Scan identifier trailing characters via 8-byte SWAR (`[A-Za-z0-9_]`), with
||| optional `'`, `-`, and UTF-8 scalars `> 160`.
export
swarScanIdentTailIO : SourceBuf -> (pos, col : Int) ->
                      (allowPrime, allowDash, allowUtf8Above160 : Bool) ->
                      IO (Int, Int)
swarScanIdentTailIO src pos col allowPrime allowDash allowUtf8 =
  scanIdentExp sRamp22 src (sourceLen src) allowPrime allowDash allowUtf8 pos col

------------------------------------------------------------------------------
-- 8-Byte SWAR Decimal Digit Run Scanner
------------------------------------------------------------------------------

%inline
isAllDigits64 : Bits64 -> Bool
isAllDigits64 w =
  isAllAscii64 w && inRangeMask64 w 48 57 == 0x8080808080808080

scanDigLeaf : SwarFuel -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanDigLeaf SFZ _ _ p = pure (p, True)
scanDigLeaf (SFS k) src len p =
  if p >= len then pure (p, False)
  else if p + 8 <= len then do
    w <- u64AtIO src p
    if isAllDigits64 w
      then scanDigLeaf k src len (p + 8)
      else do
        b <- byteAtIO src p
        if b >= 48 && b <= 57 then scanDigLeaf k src len (p + 1) else pure (p, False)
  else do
    b <- byteAtIO src p
    if b >= 48 && b <= 57 then scanDigLeaf k src len (p + 1) else pure (p, False)

scanDigBin : SwarFuel -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanDigBin SFZ src len p = scanDigLeaf sFuel256 src len p
scanDigBin (SFS k) src len p = do
  (p1, cont) <- scanDigBin k src len p
  if cont then scanDigBin k src len p1 else pure (p1, False)

scanDigExp : List SwarFuel -> SourceBuf -> Int -> Int -> IO Int
scanDigExp [] _ _ p = pure p
scanDigExp (f :: fs) src len p = do
  (p1, cont) <- scanDigBin f src len p
  if cont then scanDigExp fs src len p1 else pure p1

||| Scan maximal run of ASCII digits (`'0'..'9'`) via 8-byte SWAR.
export
swarScanDigitsIO : SourceBuf -> (pos : Int) -> IO Int
swarScanDigitsIO src pos = scanDigExp sRamp22 src (sourceLen src) pos

------------------------------------------------------------------------------
-- 8-Byte SWAR 4-Sentinel Plain-Text Scanner (Strings & Nested Comments)
------------------------------------------------------------------------------

scanUntil4Leaf : SwarFuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 ->
                 Int -> Int -> Int -> Int -> IO (ScanPos, Bool)
scanUntil4Leaf SFZ _ _ _ _ _ _ _ p l c = pure (MkScanPos p l c, True)
scanUntil4Leaf (SFS k) src len s0 s1 s2 s3 colReset p l c =
  if p >= len then pure (MkScanPos p l c, False)
  else if p + 8 <= len then do
    w <- u64AtIO src p
    if isAllAscii64 w
       && not (hasByte64 w 10)
       && not (hasByte64 w s0)
       && not (hasByte64 w s1)
       && not (hasByte64 w s2)
       && not (hasByte64 w s3)
      then scanUntil4Leaf k src len s0 s1 s2 s3 colReset (p + 8) l (c + 8)
      else stepOne
  else stepOne
  where
    stepOne : IO (ScanPos, Bool)
    stepOne = do
      b <- byteAtIO src p
      if b == s0 || b == s1 || b == s2 || b == s3 then
        pure (MkScanPos p l c, False)
        else if b == 10 then
          scanUntil4Leaf k src len s0 s1 s2 s3 colReset (p + 1) (l + 1) colReset
        else if b < 0x80 then
          scanUntil4Leaf k src len s0 s1 s2 s3 colReset (p + 1) l (c + 1)
        else do
          w <- utf8ScalarWidthIO src p b
          let nxt = p + w
          if nxt <= len
            then scanUntil4Leaf k src len s0 s1 s2 s3 colReset nxt l (c + 1)
            else pure (MkScanPos len l (c + 1), False)

scanUntil4Bin : SwarFuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 ->
                Int -> ScanPos -> IO (ScanPos, Bool)
scanUntil4Bin SFZ src len s0 s1 s2 s3 cr (MkScanPos p l c) =
  scanUntil4Leaf sFuel256 src len s0 s1 s2 s3 cr p l c
scanUntil4Bin (SFS k) src len s0 s1 s2 s3 cr sp = do
  (sp1, cont) <- scanUntil4Bin k src len s0 s1 s2 s3 cr sp
  if cont then scanUntil4Bin k src len s0 s1 s2 s3 cr sp1 else pure (sp1, False)

scanUntil4Exp : List SwarFuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 ->
                Int -> ScanPos -> IO ScanPos
scanUntil4Exp [] _ _ _ _ _ _ _ sp = pure sp
scanUntil4Exp (f :: fs) src len s0 s1 s2 s3 cr sp = do
  (sp1, cont) <- scanUntil4Bin f src len s0 s1 s2 s3 cr sp
  if cont then scanUntil4Exp fs src len s0 s1 s2 s3 cr sp1 else pure sp1

||| Scan forward via 8-byte SWAR until EOF or any of the 4 ASCII sentinel bytes
||| `s0`, `s1`, `s2`, `s3`, tracking exact `(line, col)` across newlines and UTF-8.
export
swarScanUntil4IO : SourceBuf -> (pos, line, col, colReset : Int) ->
                   (s0, s1, s2, s3 : Bits8) -> IO ScanPos
swarScanUntil4IO src pos line col colReset s0 s1 s2 s3 =
  scanUntil4Exp sRamp22 src (sourceLen src) s0 s1 s2 s3 colReset (MkScanPos pos line col)

------------------------------------------------------------------------------
-- 8-Byte SWAR Plain String Literal Scanner (`"(\\.|.)*?"`)
------------------------------------------------------------------------------

plainStrLeaf : SwarFuel -> SourceBuf -> Int -> Int -> Int -> Int -> Int -> IO (Maybe ScanPos, Bool, ScanPos)
plainStrLeaf SFZ _ _ _ p l c = pure (Nothing, True, MkScanPos p l c)
plainStrLeaf (SFS k) src len cr p l c =
  if p >= len then pure (Nothing, False, MkScanPos p l c)
  else if p + 8 <= len then do
    w <- u64AtIO src p
    if isAllAscii64 w && not (hasByte64 w 34) && not (hasByte64 w 92) && not (hasByte64 w 10)
      then plainStrLeaf k src len cr (p + 8) l (c + 8)
      else stepOne
  else stepOne
  where
    stepOne : IO (Maybe ScanPos, Bool, ScanPos)
    stepOne = do
      b <- byteAtIO src p
      if b == 34 then -- closing '"'
        pure (Just (MkScanPos (p + 1) l (c + 1)), False, MkScanPos (p + 1) l (c + 1))
        else if b == 92 then -- '\\' + any scalar
          if p + 1 >= len then pure (Nothing, False, MkScanPos p l c)
            else do
              MkScanPos p2 l2 c2 <- stepScalarIO src (p + 1) l (c + 1) cr
              if p2 <= len
                then plainStrLeaf k src len cr p2 l2 c2
                else pure (Nothing, False, MkScanPos len l2 c2)
        else if b == 10 then
          plainStrLeaf k src len cr (p + 1) (l + 1) cr
        else if b < 0x80 then
          plainStrLeaf k src len cr (p + 1) l (c + 1)
        else do
          w <- utf8ScalarWidthIO src p b
          let nxt = p + w
          if nxt <= len
            then plainStrLeaf k src len cr nxt l (c + 1)
            else pure (Nothing, False, MkScanPos len l (c + 1))

plainStrBin : SwarFuel -> SourceBuf -> Int -> Int -> ScanPos -> IO (Maybe ScanPos, Bool, ScanPos)
plainStrBin SFZ src len cr (MkScanPos p l c) = plainStrLeaf sFuel256 src len cr p l c
plainStrBin (SFS k) src len cr sp = do
  (res, cont, sp1) <- plainStrBin k src len cr sp
  if cont then plainStrBin k src len cr sp1 else pure (res, False, sp1)

plainStrExp : List SwarFuel -> SourceBuf -> Int -> Int -> ScanPos -> IO (Maybe ScanPos)
plainStrExp [] _ _ _ _ = pure Nothing
plainStrExp (f :: fs) src len cr sp = do
  (res, cont, sp1) <- plainStrBin f src len cr sp
  if cont then plainStrExp fs src len cr sp1 else pure res

||| Scan a plain quoted string literal (`"(\\.|.)*?"`) starting at opening `'"'`
||| (`pos`), returning the position immediately after the closing `'"'`.
export
swarScanPlainStringIO : SourceBuf -> (pos, line, col, colReset : Int) -> IO (Maybe ScanPos)
swarScanPlainStringIO src pos line col colReset =
  plainStrExp sRamp22 src (sourceLen src) colReset (MkScanPos (pos + 1) line (col + 1))

------------------------------------------------------------------------------
-- Direct Zero-Alloc Radix Integer Decoder (Ignores `'_'`, Fast Int64 Path)
------------------------------------------------------------------------------

%inline
hexDigitVal : Bits8 -> Int
hexDigitVal b =
  if b >= 48 && b <= 57 then cast (b - 48)
  else if b >= 97 && b <= 102 then cast (b - 87)
  else if b >= 65 && b <= 70 then cast (b - 55)
  else (-1)

radixI64Leaf : SwarFuel -> SourceBuf -> Int -> Int64 -> Int -> Int64 -> IO Int64
radixI64Leaf SFZ _ _ _ _ acc = pure acc
radixI64Leaf (SFS k) src end base p acc =
  if p >= end then pure acc
  else do
    b <- byteAtIO src p
    if b == 95 then radixI64Leaf k src end base (p + 1) acc
      else
        let d = hexDigitVal b in
        if d >= 0 then radixI64Leaf k src end base (p + 1) (acc * base + cast d)
          else radixI64Leaf k src end base (p + 1) acc

radixBigLeaf : SwarFuel -> SourceBuf -> Int -> Integer -> Int -> Integer -> IO (Int, Integer, Bool)
radixBigLeaf SFZ _ _ _ p acc = pure (p, acc, True)
radixBigLeaf (SFS k) src end base p acc =
  if p >= end then pure (p, acc, False)
  else do
    b <- byteAtIO src p
    if b == 95 then radixBigLeaf k src end base (p + 1) acc
      else
        let d = hexDigitVal b in
        if d >= 0 then radixBigLeaf k src end base (p + 1) (acc * base + cast d)
          else radixBigLeaf k src end base (p + 1) acc

radixBigBin : SwarFuel -> SourceBuf -> Int -> Integer -> Int -> Integer -> IO (Int, Integer, Bool)
radixBigBin SFZ src end base p acc = radixBigLeaf sFuel256 src end base p acc
radixBigBin (SFS k) src end base p acc = do
  (p1, a1, cont) <- radixBigBin k src end base p acc
  if cont then radixBigBin k src end base p1 a1 else pure (p1, a1, False)

radixBigExp : List SwarFuel -> SourceBuf -> Int -> Integer -> Int -> Integer -> IO Integer
radixBigExp [] _ _ _ _ acc = pure acc
radixBigExp (f :: fs) src end base p acc = do
  (p1, a1, cont) <- radixBigBin f src end base p acc
  if cont then radixBigExp fs src end base p1 a1 else pure a1

||| Decode an unsigned integer in `base` (`2`, `8`, `10`, `16`) over UTF-8 byte
||| slice `[start, end)`, ignoring `'_'` separators. Uses an unboxed `Int64`
||| fast path whenever overflow is impossible (<= 15 bytes in base <= 16).
export
parseRadixIntIO : SourceBuf -> (start, end : Int) -> (base : Integer) -> IO Integer
parseRadixIntIO src start end base =
  let span = end - start in
  if span <= 0 then pure 0
  else if span <= 15 && base <= 16 then do
    v <- radixI64Leaf sFuel256 src end (cast base) start 0
    pure (cast v)
  else
    radixBigExp sRamp22 src end base start 0
