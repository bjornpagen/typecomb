-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Zero-cost totality and high-throughput byte/token cursor kernel (pure + HasIO,
||| strict-subset compatible with `idris-llvm` UIR lowering):
||| - Sentinel-padded immutable UTF-8 `SourceBuf` (16 trailing zero bytes so
|||   8-byte SWAR loads and +1/+2/+3 lookaheads never read past allocation)
||| - Direct `Int`-indexed `HasIO` byte/word/slice/integer readers (zero `List Char`)
||| - 8-byte SWAR whitespace, delimiter, and <= 8-byte keyword primitives
||| - Pure `String` zero-`IO` slice and decimal decoders for pure semantic actions
||| - Quantity-`0` erased `Step` progress proofs and `intRem` cursor helpers
||| - Flat `Buffer` Structure-of-Arrays `TokenTape` with sentinel `TOK_END_INPUT`
||| - `ByteSpan`, `Spanned`, and unforgeable `ValidSpan` witnesses
module Typecomb.Core.Cursor

import public Control.WellFounded
import public Data.Bits
import public Data.Buffer
import public Data.Nat
import Data.Nat.Order.Properties
import Data.String
import System.File
import System.File.Buffer
import public System.File.Error

%default total

------------------------------------------------------------------------------
-- ByteSpan & Spanned
------------------------------------------------------------------------------

||| Half-open UTF-8 byte interval `[start, end)` in a `SourceBuf`.
public export
record ByteSpan where
  constructor MkByteSpan
  start : Int
  end   : Int

public export
Eq ByteSpan where
  MkByteSpan s1 e1 == MkByteSpan s2 e2 = s1 == s2 && e1 == e2

public export
Ord ByteSpan where
  compare (MkByteSpan s1 e1) (MkByteSpan s2 e2) =
    case compare s1 s2 of
      EQ => compare e1 e2
      r  => r

public export
Show ByteSpan where
  show (MkByteSpan s e) = show s ++ ".." ++ show e

||| Length of a `ByteSpan` in bytes (clamped to `>= 0`).
public export
spanLen : ByteSpan -> Int
spanLen (MkByteSpan s e) = if e > s then e - s else 0

||| Empty zero-width span at byte offset `off`.
public export
emptySpan : Int -> ByteSpan
emptySpan off = MkByteSpan off off

||| Smallest span enclosing both `a` and `b`.
public export
mergeSpan : ByteSpan -> ByteSpan -> ByteSpan
mergeSpan (MkByteSpan s1 e1) (MkByteSpan s2 e2) =
  MkByteSpan (min s1 s2) (max e1 e2)

||| Value paired with its exact source `ByteSpan`.
public export
record Spanned (a : Type) where
  constructor MkSpanned
  span : ByteSpan
  val  : a

public export
Functor Spanned where
  map f (MkSpanned sp x) = MkSpanned sp (f x)

public export
Eq a => Eq (Spanned a) where
  MkSpanned s1 v1 == MkSpanned s2 v2 = s1 == s2 && v1 == v2

public export
Show a => Show (Spanned a) where
  show (MkSpanned sp v) = show v ++ "@" ++ show sp

------------------------------------------------------------------------------
-- Pure String Zero-IO Slice & Decimal Decoders (Native + Wasm64 Library Safe)
------------------------------------------------------------------------------

natSpanFuel : (start, end : Int) -> Nat
natSpanFuel start end = if start < end then cast (end - start) else Z

||| Pure UTF-8/character substring slice `[start, end)` (zero `IO`, zero `List Char`).
export
strSlice : String -> (start : Int) -> (end : Int) -> String
strSlice str start end =
  let len = strLength str
      s   = if start < 0 then 0 else start
      e   = if end > len then len else end
  in if e <= s then "" else strSubstr s (e - s) str

strParseInt64PosGo : List Char -> (acc : Int64) -> Int64
strParseInt64PosGo [] acc = acc
strParseInt64PosGo (ch :: cs) acc =
  let c = ord ch
  in if c >= 48 && c <= 57
       then let d : Int64 = cast (c - 48)
            in strParseInt64PosGo cs (acc * 10 + d)
       else acc

strParseInt64NegGo : List Char -> (acc : Int64) -> Int64
strParseInt64NegGo [] acc = acc
strParseInt64NegGo (ch :: cs) acc =
  let c = ord ch
  in if c >= 48 && c <= 57
       then let d : Int64 = cast (c - 48)
            in strParseInt64NegGo cs (acc * 10 - d)
       else acc

||| Pure direct decimal `Int64` decoder over `str[start..end)` (handles
||| optional leading `-`/`+` and `INT64_MIN`; zero `IO`, 100% total).
export
strParseInt64 : String -> (start : Int) -> (end : Int) -> Int64
strParseInt64 str start end =
  case fastUnpack (strSlice str start end) of
    []         => 0
    ('-' :: cs) => strParseInt64NegGo cs 0
    ('+' :: cs) => strParseInt64PosGo cs 0
    cs         => strParseInt64PosGo cs 0

strParseIntegerGo : List Char -> (acc : Integer) -> Integer
strParseIntegerGo [] acc = acc
strParseIntegerGo (ch :: cs) acc =
  let c = ord ch
  in if c >= 48 && c <= 57
       then let d : Integer = cast (c - 48)
            in strParseIntegerGo cs (acc * 10 + d)
       else acc

||| Pure direct decimal `Integer` decoder over `str[start..end)` (handles
||| optional leading `-`/`+`; zero `IO`, 100% total).
export
strParseInteger : String -> (start : Int) -> (end : Int) -> Integer
strParseInteger str start end =
  case fastUnpack (strSlice str start end) of
    []         => 0
    ('-' :: cs) => negate (strParseIntegerGo cs 0)
    ('+' :: cs) => strParseIntegerGo cs 0
    cs         => strParseIntegerGo cs 0

------------------------------------------------------------------------------
-- Sentinel-Padded Immutable SourceBuf (16 trailing 0x00 sentinel bytes)
------------------------------------------------------------------------------

sentinelPad : Int
sentinelPad = 16

||| Immutable UTF-8 input buffer with 16 trailing zero bytes (`[len .. len+15]`)
||| so 8-byte SWAR loads and short lookaheads never read uninitialized memory.
||| Constructor is module-private so every `SourceBuf` upholds the padding invariant.
export
data SourceBuf : Type where
  MkSourceBuf : (len : Int) -> (buf : Buffer) -> SourceBuf

||| Exact byte length of the source payload (excluding the 16-byte sentinel).
export %inline
sourceLen : SourceBuf -> Int
sourceLen (MkSourceBuf len _) = len

||| Read-only access to the underlying sentinel-padded `Buffer` (e.g. for zero-copy
||| UTF-8 slice hashers and interners). Callers must never mutate the returned buffer.
export %inline
sourceBuffer : SourceBuf -> Buffer
sourceBuffer (MkSourceBuf _ buf) = buf

zeroSentinel : HasIO io => Buffer -> Int -> io ()
zeroSentinel buf len = do
  setBits64 buf len 0
  setBits64 buf (len + 8) 0

allocPadded : HasIO io => Int -> io (Int, Buffer)
allocPadded rawLen =
  let len = if rawLen < 0 then 0 else rawLen
  in case !(newBuffer (len + sentinelPad)) of
       Just buf => do
         zeroSentinel buf len
         pure (len, buf)
       Nothing => do
         buf <- emptyBuffer
         pure (0, buf)

||| Copy a `String`'s UTF-8 bytes into a sentinel-padded `SourceBuf`.
export
sourceFromString : HasIO io => String -> io SourceBuf
sourceFromString str = do
  let rawLen = stringByteLength str
  (len, buf) <- allocPadded rawLen
  when (len > 0) (setString buf 0 str)
  zeroSentinel buf len
  pure (MkSourceBuf len buf)

||| Construct an empty `SourceBuf` (still allocated with the 16 zero sentinel bytes).
export
emptySourceBuf : HasIO io => io SourceBuf
emptySourceBuf = sourceFromString ""

||| Copy the first `len` bytes of `buf` into a fresh sentinel-padded `SourceBuf`.
export
sourceFromBytes : HasIO io => Buffer -> Int -> io SourceBuf
sourceFromBytes src reqLen = do
  srcCap <- rawSize src
  let clamped = if reqLen < 0 then 0 else min reqLen srcCap
  (len, dst) <- allocPadded clamped
  when (len > 0) (copyData src 0 len dst 0)
  zeroSentinel dst len
  pure (MkSourceBuf len dst)

||| Read a file directly into a sentinel-padded `SourceBuf` without intermediate
||| `String` or `List Char` conversion.
export
sourceFromFile : HasIO io => String -> io (Either FileError SourceBuf)
sourceFromFile path = do
  Right fh <- openFile path Read
    | Left err => pure (Left err)
  Right sz <- fileSize fh
    | Left err => do closeFile fh; pure (Left err)
  let rawLen = if sz < 0 then 0 else sz
  Just buf <- newBuffer (rawLen + sentinelPad)
    | Nothing => do closeFile fh; pure (Left FileReadError)
  res <- if rawLen == 0
           then pure {f = io} (Right {a = FileError} (the Int 0))
           else readBufferData fh buf 0 rawLen
  closeFile fh
  case res of
    Left err => pure (Left err)
    Right got => do
      let actual = if got < 0 then 0 else min got rawLen
      zeroSentinel buf actual
      pure (Right (MkSourceBuf actual buf))

------------------------------------------------------------------------------
-- Unforgeable ValidSpan Witness
------------------------------------------------------------------------------

||| Unforgeable witness that `0 <= start <= end <= sourceLen src`.
||| Constructor is module-private; construct via `mkValidSpan`.
export
data ValidSpan : (src : SourceBuf) -> Type where
  MkValidSpan : (span : ByteSpan) -> ValidSpan src

||| Smart constructor validating `0 <= start <= end <= sourceLen src`.
export
mkValidSpan : (src : SourceBuf) -> (start, end : Int) -> Maybe (ValidSpan src)
mkValidSpan src start end =
  if start >= 0 && start <= end && end <= sourceLen src
    then Just (MkValidSpan (MkByteSpan start end))
    else Nothing

||| Extract the underlying `ByteSpan` from a `ValidSpan`.
export
validByteSpan : ValidSpan src -> ByteSpan
validByteSpan (MkValidSpan sp) = sp

------------------------------------------------------------------------------
-- Zero-Cost Direct HasIO Byte / Word / Slice / Integer Readers
------------------------------------------------------------------------------

||| Read one byte at machine `Int` offset (single `getBits8` load).
export
byteAt : HasIO io => SourceBuf -> Int -> io Bits8
byteAt (MkSourceBuf _ buf) off = getBits8 buf off

||| Concrete `IO` byte read (zero `HasIO` dictionary passing).
export %inline
byteAtIO : SourceBuf -> Int -> IO Bits8
byteAtIO (MkSourceBuf _ buf) off = getBits8 buf off

||| Read a little-endian 16-bit word at machine `Int` offset.
export
u16At : HasIO io => SourceBuf -> Int -> io Bits16
u16At (MkSourceBuf _ buf) off = getBits16 buf off

||| Concrete `IO` little-endian 16-bit word read.
export %inline
u16AtIO : SourceBuf -> Int -> IO Bits16
u16AtIO (MkSourceBuf _ buf) off = getBits16 buf off

||| Read a little-endian 32-bit word at machine `Int` offset.
export
u32At : HasIO io => SourceBuf -> Int -> io Bits32
u32At (MkSourceBuf _ buf) off = getBits32 buf off

||| Concrete `IO` little-endian 32-bit word read.
export %inline
u32AtIO : SourceBuf -> Int -> IO Bits32
u32AtIO (MkSourceBuf _ buf) off = getBits32 buf off

||| Read a little-endian 64-bit word at machine `Int` offset.
export
u64At : HasIO io => SourceBuf -> Int -> io Bits64
u64At (MkSourceBuf _ buf) off = getBits64 buf off

||| Concrete `IO` little-endian 64-bit word read.
export %inline
u64AtIO : SourceBuf -> Int -> IO Bits64
u64AtIO (MkSourceBuf _ buf) off = getBits64 buf off

||| Materialize UTF-8 slice `[start, end)` in one `Data.Buffer.getString` call
||| (O(sliceLen), zero `List Char`).
export
sliceUtf8 : HasIO io => SourceBuf -> (start : Int) -> (end : Int) -> io String
sliceUtf8 (MkSourceBuf len buf) start end =
  let s = if start < 0 then 0 else start
      e = if end > len then len else end
  in if e <= s then pure "" else getString buf s (e - s)

||| Concrete `IO` UTF-8 slice `[start, end)` (zero `HasIO` dictionary passing).
export %inline
sliceUtf8IO : SourceBuf -> (start : Int) -> (end : Int) -> IO String
sliceUtf8IO (MkSourceBuf len buf) start end =
  let s = if start < 0 then 0 else start
      e = if end > len then len else end
  in if e <= s then pure "" else getString buf s (e - s)

||| Materialize the UTF-8 string of a certified `ValidSpan`.
export
validSliceUtf8 : HasIO io => {src : SourceBuf} -> ValidSpan src -> io String
validSliceUtf8 {src} (MkValidSpan (MkByteSpan s e)) = sliceUtf8 src s e

parseInt64PosGo : HasIO io => SourceBuf -> (pos : Int) -> (left : Nat) -> (acc : Int64) -> io Int64
parseInt64PosGo _ _ Z acc = pure acc
parseInt64PosGo src pos (S left) acc = do
  b <- byteAt src pos
  if b >= 48 && b <= 57
    then let d : Int64 = cast (b - 48)
         in parseInt64PosGo src (pos + 1) left (acc * 10 + d)
    else pure acc

parseInt64NegGo : HasIO io => SourceBuf -> (pos : Int) -> (left : Nat) -> (acc : Int64) -> io Int64
parseInt64NegGo _ _ Z acc = pure acc
parseInt64NegGo src pos (S left) acc = do
  b <- byteAt src pos
  if b >= 48 && b <= 57
    then let d : Int64 = cast (b - 48)
         in parseInt64NegGo src (pos + 1) left (acc * 10 - d)
    else pure acc

||| Direct byte-to-`Int64` decimal decoder over `[start, end)` (handles optional
||| leading `-` or `+`, including `INT64_MIN`; zero `String` allocation).
export
parseInt64Slice : HasIO io => SourceBuf -> (start : Int) -> (end : Int) -> io Int64
parseInt64Slice src start end =
  let s = if start < 0 then 0 else start
      e = min end (sourceLen src)
  in if s >= e
       then pure 0
       else do
         b0 <- byteAt src s
         if b0 == 45 -- '-'
           then parseInt64NegGo src (s + 1) (natSpanFuel (s + 1) e) 0
           else if b0 == 43 -- '+'
             then parseInt64PosGo src (s + 1) (natSpanFuel (s + 1) e) 0
             else parseInt64PosGo src s (natSpanFuel s e) 0

parseIntegerGo : HasIO io => SourceBuf -> (pos : Int) -> (left : Nat) -> (acc : Integer) -> io Integer
parseIntegerGo _ _ Z acc = pure acc
parseIntegerGo src pos (S left) acc = do
  b <- byteAt src pos
  if b >= 48 && b <= 57
    then let d : Integer = cast (b - 48)
         in parseIntegerGo src (pos + 1) left (acc * 10 + d)
    else pure acc

||| Direct byte-to-`Integer` decimal decoder over `[start, end)` (handles
||| optional leading `-` or `+`; zero `String` allocation).
export
parseIntegerSlice : HasIO io => SourceBuf -> (start : Int) -> (end : Int) -> io Integer
parseIntegerSlice src start end =
  let s = if start < 0 then 0 else start
      e = min end (sourceLen src)
  in if s >= e
       then pure 0
       else do
         b0 <- byteAt src s
         if b0 == 45 -- '-'
           then negate <$> parseIntegerGo src (s + 1) (natSpanFuel (s + 1) e) 0
           else if b0 == 43 -- '+'
             then parseIntegerGo src (s + 1) (natSpanFuel (s + 1) e) 0
             else parseIntegerGo src s (natSpanFuel s e) 0

------------------------------------------------------------------------------
-- 8-Byte SWAR Primitives
------------------------------------------------------------------------------

||| True iff any of the 8 bytes in `w` is `0x00` (Mycroft SWAR formula).
public export
hasZeroByte64 : Bits64 -> Bool
hasZeroByte64 w =
  prim__and_Bits64
    (prim__and_Bits64 (w - 0x0101010101010101) (prim__xor_Bits64 0xffffffffffffffff w))
    0x8080808080808080 /= 0

||| Broadcast one byte into all 8 lanes of a `Bits64`.
public export
splatByte64 : Bits8 -> Bits64
splatByte64 b = cast {to = Bits64} b * 0x0101010101010101

||| True iff any of the 8 bytes in `w` equals `b`.
public export
hasByte64 : Bits64 -> Bits8 -> Bool
hasByte64 w b = hasZeroByte64 (prim__xor_Bits64 w (splatByte64 b))

||| True iff all 8 bytes in `w` are ASCII (`< 0x80`).
public export
isAllAscii64 : Bits64 -> Bool
isAllAscii64 w = prim__and_Bits64 w 0x8080808080808080 == 0

||| Low-byte bitmask for `len` bytes (`0 <= len <= 8`), for use with `matchWord64`.
public export
word64Mask : (len : Int) -> Bits64
word64Mask len =
  if len <= 0 then 0
  else if len >= 8 then 0xffffffffffffffff
  else prim__shl_Bits64 1 (cast (prim__shl_Int len 3)) - 1

||| Single-load keyword/operator match for literals of length `len <= 8`.
||| Safe at any `0 <= pos <= sourceLen src` thanks to the 16-byte zero sentinel.
export
matchWord64 : HasIO io => SourceBuf -> Int -> (len : Int) -> (expected : Bits64) -> (mask : Bits64) -> io Bool
matchWord64 src pos len expected mask =
  if pos >= 0 && pos + len <= sourceLen src
    then do
      w <- u64At src pos
      pure (prim__and_Bits64 w mask == expected)
    else pure False

isAsciiSpace : Bits8 -> Bool
isAsciiSpace b = b == 32 || b == 9 || b == 10 || b == 13

chunks8 : (pos, len : Int) -> Nat
chunks8 pos len = if pos < len then cast (prim__shr_Int (len - pos) 3) else Z

skipSpacesTail : HasIO io => SourceBuf -> (len : Int) -> (pos : Int) -> (left : Nat) -> io Int
skipSpacesTail _ _ pos Z = pure pos
skipSpacesTail src len pos (S left) =
  if pos < len
    then do
      b <- byteAt src pos
      if isAsciiSpace b
        then skipSpacesTail src len (pos + 1) left
        else pure pos
    else pure pos

skipSpacesSwar : HasIO io => SourceBuf -> (len : Int) -> (pos : Int) -> (chunks : Nat) -> io Int
skipSpacesSwar src len pos Z =
  skipSpacesTail src len pos (natSpanFuel pos len)
skipSpacesSwar src len pos (S k) = do
  w <- u64At src pos
  if w == 0x2020202020202020
    then skipSpacesSwar src len (pos + 8) k
    else do
      b0 <- byteAt src pos
      if isAsciiSpace b0
        then do
          pos' <- skipSpacesTail src len (pos + 1) 7
          if pos' == pos + 8
            then skipSpacesSwar src len pos' k
            else pure pos'
        else pure pos

||| Skip ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`) from `pos` using an
||| 8-byte SWAR fast path for space runs plus a tight byte tail.
export
skipAsciiSpaces : HasIO io => SourceBuf -> Int -> io Int
skipAsciiSpaces src pos =
  let len = sourceLen src
      p0  = if pos < 0 then 0 else pos
  in if p0 >= len then pure len else skipSpacesSwar src len p0 (chunks8 p0 len)

skipUntilTail : HasIO io => SourceBuf -> Bits8 -> (len : Int) -> (pos : Int) -> (left : Nat) -> io Int
skipUntilTail _ _ _ pos Z = pure pos
skipUntilTail src target len pos (S left) =
  if pos < len
    then do
      b <- byteAt src pos
      if b /= target
        then skipUntilTail src target len (pos + 1) left
        else pure pos
    else pure pos

skipUntilSwar : HasIO io => SourceBuf -> Bits8 -> (len : Int) -> (pos : Int) -> (chunks : Nat) -> io Int
skipUntilSwar src target len pos Z =
  skipUntilTail src target len pos (natSpanFuel pos len)
skipUntilSwar src target len pos (S k) = do
  w <- u64At src pos
  if hasByte64 w target
    then skipUntilTail src target len pos 8
    else skipUntilSwar src target len (pos + 8) k

||| Scan forward from `pos` until `target` byte or end of input using 8-byte
||| SWAR `hasByte64` chunks plus a <= 8-byte tail.
export
skipUntilByte : HasIO io => SourceBuf -> Bits8 -> Int -> io Int
skipUntilByte src target pos =
  let len = sourceLen src
      p0  = if pos < 0 then 0 else pos
  in if p0 >= len then pure len else skipUntilSwar src target len p0 (chunks8 p0 len)

------------------------------------------------------------------------------
-- Quantity-0 Erased Progress / Termination Kernel for Int Cursors
------------------------------------------------------------------------------

||| Erased progress witness: `Step True rem' rem` proves strict decrease (`rem' < rem`);
||| `Step False rem' rem` permits staying at the same position (`rem' <= rem`).
public export
data Step : (c : Bool) -> (0 rem' : Nat) -> (0 rem : Nat) -> Type where
  StepSame : Step False rem rem
  StepLt   : (0 lt : LT rem' rem) -> Step c rem' rem

public export
0 stepLte : Step c lo hi -> LTE lo hi
stepLte StepSame    = reflexive
stepLte (StepLt lt) = lteSuccLeft lt

public export
0 stepLt : Step True lo hi -> LT lo hi
stepLt (StepLt lt) = lt

public export
0 ltLe : LTE lo mid -> LT mid hi -> LT lo hi
ltLe le lt = transitive (LTESucc le) lt

public export
0 stepWeaken : Step c rem' rem -> Step False rem' rem
stepWeaken StepSame    = StepSame
stepWeaken (StepLt lt) = StepLt lt

public export
0 stepAdd : {0 c1, c2 : Bool} ->
            Step c1 mid hi -> Step c2 lo mid -> Step (c1 || c2) lo hi
stepAdd StepSame    StepSame    = StepSame
stepAdd StepSame    (StepLt lt) = StepLt lt
stepAdd (StepLt lt) StepSame    = StepLt lt
stepAdd (StepLt l1) (StepLt l2) = StepLt (transitive l2 (lteSuccLeft l1))

public export
0 stepAddF : Step False mid hi -> Step True lo mid -> Step False lo hi
stepAddF StepSame    (StepLt lt) = StepLt lt
stepAddF (StepLt l1) (StepLt l2) = StepLt (transitive l2 (lteSuccLeft l1))

public export
0 stepAltL : {0 c1, c2 : Bool} -> Step c1 lo hi -> Step (c1 && c2) lo hi
stepAltL {c2 = False} StepSame    = StepSame
stepAltL {c2 = True}  StepSame    = StepSame
stepAltL              (StepLt lt) = StepLt lt

public export
0 stepAltR : {0 c1, c2 : Bool} -> Step c2 lo hi -> Step (c1 && c2) lo hi
stepAltR {c1 = False} StepSame    = StepSame
stepAltR {c1 = True}  StepSame    = StepSame
stepAltR              (StepLt lt) = StepLt lt

public export
0 stepAcc : (0 acc : Accessible LT hi) -> (0 lt : LT lo hi) -> Accessible LT lo
stepAcc (Access rec) lt = rec lo lt

public export
0 stepAccLe : (0 acc : Accessible LT hi) -> (0 le : LTE lo hi) -> Accessible LT lo
stepAccLe acc le = Access (\y, lt => stepAcc acc (transitive lt le))

public export
0 stepLtRem : {0 pos, rem, rest, n : Nat} -> pos + rem = n -> S pos + rest = n -> LT rest rem
stepLtRem {pos} {rem} {rest} before after =
  rewrite plusLeftCancel pos rem (S rest)
            (trans before (trans (sym after) (plusSuccRightSucc pos rest))) in reflexive

||| Erased remaining-element measure for an `Int` offset against a fixed `Int` bound.
public export
0 intRem : (pos, len : Int) -> Nat
intRem pos len = if pos < len then cast (len - pos) else Z

||| Machine-`Int` cursor carrying its remaining count so callers index flat
||| `Buffer`s directly via `Int` while discharging `Step`/`Accessible LT` totally.
public export
data IntCursor : (0 len : Nat) -> (0 rem : Nat) -> Type where
  MkIntCursor : (pos : Int) -> (rem : Nat) -> IntCursor len rem

||| Current machine `Int` index of an `IntCursor`.
public export
cursorPos : IntCursor len rem -> Int
cursorPos (MkIntCursor pos _) = pos

||| Construct an `IntCursor` at index 0 for a sequence of `len` elements.
public export
initCursor : (len : Int) -> IntCursor (natSpanFuel 0 len) (natSpanFuel 0 len)
initCursor len = MkIntCursor 0 (natSpanFuel 0 len)

||| Result of advancing an `IntCursor` by one slot with an erased `Step True` proof.
public export
data CursorStep : (0 len : Nat) -> (0 rem : Nat) -> Type where
  AtEnd   : CursorStep len Z
  HasNext : {0 rem' : Nat} -> (pos : Int) -> (next : IntCursor len rem') ->
            (0 step : Step True rem' rem) -> CursorStep len rem

||| Advance an `IntCursor` by 1 element if not at end, returning the current
||| machine `Int` index, the next cursor, and an erased `Step True` witness.
public export
stepCursor : IntCursor len rem -> CursorStep len rem
stepCursor (MkIntCursor _ Z) = AtEnd
stepCursor (MkIntCursor pos (S rem')) =
  HasNext pos (MkIntCursor (pos + 1) rem') (StepLt reflexive)

------------------------------------------------------------------------------
-- Packed Line/Column Coordinates: (line : Bits32) << 32 | (col : Bits32)
------------------------------------------------------------------------------

||| Pack 0-based or 1-based `(line, col)` into a single unboxed `Bits64`.
public export
packLC : (line, col : Int) -> Bits64
packLC line col =
  let hi : Bits64 = prim__shl_Bits64 (cast {to = Bits64} (the Bits32 (cast line))) 32
      lo : Bits64 = cast {to = Bits64} (the Bits32 (cast col))
  in prim__or_Bits64 hi lo

||| Unpack the line component from a packed `Bits64` line/column word.
public export
unpackLine : Bits64 -> Int
unpackLine lc =
  let i32 : Int32 = cast (the Bits32 (cast (prim__shr_Bits64 lc 32)))
  in cast i32

||| Unpack the column component from a packed `Bits64` line/column word.
public export %inline
unpackCol : Bits64 -> Int
unpackCol lc =
  let i32 : Int32 = cast (the Bits32 (cast (prim__and_Bits64 lc 0xffffffff)))
  in cast i32

||| Unpack both `(line, col)` from a packed `Bits64` line/column word.
public export %inline
unpackPos : Bits64 -> (Int, Int)
unpackPos lc = (unpackLine lc, unpackCol lc)

------------------------------------------------------------------------------
-- Flat Buffer SoA TokenTape (29 bytes/token, sentinel TOK_END_INPUT at `count`)
------------------------------------------------------------------------------

||| Sentinel 1-byte token tag stored at index `count` of every `TokenTape`.
||| User token tags occupy `0..254`, so `TOK_END_INPUT = 255` never collides.
public export
TOK_END_INPUT : Bits8
TOK_END_INPUT = 255

||| Flat Structure-of-Arrays token tape backed directly by `Data.Buffer`.
||| Slot `count` holds the sentinel `TOK_END_INPUT` (so lookahead at `count`
||| never reads out of bounds).
public export
record TokenTape where
  constructor MkTokenTape
  count   : Int
  tags    : Buffer
  aux     : Buffer
  byteOff : Buffer
  byteLen : Buffer
  startLC : Buffer
  endLC   : Buffer
  src     : SourceBuf

||| Read the 1-byte token tag at token index `i` (ZERO `Nat`, ZERO `choose`).
export
tapeTag : HasIO io => TokenTape -> Int -> io Bits8
tapeTag t i = getBits8 t.tags i

||| Read the 32-bit auxiliary payload at token index `i`.
export
tapeAux : HasIO io => TokenTape -> Int -> io Bits32
tapeAux t i = getBits32 t.aux (prim__shl_Int i 2)

||| Read the UTF-8 start byte offset at token index `i`.
export
tapeOff : HasIO io => TokenTape -> Int -> io Int
tapeOff t i = cast <$> getBits32 t.byteOff (prim__shl_Int i 2)

||| Read the UTF-8 byte length at token index `i`.
export
tapeLen : HasIO io => TokenTape -> Int -> io Int
tapeLen t i = cast <$> getBits32 t.byteLen (prim__shl_Int i 2)

||| Read the exclusive end byte offset (`tapeOff + tapeLen`) at token index `i`.
export
tapeEndOff : HasIO io => TokenTape -> Int -> io Int
tapeEndOff t i = do
  off <- tapeOff t i
  len <- tapeLen t i
  pure (off + len)

||| Read the `ByteSpan` of token index `i`.
export
tapeSpan : HasIO io => TokenTape -> Int -> io ByteSpan
tapeSpan t i = do
  off <- tapeOff t i
  len <- tapeLen t i
  pure (MkByteSpan off (off + len))

||| Read the packed start line/column `Bits64` at token index `i`.
export
tapeStartLC : HasIO io => TokenTape -> Int -> io Bits64
tapeStartLC t i = getBits64 t.startLC (prim__shl_Int i 3)

||| Read the packed end line/column `Bits64` at token index `i`.
export
tapeEndLC : HasIO io => TokenTape -> Int -> io Bits64
tapeEndLC t i = getBits64 t.endLC (prim__shl_Int i 3)

||| Read the start line number at token index `i`.
export
tapeStartLine : HasIO io => TokenTape -> Int -> io Int
tapeStartLine t i = unpackLine <$> tapeStartLC t i

||| Read the start column number at token index `i`.
export
tapeStartCol : HasIO io => TokenTape -> Int -> io Int
tapeStartCol t i = unpackCol <$> tapeStartLC t i

||| Read the end line number at token index `i`.
export
tapeEndLine : HasIO io => TokenTape -> Int -> io Int
tapeEndLine t i = unpackLine <$> tapeEndLC t i

||| Read the end column number at token index `i`.
export
tapeEndCol : HasIO io => TokenTape -> Int -> io Int
tapeEndCol t i = unpackCol <$> tapeEndLC t i

||| Materialize the UTF-8 text of token index `i` directly from `tape.src`.
export
tapeSlice : HasIO io => TokenTape -> Int -> io String
tapeSlice t i = do
  off <- tapeOff t i
  len <- tapeLen t i
  sliceUtf8 t.src off (off + len)

-- Concrete `IO` `%inline` accessors (zero `HasIO` dictionary passing; safe for
-- `0 <= i <= tape.count + 2` thanks to 3-slot `TOK_END_INPUT` sentinel padding).

export %inline
tapeTagIO : TokenTape -> Int -> IO Bits8
tapeTagIO t i = getBits8 t.tags i

export %inline
tapeAuxIO : TokenTape -> Int -> IO Bits32
tapeAuxIO t i = getBits32 t.aux (prim__shl_Int i 2)

export %inline
tapeOffIO : TokenTape -> Int -> IO Int
tapeOffIO t i = do
  v <- getBits32 t.byteOff (prim__shl_Int i 2)
  pure (cast v)

export %inline
tapeLenIO : TokenTape -> Int -> IO Int
tapeLenIO t i = do
  v <- getBits32 t.byteLen (prim__shl_Int i 2)
  pure (cast v)

export %inline
tapeStartLCIO : TokenTape -> Int -> IO Bits64
tapeStartLCIO t i = getBits64 t.startLC (prim__shl_Int i 3)

export %inline
tapeEndLCIO : TokenTape -> Int -> IO Bits64
tapeEndLCIO t i = getBits64 t.endLC (prim__shl_Int i 3)

export %inline
tapeStartColIO : TokenTape -> Int -> IO Int
tapeStartColIO t i = do
  v <- getBits64 t.startLC (prim__shl_Int i 3)
  pure (unpackCol v)

export %inline
tapeSliceIO : TokenTape -> Int -> IO String
tapeSliceIO t i = do
  off <- tapeOffIO t i
  len <- tapeLenIO t i
  sliceUtf8IO t.src off (off + len)

data AuxFuel : Type where
  AFZ : AuxFuel
  AFS : AuxFuel -> AuxFuel

mkAuxFuel : Nat -> AuxFuel
mkAuxFuel Z = AFZ
mkAuxFuel (S k) = AFS (mkAuxFuel k)

auxLeaf : AuxFuel
auxLeaf = mkAuxFuel 256

auxRamp : Nat -> AuxFuel -> List AuxFuel
auxRamp Z _ = []
auxRamp (S k) f = f :: auxRamp k (AFS f)

auxRamp22 : List AuxFuel
auxRamp22 = auxRamp 22 AFZ

mapAuxLeaf : AuxFuel -> TokenTape -> Buffer -> Int -> Int ->
             (Int -> Bits8 -> Bits32 -> Int -> Int -> IO Bits32) -> IO Int
mapAuxLeaf AFZ _ _ _ i _ = pure i
mapAuxLeaf (AFS k) tape dst cnt i f =
  if i >= cnt
    then pure i
    else do
      tag <- tapeTagIO tape i
      ax  <- tapeAuxIO tape i
      off <- tapeOffIO tape i
      len <- tapeLenIO tape i
      ax' <- f i tag ax off len
      setBits32 dst (prim__shl_Int i 2) ax'
      mapAuxLeaf k tape dst cnt (i + 1) f

mapAuxBin : AuxFuel -> TokenTape -> Buffer -> Int -> Int ->
            (Int -> Bits8 -> Bits32 -> Int -> Int -> IO Bits32) -> IO Int
mapAuxBin AFZ tape dst cnt i f = mapAuxLeaf auxLeaf tape dst cnt i f
mapAuxBin (AFS k) tape dst cnt i f = do
  i1 <- mapAuxBin k tape dst cnt i f
  if i1 >= cnt then pure i1 else mapAuxBin k tape dst cnt i1 f

mapAuxExp : List AuxFuel -> TokenTape -> Buffer -> Int -> Int ->
            (Int -> Bits8 -> Bits32 -> Int -> Int -> IO Bits32) -> IO ()
mapAuxExp [] _ _ _ _ _ = pure ()
mapAuxExp (fl :: fls) tape dst cnt i f = do
  i1 <- mapAuxBin fl tape dst cnt i f
  if i1 >= cnt then pure () else mapAuxExp fls tape dst cnt i1 f

||| Build a new `TokenTape` with rewritten `aux` entries (for zero-copy post-lex
||| identifier interning or payload indexing), sharing all other columns and
||| `src` by reference. Preserves the 3 trailing sentinel slots.
export
mapTapeAuxIO : TokenTape ->
               (Int -> Bits8 -> Bits32 -> Int -> Int -> IO Bits32) ->
               IO TokenTape
mapTapeAuxIO tape f = do
  let cnt = tape.count
  let cap = max 4 (cnt + 3)
  Just newAux <- newBuffer (prim__shl_Int cap 2)
    | Nothing => pure tape
  mapAuxExp auxRamp22 tape newAux cnt 0 f
  setBits32 newAux (prim__shl_Int cnt 2) 0
  setBits32 newAux (prim__shl_Int (cnt + 1) 2) 0
  setBits32 newAux (prim__shl_Int (cnt + 2) 2) 0
  pure (MkTokenTape cnt tape.tags newAux tape.byteOff tape.byteLen tape.startLC tape.endLC tape.src)

------------------------------------------------------------------------------
-- Mutable SoA TokenTape Builder (for single-pass DFA lexers)
------------------------------------------------------------------------------

||| Growable SoA token tape writer that guarantees the sentinel `TOK_END_INPUT`
||| is written at slot `count` upon `freezeTapeWriter`.
export
record TapeWriter where
  constructor MkTapeWriter
  wCount   : Int
  wCap     : Int
  wTags    : Buffer
  wAux     : Buffer
  wByteOff : Buffer
  wByteLen : Buffer
  wStartLC : Buffer
  wEndLC   : Buffer

allocTapeCols : HasIO io => Int -> io (Maybe (Buffer, Buffer, Buffer, Buffer, Buffer, Buffer))
allocTapeCols cap = do
  let c = if cap < 1 then 1 else cap
  Just bTags <- newBuffer c                     | Nothing => pure Nothing
  Just bAux  <- newBuffer (prim__shl_Int c 2)   | Nothing => pure Nothing
  Just bOff  <- newBuffer (prim__shl_Int c 2)   | Nothing => pure Nothing
  Just bLen  <- newBuffer (prim__shl_Int c 2)   | Nothing => pure Nothing
  Just bSLC  <- newBuffer (prim__shl_Int c 3)   | Nothing => pure Nothing
  Just bELC  <- newBuffer (prim__shl_Int c 3)   | Nothing => pure Nothing
  pure (Just (bTags, bAux, bOff, bLen, bSLC, bELC))

||| Allocate a fresh `TapeWriter` with initial slot capacity `initCap` (+3 for sentinels).
export
newTapeWriter : HasIO io => Int -> io (Maybe TapeWriter)
newTapeWriter initCap = do
  let cap = max 16 (initCap + 3)
  Just (ts, ax, bo, bl, sl, el) <- allocTapeCols cap
    | Nothing => pure Nothing
  pure (Just (MkTapeWriter 0 cap ts ax bo bl sl el))

growTapeWriter : HasIO io => TapeWriter -> io TapeWriter
growTapeWriter w = do
  let newCap = max 16 (w.wCap + w.wCap)
  Just (ts, ax, bo, bl, sl, el) <- allocTapeCols newCap
    | Nothing => pure w
  when (w.wCount > 0) $ do
    copyData w.wTags    0 w.wCount                  ts 0
    copyData w.wAux     0 (prim__shl_Int w.wCount 2) ax 0
    copyData w.wByteOff 0 (prim__shl_Int w.wCount 2) bo 0
    copyData w.wByteLen 0 (prim__shl_Int w.wCount 2) bl 0
    copyData w.wStartLC 0 (prim__shl_Int w.wCount 3) sl 0
    copyData w.wEndLC   0 (prim__shl_Int w.wCount 3) el 0
  pure (MkTapeWriter w.wCount newCap ts ax bo bl sl el)

writeSlot : HasIO io => TapeWriter -> Int -> Bits8 -> Bits32 -> Int -> Int -> Bits64 -> Bits64 -> io ()
writeSlot w i tag ax off len slc elc = do
  setBits8  w.wTags    i                    tag
  setBits32 w.wAux     (prim__shl_Int i 2)  ax
  setBits32 w.wByteOff (prim__shl_Int i 2)  (cast off)
  setBits32 w.wByteLen (prim__shl_Int i 2)  (cast len)
  setBits64 w.wStartLC (prim__shl_Int i 3)  slc
  setBits64 w.wEndLC   (prim__shl_Int i 3)  elc

||| Append one token to a `TapeWriter`, doubling capacity when needed (always
||| keeping at least 3 free slots for trailing `TOK_END_INPUT` sentinels).
export
pushTapeTok : HasIO io => TapeWriter -> (tag : Bits8) -> (aux : Bits32) ->
              (byteOff : Int) -> (byteLen : Int) ->
              (startLC : Bits64) -> (endLC : Bits64) -> io TapeWriter
pushTapeTok w0 tag ax off len slc elc = do
  w <- if w0.wCount + 3 >= w0.wCap then growTapeWriter w0 else pure w0
  writeSlot w w.wCount tag ax off len slc elc
  pure ({ wCount := w.wCount + 1 } w)

allocTapeColsIO : Int -> IO (Maybe (Buffer, Buffer, Buffer, Buffer, Buffer, Buffer))
allocTapeColsIO cap = do
  let c = if cap < 1 then 1 else cap
  Just bTags <- newBuffer c                   | Nothing => pure Nothing
  Just bAux  <- newBuffer (prim__shl_Int c 2) | Nothing => pure Nothing
  Just bOff  <- newBuffer (prim__shl_Int c 2) | Nothing => pure Nothing
  Just bLen  <- newBuffer (prim__shl_Int c 2) | Nothing => pure Nothing
  Just bSLC  <- newBuffer (prim__shl_Int c 3) | Nothing => pure Nothing
  Just bELC  <- newBuffer (prim__shl_Int c 3) | Nothing => pure Nothing
  pure (Just (bTags, bAux, bOff, bLen, bSLC, bELC))

growTapeWriterIO : TapeWriter -> IO TapeWriter
growTapeWriterIO w = do
  let newCap = max 16 (w.wCap + w.wCap)
  Just (ts, ax, bo, bl, sl, el) <- allocTapeColsIO newCap
    | Nothing => pure w
  if w.wCount > 0
    then do
      copyData w.wTags    0 w.wCount                  ts 0
      copyData w.wAux     0 (prim__shl_Int w.wCount 2) ax 0
      copyData w.wByteOff 0 (prim__shl_Int w.wCount 2) bo 0
      copyData w.wByteLen 0 (prim__shl_Int w.wCount 2) bl 0
      copyData w.wStartLC 0 (prim__shl_Int w.wCount 3) sl 0
      copyData w.wEndLC   0 (prim__shl_Int w.wCount 3) el 0
      pure (MkTapeWriter w.wCount newCap ts ax bo bl sl el)
    else pure (MkTapeWriter w.wCount newCap ts ax bo bl sl el)

%inline
writeAndBumpIO : TapeWriter -> (tag : Bits8) -> (aux : Bits32) ->
                 (byteOff : Int) -> (byteLen : Int) ->
                 (startLC : Bits64) -> (endLC : Bits64) -> IO TapeWriter
writeAndBumpIO w tag ax off len slc elc = do
  let i    = w.wCount
      off4 = prim__shl_Int i 2
      off8 = prim__shl_Int i 3
  setBits8  w.wTags    i    tag
  setBits32 w.wAux     off4 ax
  setBits32 w.wByteOff off4 (cast off)
  setBits32 w.wByteLen off4 (cast len)
  setBits64 w.wStartLC off8 slc
  setBits64 w.wEndLC   off8 elc
  pure ({ wCount := i + 1 } w)

||| Concrete `IO` token append (zero `HasIO` dictionary overhead).
export %inline
pushTapeTokIO : TapeWriter -> (tag : Bits8) -> (aux : Bits32) ->
                (byteOff : Int) -> (byteLen : Int) ->
                (startLC : Bits64) -> (endLC : Bits64) -> IO TapeWriter
pushTapeTokIO w0 tag ax off len slc elc =
  if w0.wCount + 3 >= w0.wCap
    then do
      w <- growTapeWriterIO w0
      writeAndBumpIO w tag ax off len slc elc
    else writeAndBumpIO w0 tag ax off len slc elc

||| Finalize a `TapeWriter` by writing 3 `TOK_END_INPUT` sentinels at slots
||| `count`, `count + 1`, and `count + 2` with `eofLC` and freezing into an
||| immutable `TokenTape`.
export
freezeTapeWriter : HasIO io => TapeWriter -> SourceBuf -> (eofLC : Bits64) -> io TokenTape
freezeTapeWriter w0 src eofLC = do
  w <- if w0.wCount + 3 > w0.wCap then growTapeWriter w0 else pure w0
  let eofOff = sourceLen src
  writeSlot w w.wCount       TOK_END_INPUT 0 eofOff 0 eofLC eofLC
  writeSlot w (w.wCount + 1) TOK_END_INPUT 0 eofOff 0 eofLC eofLC
  writeSlot w (w.wCount + 2) TOK_END_INPUT 0 eofOff 0 eofLC eofLC
  pure (MkTokenTape w.wCount w.wTags w.wAux w.wByteOff w.wByteLen w.wStartLC w.wEndLC src)

||| Construct an empty `TokenTape` (with 3 `TOK_END_INPUT` sentinels at slots 0..2).
export
emptyTokenTape : HasIO io => SourceBuf -> io TokenTape
emptyTokenTape src = do
  Just w <- newTapeWriter 1
    | Nothing => do
        b <- emptyBuffer
        pure (MkTokenTape 0 b b b b b b src)
  freezeTapeWriter w src (packLC 1 1)
