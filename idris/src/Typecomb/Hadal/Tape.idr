-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Bit-Exact Zero-Parse `"HDT1"` Binary Derivation Tape Verifier, Folder & Encoder.
|||
||| Wire layout (self-contained little-endian, matching `src/eval/tape.ts` and
||| `hadal/src/grammar/tape.cc` byte-for-byte):
|||   - Bytes `0..3`   : ASCII magic `"HDT1"` (`0x31544448` LE)
|||   - Bytes `4..7`   : `flags : Bits32` LE (bit 0 = 1 iff unambiguous, 0 iff ambiguous)
|||   - Bytes `8..39`  : `sha256 : 32 bytes` (four `Bits64` LE words)
|||   - Bytes `40..43` : `eventCount : Bits32` LE
|||   - Bytes `44..47` : `textByteLen : Bits32` LE
|||   - Bytes `48 .. 48 + eventCount * 16 - 1` : post-order 16-byte event records:
|||       `+0` `tagAndId : Bits32` LE (bit 31 = 0 Tok / 1 Reduce; bits 0..30 = id)
|||       `+4` `aux / branchIdx : Bits32` LE
|||       `+8` `startByte : Bits32` LE
|||       `+12` `endByte : Bits32` LE
|||   - Tail (`textByteLen` bytes) : embedded UTF-8 source bytes.
|||
||| Operates directly over `Data.Buffer` using machine `Int` byte offsets and
||| binary-split `Bits32` loops (ZERO `Nat` cursor overhead, ZERO `assert_total`,
||| ZERO `unsafePerformIO`, strict fail-closed verification).
module Typecomb.Hadal.Tape

import Data.Bits
import Data.Buffer
import Data.List
import Data.SnocList
import Data.String

%default total

--------------------------------------------------------------------------------
-- HDT1 Binary Wire Format Constants
--------------------------------------------------------------------------------

||| Little-endian ASCII `"HDT1"` magic word (`0x48, 0x44, 0x54, 0x31`).
public export
hdt1Magic : Bits32
hdt1Magic = 0x31544448

||| Fixed HDT1 header size in bytes: 4 magic + 4 flags + 32 SHA-256 + 4 eventCount + 4 textByteLen.
public export
hdt1HeaderBytes : Int
hdt1HeaderBytes = 48

||| Fixed size in bytes of each post-order HDT1 event record (4 little-endian `Bits32` words).
public export
hdt1RecordBytes : Int
hdt1RecordBytes = 16

||| Bit 0 of `flags`: 1 when the parse is unambiguous, 0 when ambiguous.
public export
hdt1FlagUnambiguous : Bits32
hdt1FlagUnambiguous = 1

||| Bit 31 of `tagAndId`: 0 = `TapeTok`, 1 = `TapeReduce`.
public export
hdt1TagMask : Bits32
hdt1TagMask = 0x80000000

||| Low 31 bits of `tagAndId`: terminal or rule identifier (`0..0x7fffffff`).
public export
hdt1IdMask : Bits32
hdt1IdMask = 0x7fffffff

public export
tapeTagTok : Bits32
tapeTagTok = 0

public export
tapeTagReduce : Bits32
tapeTagReduce = 1

--------------------------------------------------------------------------------
-- 32-Byte SHA-256 Digest (4 x Bits64 LE)
--------------------------------------------------------------------------------

||| Exact 32-byte grammar SHA-256 digest stored at header offsets `8..39`,
||| loaded as four little-endian `Bits64` words for O(1) comparison.
public export
record Sha256Digest where
  constructor MkSha256
  w0 : Bits64
  w1 : Bits64
  w2 : Bits64
  w3 : Bits64

public export
zeroSha256 : Sha256Digest
zeroSha256 = MkSha256 0 0 0 0

public export
sha256Low64 : Sha256Digest -> Bits64
sha256Low64 d = d.w0

public export
Eq Sha256Digest where
  (MkSha256 a0 a1 a2 a3) == (MkSha256 b0 b1 b2 b3) =
    a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3

public export
Ord Sha256Digest where
  compare (MkSha256 a0 a1 a2 a3) (MkSha256 b0 b1 b2 b3) =
    case compare a0 b0 of
      EQ => case compare a1 b1 of
              EQ => case compare a2 b2 of
                      EQ => compare a3 b3
                      LT => LT
                      GT => GT
              LT => LT
              GT => GT
      LT => LT
      GT => GT

hexCharOfNib : Bits8 -> Char
hexCharOfNib n =
  if n == 0 then '0'
  else if n == 1 then '1'
  else if n == 2 then '2'
  else if n == 3 then '3'
  else if n == 4 then '4'
  else if n == 5 then '5'
  else if n == 6 then '6'
  else if n == 7 then '7'
  else if n == 8 then '8'
  else if n == 9 then '9'
  else if n == 10 then 'a'
  else if n == 11 then 'b'
  else if n == 12 then 'c'
  else if n == 13 then 'd'
  else if n == 14 then 'e'
  else 'f'

hexValOfChar : Char -> Maybe Bits8
hexValOfChar c =
  let code = ord c in
  if code >= 0x30 && code <= 0x39 then Just (cast (code - 0x30))
  else if code >= 0x41 && code <= 0x46 then Just (cast (code - 0x41 + 10))
  else if code >= 0x61 && code <= 0x66 then Just (cast (code - 0x61 + 10))
  else Nothing

byteHexChars : Bits8 -> List Char -> List Char
byteHexChars b rest =
  hexCharOfNib (prim__shr_Bits8 b 4) :: hexCharOfNib (b .&. 0x0f) :: rest

word64LeToHexChars : Bits64 -> List Char -> List Char
word64LeToHexChars w rest =
  let b0 : Bits8 = cast (w .&. 0xff)
      b1 : Bits8 = cast (prim__shr_Bits64 w 8 .&. 0xff)
      b2 : Bits8 = cast (prim__shr_Bits64 w 16 .&. 0xff)
      b3 : Bits8 = cast (prim__shr_Bits64 w 24 .&. 0xff)
      b4 : Bits8 = cast (prim__shr_Bits64 w 32 .&. 0xff)
      b5 : Bits8 = cast (prim__shr_Bits64 w 40 .&. 0xff)
      b6 : Bits8 = cast (prim__shr_Bits64 w 48 .&. 0xff)
      b7 : Bits8 = cast (prim__shr_Bits64 w 56 .&. 0xff)
  in byteHexChars b0
       (byteHexChars b1
         (byteHexChars b2
           (byteHexChars b3
             (byteHexChars b4
               (byteHexChars b5
                 (byteHexChars b6
                   (byteHexChars b7 rest)))))))

||| Renders a `Sha256Digest` as a 64-character lowercase hexadecimal string
||| matching `decodeHdt1Header`'s `sha256Hex` in `src/eval/tape.ts`.
public export
sha256ToHex : Sha256Digest -> String
sha256ToHex (MkSha256 w0 w1 w2 w3) =
  pack (word64LeToHexChars w0
         (word64LeToHexChars w1
           (word64LeToHexChars w2
             (word64LeToHexChars w3 []))))

public export
Show Sha256Digest where
  show = sha256ToHex

parseByteHex : Char -> Char -> Maybe Bits8
parseByteHex hi lo =
  case (hexValOfChar hi, hexValOfChar lo) of
    (Just a, Just b) => Just (prim__shl_Bits8 a 4 .|. b)
    (Nothing, _) => Nothing
    (Just _, Nothing) => Nothing

parseWord64LeHex : List Char -> Maybe (Bits64, List Char)
parseWord64LeHex (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 ::
                  c8 :: c9 :: c10 :: c11 :: c12 :: c13 :: c14 :: c15 :: rest) =
  do b0 <- parseByteHex c0 c1
     b1 <- parseByteHex c2 c3
     b2 <- parseByteHex c4 c5
     b3 <- parseByteHex c6 c7
     b4 <- parseByteHex c8 c9
     b5 <- parseByteHex c10 c11
     b6 <- parseByteHex c12 c13
     b7 <- parseByteHex c14 c15
     let w : Bits64 =
           cast b0
           .|. prim__shl_Bits64 (cast b1) 8
           .|. prim__shl_Bits64 (cast b2) 16
           .|. prim__shl_Bits64 (cast b3) 24
           .|. prim__shl_Bits64 (cast b4) 32
           .|. prim__shl_Bits64 (cast b5) 40
           .|. prim__shl_Bits64 (cast b6) 48
           .|. prim__shl_Bits64 (cast b7) 56
     pure (w, rest)
parseWord64LeHex _ = Nothing

||| Parses a 64-character hexadecimal SHA-256 string (case-insensitive) into a
||| `Sha256Digest` matching raw byte order at HDT1 offsets `8..39`.
public export
sha256FromHex : String -> Maybe Sha256Digest
sha256FromHex s =
  do (w0, r1) <- parseWord64LeHex (unpack s)
     (w1, r2) <- parseWord64LeHex r1
     (w2, r3) <- parseWord64LeHex r2
     (w3, r4) <- parseWord64LeHex r3
     case r4 of
       [] => Just (MkSha256 w0 w1 w2 w3)
       (_ :: _) => Nothing

--------------------------------------------------------------------------------
-- Header, Event & Closed Fail-Closed Error Sums
--------------------------------------------------------------------------------

||| Decoded 48-byte `"HDT1"` binary tape header.
public export
record TapeHeader where
  constructor MkTapeHeader
  flags       : Bits32
  sha256      : Sha256Digest
  eventCount  : Bits32
  textByteLen : Bits32

public export
Eq TapeHeader where
  a == b =
    a.flags == b.flags
    && a.sha256 == b.sha256
    && a.eventCount == b.eventCount
    && a.textByteLen == b.textByteLen

public export
Show TapeHeader where
  show hdr =
    "MkTapeHeader(flags=" ++ show hdr.flags
    ++ ", sha256=" ++ show hdr.sha256
    ++ ", eventCount=" ++ show hdr.eventCount
    ++ ", textByteLen=" ++ show hdr.textByteLen ++ ")"

public export
isUnambiguous : TapeHeader -> Bool
isUnambiguous hdr = (hdr.flags .&. hdt1FlagUnambiguous) /= 0

public export
isAmbiguous : TapeHeader -> Bool
isAmbiguous hdr = (hdr.flags .&. hdt1FlagUnambiguous) == 0

public export
headerEventsEnd : TapeHeader -> Int
headerEventsEnd hdr = hdt1HeaderBytes + cast hdr.eventCount * hdt1RecordBytes

public export
headerExpectedBytes : TapeHeader -> Int
headerExpectedBytes hdr = headerEventsEnd hdr + cast hdr.textByteLen

||| One post-order 16-byte `"HDT1"` derivation tape event.
public export
data TapeEvent : Type where
  TapeTok : (terminalId : Bits32) -> (aux : Bits32) -> (startByte : Bits32) -> (endByte : Bits32) -> TapeEvent
  TapeReduce : (ruleId : Bits32) -> (branchIdx : Bits32) -> (startByte : Bits32) -> (endByte : Bits32) -> TapeEvent

public export
Eq TapeEvent where
  (TapeTok t1 a1 s1 e1) == (TapeTok t2 a2 s2 e2) =
    t1 == t2 && a1 == a2 && s1 == s2 && e1 == e2
  (TapeTok _ _ _ _) == (TapeReduce _ _ _ _) = False
  (TapeReduce _ _ _ _) == (TapeTok _ _ _ _) = False
  (TapeReduce r1 b1 s1 e1) == (TapeReduce r2 b2 s2 e2) =
    r1 == r2 && b1 == b2 && s1 == s2 && e1 == e2

public export
Show TapeEvent where
  show (TapeTok tid aux s e) =
    "TapeTok(id=" ++ show tid ++ ", aux=" ++ show aux ++ ", span=" ++ show s ++ ".." ++ show e ++ ")"
  show (TapeReduce rid bidx s e) =
    "TapeReduce(rule=" ++ show rid ++ ", branch=" ++ show bidx ++ ", span=" ++ show s ++ ".." ++ show e ++ ")"

public export
packTagAndId : TapeEvent -> Bits32
packTagAndId (TapeTok tid _ _ _) = tid .&. hdt1IdMask
packTagAndId (TapeReduce rid _ _ _) = hdt1TagMask .|. (rid .&. hdt1IdMask)

public export
unpackTapeEvent : (tagAndId : Bits32) -> (aux : Bits32) -> (startByte : Bits32) -> (endByte : Bits32) -> TapeEvent
unpackTapeEvent tagAndId aux startByte endByte =
  let ident = tagAndId .&. hdt1IdMask in
  if (tagAndId .&. hdt1TagMask) == 0
    then TapeTok ident aux startByte endByte
    else TapeReduce ident aux startByte endByte

public export
eventStartByte : TapeEvent -> Bits32
eventStartByte (TapeTok _ _ s _) = s
eventStartByte (TapeReduce _ _ s _) = s

public export
eventEndByte : TapeEvent -> Bits32
eventEndByte (TapeTok _ _ _ e) = e
eventEndByte (TapeReduce _ _ _ e) = e

||| Closed fail-closed error sum for `"HDT1"` binary tape decoding, verification,
||| slicing, folding, and encoding.
public export
data TapeError : Type where
  ErrNegativeLength : (claimed : Int) -> TapeError
  ErrLengthExceedsBuffer : (claimed : Int) -> (actual : Int) -> TapeError
  ErrTruncatedHeader : (actual : Int) -> TapeError
  ErrBadMagic : (actual : Bits32) -> TapeError
  ErrLengthMismatch : (expected : Int) -> (actual : Int) -> TapeError
  ErrHashMismatch : (expected : Sha256Digest) -> (actual : Sha256Digest) -> TapeError
  ErrAmbiguousTape : TapeError
  ErrInvalidEventSpan : (eventIndex : Int) -> (startByte : Bits32) -> (endByte : Bits32) -> (textByteLen : Bits32) -> TapeError
  ErrOutOfBoundsSlice : (startByte : Bits32) -> (endByte : Bits32) -> (textByteLen : Bits32) -> TapeError
  ErrBufferAllocFailed : (requested : Int) -> TapeError

public export
Eq TapeError where
  ErrNegativeLength a == ErrNegativeLength b = a == b
  ErrNegativeLength _ == ErrLengthExceedsBuffer _ _ = False
  ErrNegativeLength _ == ErrTruncatedHeader _ = False
  ErrNegativeLength _ == ErrBadMagic _ = False
  ErrNegativeLength _ == ErrLengthMismatch _ _ = False
  ErrNegativeLength _ == ErrHashMismatch _ _ = False
  ErrNegativeLength _ == ErrAmbiguousTape = False
  ErrNegativeLength _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrNegativeLength _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrNegativeLength _ == ErrBufferAllocFailed _ = False
  ErrLengthExceedsBuffer _ _ == ErrNegativeLength _ = False
  ErrLengthExceedsBuffer c1 a1 == ErrLengthExceedsBuffer c2 a2 = c1 == c2 && a1 == a2
  ErrLengthExceedsBuffer _ _ == ErrTruncatedHeader _ = False
  ErrLengthExceedsBuffer _ _ == ErrBadMagic _ = False
  ErrLengthExceedsBuffer _ _ == ErrLengthMismatch _ _ = False
  ErrLengthExceedsBuffer _ _ == ErrHashMismatch _ _ = False
  ErrLengthExceedsBuffer _ _ == ErrAmbiguousTape = False
  ErrLengthExceedsBuffer _ _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrLengthExceedsBuffer _ _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrLengthExceedsBuffer _ _ == ErrBufferAllocFailed _ = False
  ErrTruncatedHeader _ == ErrNegativeLength _ = False
  ErrTruncatedHeader _ == ErrLengthExceedsBuffer _ _ = False
  ErrTruncatedHeader a == ErrTruncatedHeader b = a == b
  ErrTruncatedHeader _ == ErrBadMagic _ = False
  ErrTruncatedHeader _ == ErrLengthMismatch _ _ = False
  ErrTruncatedHeader _ == ErrHashMismatch _ _ = False
  ErrTruncatedHeader _ == ErrAmbiguousTape = False
  ErrTruncatedHeader _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrTruncatedHeader _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrTruncatedHeader _ == ErrBufferAllocFailed _ = False
  ErrBadMagic _ == ErrNegativeLength _ = False
  ErrBadMagic _ == ErrLengthExceedsBuffer _ _ = False
  ErrBadMagic _ == ErrTruncatedHeader _ = False
  ErrBadMagic a == ErrBadMagic b = a == b
  ErrBadMagic _ == ErrLengthMismatch _ _ = False
  ErrBadMagic _ == ErrHashMismatch _ _ = False
  ErrBadMagic _ == ErrAmbiguousTape = False
  ErrBadMagic _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrBadMagic _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrBadMagic _ == ErrBufferAllocFailed _ = False
  ErrLengthMismatch _ _ == ErrNegativeLength _ = False
  ErrLengthMismatch _ _ == ErrLengthExceedsBuffer _ _ = False
  ErrLengthMismatch _ _ == ErrTruncatedHeader _ = False
  ErrLengthMismatch _ _ == ErrBadMagic _ = False
  ErrLengthMismatch e1 a1 == ErrLengthMismatch e2 a2 = e1 == e2 && a1 == a2
  ErrLengthMismatch _ _ == ErrHashMismatch _ _ = False
  ErrLengthMismatch _ _ == ErrAmbiguousTape = False
  ErrLengthMismatch _ _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrLengthMismatch _ _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrLengthMismatch _ _ == ErrBufferAllocFailed _ = False
  ErrHashMismatch _ _ == ErrNegativeLength _ = False
  ErrHashMismatch _ _ == ErrLengthExceedsBuffer _ _ = False
  ErrHashMismatch _ _ == ErrTruncatedHeader _ = False
  ErrHashMismatch _ _ == ErrBadMagic _ = False
  ErrHashMismatch _ _ == ErrLengthMismatch _ _ = False
  ErrHashMismatch e1 a1 == ErrHashMismatch e2 a2 = e1 == e2 && a1 == a2
  ErrHashMismatch _ _ == ErrAmbiguousTape = False
  ErrHashMismatch _ _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrHashMismatch _ _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrHashMismatch _ _ == ErrBufferAllocFailed _ = False
  ErrAmbiguousTape == ErrNegativeLength _ = False
  ErrAmbiguousTape == ErrLengthExceedsBuffer _ _ = False
  ErrAmbiguousTape == ErrTruncatedHeader _ = False
  ErrAmbiguousTape == ErrBadMagic _ = False
  ErrAmbiguousTape == ErrLengthMismatch _ _ = False
  ErrAmbiguousTape == ErrHashMismatch _ _ = False
  ErrAmbiguousTape == ErrAmbiguousTape = True
  ErrAmbiguousTape == ErrInvalidEventSpan _ _ _ _ = False
  ErrAmbiguousTape == ErrOutOfBoundsSlice _ _ _ = False
  ErrAmbiguousTape == ErrBufferAllocFailed _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrNegativeLength _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrLengthExceedsBuffer _ _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrTruncatedHeader _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrBadMagic _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrLengthMismatch _ _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrHashMismatch _ _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrAmbiguousTape = False
  ErrInvalidEventSpan i1 s1 e1 l1 == ErrInvalidEventSpan i2 s2 e2 l2 =
    i1 == i2 && s1 == s2 && e1 == e2 && l1 == l2
  ErrInvalidEventSpan _ _ _ _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrInvalidEventSpan _ _ _ _ == ErrBufferAllocFailed _ = False
  ErrOutOfBoundsSlice _ _ _ == ErrNegativeLength _ = False
  ErrOutOfBoundsSlice _ _ _ == ErrLengthExceedsBuffer _ _ = False
  ErrOutOfBoundsSlice _ _ _ == ErrTruncatedHeader _ = False
  ErrOutOfBoundsSlice _ _ _ == ErrBadMagic _ = False
  ErrOutOfBoundsSlice _ _ _ == ErrLengthMismatch _ _ = False
  ErrOutOfBoundsSlice _ _ _ == ErrHashMismatch _ _ = False
  ErrOutOfBoundsSlice _ _ _ == ErrAmbiguousTape = False
  ErrOutOfBoundsSlice _ _ _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrOutOfBoundsSlice s1 e1 l1 == ErrOutOfBoundsSlice s2 e2 l2 =
    s1 == s2 && e1 == e2 && l1 == l2
  ErrOutOfBoundsSlice _ _ _ == ErrBufferAllocFailed _ = False
  ErrBufferAllocFailed _ == ErrNegativeLength _ = False
  ErrBufferAllocFailed _ == ErrLengthExceedsBuffer _ _ = False
  ErrBufferAllocFailed _ == ErrTruncatedHeader _ = False
  ErrBufferAllocFailed _ == ErrBadMagic _ = False
  ErrBufferAllocFailed _ == ErrLengthMismatch _ _ = False
  ErrBufferAllocFailed _ == ErrHashMismatch _ _ = False
  ErrBufferAllocFailed _ == ErrAmbiguousTape = False
  ErrBufferAllocFailed _ == ErrInvalidEventSpan _ _ _ _ = False
  ErrBufferAllocFailed _ == ErrOutOfBoundsSlice _ _ _ = False
  ErrBufferAllocFailed a == ErrBufferAllocFailed b = a == b

public export
Show TapeError where
  show (ErrNegativeLength n) = "ErrNegativeLength(" ++ show n ++ ")"
  show (ErrLengthExceedsBuffer claimed actual) =
    "ErrLengthExceedsBuffer(claimed=" ++ show claimed ++ ", actual=" ++ show actual ++ ")"
  show (ErrTruncatedHeader actual) = "ErrTruncatedHeader(actual=" ++ show actual ++ ")"
  show (ErrBadMagic actual) = "ErrBadMagic(" ++ show actual ++ ")"
  show (ErrLengthMismatch expected actual) =
    "ErrLengthMismatch(expected=" ++ show expected ++ ", actual=" ++ show actual ++ ")"
  show (ErrHashMismatch expected actual) =
    "ErrHashMismatch(expected=" ++ show expected ++ ", actual=" ++ show actual ++ ")"
  show ErrAmbiguousTape = "ErrAmbiguousTape"
  show (ErrInvalidEventSpan idx s e len) =
    "ErrInvalidEventSpan(index=" ++ show idx ++ ", span=" ++ show s ++ ".." ++ show e ++ ", textLen=" ++ show len ++ ")"
  show (ErrOutOfBoundsSlice s e len) =
    "ErrOutOfBoundsSlice(span=" ++ show s ++ ".." ++ show e ++ ", textLen=" ++ show len ++ ")"
  show (ErrBufferAllocFailed n) = "ErrBufferAllocFailed(requested=" ++ show n ++ ")"

--------------------------------------------------------------------------------
-- Validated Tape Witness (Strictly Private Constructor)
--------------------------------------------------------------------------------

||| Opaque, bounds-verified `"HDT1"` binary derivation tape witness.
||| Its constructor is private: external code can only obtain a `ValidTape`
||| through `verifyTape` (or `verifyTapeUncheckedHash`), which guarantees
||| valid magic, exact byte length, buffer containment, and in-bounds spans
||| for every post-order event record.
export
data ValidTape : Type where
  MkValidTape : (buf : Buffer)
             -> (byteLen : Int)
             -> (header : TapeHeader)
             -> (eventsEnd : Int)
             -> ValidTape

export
tapeHeader : ValidTape -> TapeHeader
tapeHeader (MkValidTape _ _ hdr _) = hdr

export
tapeByteLen : ValidTape -> Int
tapeByteLen (MkValidTape _ len _ _) = len

export
tapeEventsEnd : ValidTape -> Int
tapeEventsEnd (MkValidTape _ _ _ end) = end

export
tapeIsUnambiguous : ValidTape -> Bool
tapeIsUnambiguous vt = isUnambiguous (tapeHeader vt)

export
tapeIsAmbiguous : ValidTape -> Bool
tapeIsAmbiguous vt = isAmbiguous (tapeHeader vt)

--------------------------------------------------------------------------------
-- Zero-Nat-Cursor Binary-Split Loop Driver over Machine Int Offsets
--------------------------------------------------------------------------------

||| Executes `step idx off acc` strictly `n` times for any unsigned `n : Bits32`
||| with sequential machine `Int` indices `0..n-1` and byte offsets
||| `off, off + 16, ...`. Terminates structurally on `bits : Nat` (max depth 32,
||| ZERO `Nat` cursor conversion or per-iteration `Nat` decrement).
repeatRecordsBits32 : HasIO io =>
                      (bits : Nat) ->
                      (n : Bits32) ->
                      (idx : Int) ->
                      (off : Int) ->
                      acc ->
                      (Int -> Int -> acc -> io (Either err acc)) ->
                      io (Either err (Int, Int, acc))
repeatRecordsBits32 Z n idx off acc step =
  if n == 0 then pure (Right (idx, off, acc))
  else do
    Right acc1 <- step idx off acc
      | Left e => pure (Left e)
    pure (Right (idx + 1, off + hdt1RecordBytes, acc1))
repeatRecordsBits32 (S b) n idx off acc step =
  if n == 0 then pure (Right (idx, off, acc))
  else if n == 1 then do
    Right acc1 <- step idx off acc
      | Left e => pure (Left e)
    pure (Right (idx + 1, off + hdt1RecordBytes, acc1))
  else do
    let half = prim__shr_Bits32 n 1
    Right (idx1, off1, acc1) <- repeatRecordsBits32 b half idx off acc step
      | Left e => pure (Left e)
    Right (idx2, off2, acc2) <- repeatRecordsBits32 b half idx1 off1 acc1 step
      | Left e => pure (Left e)
    if (n .&. 1) == 0
      then pure (Right (idx2, off2, acc2))
      else do
        Right acc3 <- step idx2 off2 acc2
          | Left e => pure (Left e)
        pure (Right (idx2 + 1, off2 + hdt1RecordBytes, acc3))

readEventAt : HasIO io => Buffer -> Int -> io TapeEvent
readEventAt buf off = do
  tagAndId  <- getBits32 buf off
  aux       <- getBits32 buf (off + 4)
  startByte <- getBits32 buf (off + 8)
  endByte   <- getBits32 buf (off + 12)
  pure (unpackTapeEvent tagAndId aux startByte endByte)

--------------------------------------------------------------------------------
-- Header Decoding & Fail-Closed Tape Verification
--------------------------------------------------------------------------------

||| Decodes and strictly bounds-checks the 48-byte `"HDT1"` header and total
||| payload byte length (`48 + eventCount * 16 + textByteLen == len`).
export
decodeHeader : HasIO io => Buffer -> Int -> io (Either TapeError TapeHeader)
decodeHeader buf len =
  if len < 0 then pure (Left (ErrNegativeLength len))
  else do
    actualSize <- rawSize buf
    if len > actualSize
      then pure (Left (ErrLengthExceedsBuffer len actualSize))
      else if len < hdt1HeaderBytes
        then pure (Left (ErrTruncatedHeader len))
        else do
          magic <- getBits32 buf 0
          if magic /= hdt1Magic
            then pure (Left (ErrBadMagic magic))
            else do
              flags       <- getBits32 buf 4
              sha0        <- getBits64 buf 8
              sha1        <- getBits64 buf 16
              sha2        <- getBits64 buf 24
              sha3        <- getBits64 buf 32
              eventCount  <- getBits32 buf 40
              textByteLen <- getBits32 buf 44
              let hdr = MkTapeHeader flags (MkSha256 sha0 sha1 sha2 sha3) eventCount textByteLen
              let expected = headerExpectedBytes hdr
              if len /= expected
                then pure (Left (ErrLengthMismatch expected len))
                else pure (Right hdr)

verifyAllEventSpans : HasIO io => Buffer -> TapeHeader -> io (Either TapeError ())
verifyAllEventSpans buf hdr = do
  res <- repeatRecordsBits32 31 hdr.eventCount 0 hdt1HeaderBytes () $ \idx, off, () => do
    startByte <- getBits32 buf (off + 8)
    endByte   <- getBits32 buf (off + 12)
    if startByte > endByte || endByte > hdr.textByteLen
      then pure (Left (ErrInvalidEventSpan idx startByte endByte hdr.textByteLen))
      else pure (Right ())
  case res of
    Left err => pure (Left err)
    Right _ => pure (Right ())

||| Verifies magic, exact byte length, buffer containment, and every event's
||| span bounds without checking `sha256` against an expected digest.
export
verifyTapeUncheckedHash : HasIO io => Buffer -> Int -> io (Either TapeError ValidTape)
verifyTapeUncheckedHash buf len = do
  Right hdr <- decodeHeader buf len
    | Left err => pure (Left err)
  Right () <- verifyAllEventSpans buf hdr
    | Left err => pure (Left err)
  pure (Right (MkValidTape buf len hdr (headerEventsEnd hdr)))

||| Strict fail-closed `"HDT1"` tape verifier: validates magic, buffer bounds,
||| exact length, full 256-bit cryptographic grammar SHA-256 digest, and every
||| event's byte span `[startByte, endByte] ⊆ [0, textByteLen]`.
export
verifyTape : HasIO io => (expectedSha256 : Sha256Digest) -> Buffer -> Int -> io (Either TapeError ValidTape)
verifyTape expectedSha256 buf len = do
  Right hdr <- decodeHeader buf len
    | Left err => pure (Left err)
  if hdr.sha256 /= expectedSha256
    then pure (Left (ErrHashMismatch expectedSha256 hdr.sha256))
    else do
      Right () <- verifyAllEventSpans buf hdr
        | Left err => pure (Left err)
      pure (Right (MkValidTape buf len hdr (headerEventsEnd hdr)))

--------------------------------------------------------------------------------
-- Embedded UTF-8 Text Extraction & Single-Pass Zero-Parse Folding
--------------------------------------------------------------------------------

||| Extracts the full embedded UTF-8 source text from the tail of a verified tape.
export
extractText : HasIO io => ValidTape -> io String
extractText (MkValidTape buf _ hdr eventsEnd) =
  let n : Int = cast hdr.textByteLen in
  if n == 0 then pure ""
  else getString buf eventsEnd n

||| Bounds-checked O(sliceLen) extraction of `[startByte, endByte)` from the
||| embedded UTF-8 source tail of a verified tape.
export
extractSpanText : HasIO io => ValidTape -> (startByte : Bits32) -> (endByte : Bits32) -> io (Either TapeError String)
extractSpanText (MkValidTape buf _ hdr eventsEnd) startByte endByte =
  if startByte > endByte || endByte > hdr.textByteLen
    then pure (Left (ErrOutOfBoundsSlice startByte endByte hdr.textByteLen))
    else
      let sliceLen : Int = cast (endByte - startByte) in
      if sliceLen == 0 then pure (Right "")
      else do
        s <- getString buf (eventsEnd + cast startByte) sliceLen
        pure (Right s)

||| Single linear zero-parse pass over an unambiguous `ValidTape`, folding each
||| post-order `TapeEvent` directly into `acc` without allocating intermediate
||| event lists. Refuses ambiguous tapes fail-closed with `ErrAmbiguousTape`.
export
foldTape : HasIO io =>
           ValidTape ->
           (init : acc) ->
           (step : acc -> TapeEvent -> io (Either err acc)) ->
           io (Either (Either TapeError err) acc)
foldTape (MkValidTape buf _ hdr _) init step =
  if isAmbiguous hdr then pure (Left (Left ErrAmbiguousTape))
  else do
    res <- repeatRecordsBits32 31 hdr.eventCount 0 hdt1HeaderBytes init $ \_, off, acc => do
      ev <- readEventAt buf off
      r <- step acc ev
      case r of
        Left e => pure (Left (Right e))
        Right acc' => pure (Right acc')
    case res of
      Left e => pure (Left e)
      Right (_, _, finalAcc) => pure (Right finalAcc)

||| Single linear zero-parse pass with a pure fallible step callback.
export
foldTapePure : HasIO io =>
               ValidTape ->
               (init : acc) ->
               (step : acc -> TapeEvent -> Either err acc) ->
               io (Either (Either TapeError err) acc)
foldTapePure vt init step = foldTape vt init (\acc, ev => pure (step acc ev))

||| Single linear zero-parse pass with a pure infallible step callback.
export
foldTapeEvents : HasIO io =>
                 ValidTape ->
                 (init : acc) ->
                 (step : acc -> TapeEvent -> acc) ->
                 io (Either TapeError acc)
foldTapeEvents (MkValidTape buf _ hdr _) init step =
  if isAmbiguous hdr then pure (Left ErrAmbiguousTape)
  else do
    res <- repeatRecordsBits32 31 hdr.eventCount 0 hdt1HeaderBytes init $ \_, off, acc => do
      ev <- readEventAt buf off
      pure (Right {a = TapeError} (step acc ev))
    case res of
      Left e => pure (Left e)
      Right (_, _, finalAcc) => pure (Right finalAcc)

||| Decodes all post-order events of a `ValidTape` in order (for testing and
||| inspection; succeeds on both unambiguous and ambiguous validated tapes).
export
decodeEvents : HasIO io => ValidTape -> io (Either TapeError (List TapeEvent))
decodeEvents (MkValidTape buf _ hdr _) = do
  res <- repeatRecordsBits32 31 hdr.eventCount 0 hdt1HeaderBytes (the (SnocList TapeEvent) [<]) $ \_, off, snoc => do
    ev <- readEventAt buf off
    pure (Right {a = TapeError} (snoc :< ev))
  case res of
    Left e => pure (Left e)
    Right (_, _, snoc) => pure (Right (snoc <>> []))

--------------------------------------------------------------------------------
-- Bit-Exact HDT1 Binary Tape Encoder (for Round-Trip & TS<->Idris Parity)
--------------------------------------------------------------------------------

writeEventAt : HasIO io => Buffer -> Int -> TapeEvent -> io ()
writeEventAt buf off (TapeTok tid aux startByte endByte) = do
  setBits32 buf off (tid .&. hdt1IdMask)
  setBits32 buf (off + 4) aux
  setBits32 buf (off + 8) startByte
  setBits32 buf (off + 12) endByte
writeEventAt buf off (TapeReduce rid bidx startByte endByte) = do
  setBits32 buf off (hdt1TagMask .|. (rid .&. hdt1IdMask))
  setBits32 buf (off + 4) bidx
  setBits32 buf (off + 8) startByte
  setBits32 buf (off + 12) endByte

writeEventsGo : HasIO io => Buffer -> Int -> List TapeEvent -> io ()
writeEventsGo _ _ [] = pure ()
writeEventsGo buf off (ev :: rest) = do
  writeEventAt buf off ev
  writeEventsGo buf (off + hdt1RecordBytes) rest

||| Encodes a self-contained `"HDT1"` binary tape from header metadata,
||| post-order events, and an embedded UTF-8 source byte `Buffer`.
||| Always writes the exact actual `eventCount` and `textByteLen` into offsets
||| `40..47` so the emitted binary tape is self-consistent by construction.
export
encodeTapeChecked : HasIO io => TapeHeader -> List TapeEvent -> Buffer -> io (Either TapeError (Buffer, Int))
encodeTapeChecked hdr events textBuf = do
  textLen <- rawSize textBuf
  let safeTextLen : Int = if textLen < 0 then 0 else textLen
  let evCountInt : Int = cast (length events)
  let eventsEnd : Int = hdt1HeaderBytes + evCountInt * hdt1RecordBytes
  let totalBytes : Int = eventsEnd + safeTextLen
  Just outBuf <- newBuffer totalBytes
    | Nothing => pure (Left (ErrBufferAllocFailed totalBytes))
  setBits32 outBuf 0 hdt1Magic
  setBits32 outBuf 4 hdr.flags
  setBits64 outBuf 8 hdr.sha256.w0
  setBits64 outBuf 16 hdr.sha256.w1
  setBits64 outBuf 24 hdr.sha256.w2
  setBits64 outBuf 32 hdr.sha256.w3
  setBits32 outBuf 40 (cast evCountInt)
  setBits32 outBuf 44 (cast safeTextLen)
  writeEventsGo outBuf hdt1HeaderBytes events
  if safeTextLen > 0
    then copyData textBuf 0 safeTextLen outBuf eventsEnd
    else pure ()
  pure (Right (outBuf, totalBytes))

||| Encodes a self-contained `"HDT1"` binary tape into a freshly allocated
||| `Buffer`, returning `(buf, byteLen)`.
export
encodeTape : TapeHeader -> List TapeEvent -> Buffer -> IO (Buffer, Int)
encodeTape hdr events textBuf = do
  Right res <- encodeTapeChecked hdr events textBuf
    | Left _ => do
        empty <- emptyBuffer
        pure (empty, 0)
  pure res

||| Encodes a self-contained `"HDT1"` binary tape directly from a UTF-8 `String`.
export
encodeTapeText : HasIO io => (flags : Bits32) -> (sha256 : Sha256Digest) -> List TapeEvent -> String -> io (Either TapeError (Buffer, Int))
encodeTapeText flags sha256 events text = do
  let textLen = stringByteLength text
  let safeTextLen : Int = if textLen < 0 then 0 else textLen
  Just textBuf <- newBuffer safeTextLen
    | Nothing => pure (Left (ErrBufferAllocFailed safeTextLen))
  if safeTextLen > 0
    then setString textBuf 0 text
    else pure ()
  let hdr = MkTapeHeader flags sha256 (cast (length events)) (cast safeTextLen)
  encodeTapeChecked hdr events textBuf
