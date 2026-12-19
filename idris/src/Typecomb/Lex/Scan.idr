-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| High-throughput flat-`Buffer` SWAR byte-DFA scanner, single-token pull lexer,
||| batch SoA `TokenTape` builder, and multi-mode stateful lexer.
|||
||| Architecture:
||| - `FastDfaBuf nTok`: flat `Data.Buffer` tables built once from `CompiledDfa`,
|||   including pre-multiplied `Int32` row offsets (`transOff`), fused 1-load
|||   64-bit transition+metadata entries (`transPack`), 256-byte `classLut`,
|||   per-state `SWAR` self-loop parameters, and a 256-entry lead-byte
|||   `fastLitMap` for single-load `<= 8`-byte `hasOutgoing == False` literals.
||| - 8-byte SWAR self-loop accelerators (`swarSkipSpace`, `swarSkipRange`,
|||   `swarSkipRangeExcept`, `swarSkipIdent`, `swarSkipBitSet`) using borrow-free
|||   64-bit arithmetic and zero-`Nat` tail-recursive `Fuel` loops.
||| - Single-token pull lexing (`scanNextToken`) with per-state lazy Reps (1998)
|||   failure memoization (`LazyRepsMemo`): zero allocation on normal inputs,
|||   guaranteed worst-case O(n) on pathological non-accepting cycle backtracks.
||| - Zero-allocation-per-token batch SoA `TokenTape` emission (`lexToTape`,
|||   `lexStringToTape`) using register-resident tail-recursive inner loops and
|||   portable `getBits64`/`setBits64` + byte-tail buffer resizing (zero `copyData`).
||| - Closed multi-mode stateful lexer (`MultiModeSpec`, `lexMultiModeToTape`)
|||   with explicit delimiter stack reporting exact `UnclosedDelimiter` spans.
module Typecomb.Lex.Scan

import Data.Bits
import Data.Buffer
import Data.Fin
import Data.IOArray.Prims
import Data.List
import Data.Maybe
import Data.Vect
import Typecomb.Compile.Graph
import Typecomb.Core.BitMask
import Typecomb.Core.Cursor
import Typecomb.Core.Error
import Typecomb.Core.Finite
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx

%default total

------------------------------------------------------------------------------
-- Zero-BigInt Structural Fuel for Tail-Recursive & Binary-Split Total Loops
------------------------------------------------------------------------------

-- Algebraic structural fuel eliminates every `idris_rt_big_cmp` / `idris_rt_big_pred`
-- call inside hot loops while keeping structural totality transparent for both
-- upstream Idris 2 (`--total -Werror`) and `idris-llvm --total`.
data Fuel : Type where
  FZ0 : Fuel
  FS0 : Fuel -> Fuel

mkFuel : Nat -> Fuel
mkFuel Z = FZ0
mkFuel (S k) = FS0 (mkFuel k)

mkRamp : Nat -> Fuel -> List Fuel
mkRamp Z _ = []
mkRamp (S k) f = f :: mkRamp k (FS0 f)

fuel7 : Fuel
fuel7 = mkFuel 7

fuel8 : Fuel
fuel8 = mkFuel 8

fuel28 : Fuel
fuel28 = mkFuel 28

-- Tail-recursive 256-step inner leaf budget (compiled to a single ARM64 loop
-- with zero stack pushes, zero RC churn, and scalars kept in CPU registers!).
fuel256 : Fuel
fuel256 = mkFuel 256

fuel1024 : Fuel
fuel1024 = mkFuel 1024

-- With a 256-step tail-recursive leaf:
--   `ramp22` covers 256 * (2^22 - 1) > 1.07 billion tokens/steps.
--   `ramp20` with 8-byte SWAR steps covers 256 * 8 * (2^20 - 1) > 2.14 GB.
ramp22 : List Fuel
ramp22 = mkRamp 22 FZ0

ramp20 : List Fuel
ramp20 = mkRamp 20 FZ0

------------------------------------------------------------------------------
-- SWAR Tag Constants & Flat Buffer-Backed FastDfaBuf
------------------------------------------------------------------------------

public export
SWAR_NONE : Bits8
SWAR_NONE = 0

public export
SWAR_SPACE : Bits8
SWAR_SPACE = 1

public export
SWAR_RANGE : Bits8
SWAR_RANGE = 2

public export
SWAR_RANGE_EXCEPT : Bits8
SWAR_RANGE_EXCEPT = 3

public export
SWAR_IDENT : Bits8
SWAR_IDENT = 4

public export
SWAR_BITSET : Bits8
SWAR_BITSET = 5

-- Extended fast-lead dispatch tags stored in `fastLitMap` (0 = general DFA,
-- 1..8 = terminal ConstLiteral of length 1..8, 0x80..0x84 = derived DFA fast paths).
FAST_SKIP_BYTE : Bits8
FAST_SKIP_BYTE = 0x80

FAST_SKIP_LF : Bits8
FAST_SKIP_LF = 0x81

FAST_DELIM_STR : Bits8
FAST_DELIM_STR = 0x82

FAST_ACC_RANGE : Bits8
FAST_ACC_RANGE = 0x83

FAST_ACC_IDENT : Bits8
FAST_ACC_IDENT = 0x84

SPACE_BIT_SP : Bits8
SPACE_BIT_SP = 0x01 -- 0x20 ' '

SPACE_BIT_TAB : Bits8
SPACE_BIT_TAB = 0x02 -- 0x09 '\t'

SPACE_BIT_LF : Bits8
SPACE_BIT_LF = 0x04 -- 0x0a '\n'

SPACE_BIT_VT : Bits8
SPACE_BIT_VT = 0x08 -- 0x0b '\v'

SPACE_BIT_FF : Bits8
SPACE_BIT_FF = 0x10 -- 0x0c '\f'

SPACE_BIT_CR : Bits8
SPACE_BIT_CR = 0x20 -- 0x0d '\r'

ASCII_SPACE_MASK : Bits8
ASCII_SPACE_MASK = 0x27 -- ' ' | '\t' | '\n' | '\r'

-- Bit-level layout of fused 64-bit `transPack` entry:
--   0           => dead transition
--   bit 0       => 1 (live marker)
--   bit 1       => isAccepting
--   bit 2       => isSkip
--   bit 3       => inNonAccCycle
--   bits 4..7   => swarTag (0..5)
--   bits 8..23  => nextState (0..32767)
--   bits 24..47 => nextOff = nextState * nClasses (0..8,388,352)
--   bits 48..63 => acceptKind (0..32767 when accepting, 0xffff otherwise)

||| Flat `Data.Buffer`-backed DFA scanner tables compiled once from a
||| `CompiledDfa nTok`. Every hot-loop lookup is a single `Int`-indexed
||| buffer load with zero multiplication and zero `Nat` cursor arithmetic.
public export
record FastDfaBuf (nTok : Nat) where
  constructor MkFastDfaBuf
  nStates        : Int
  nClasses       : Int
  startState     : Int
  startOff       : Int
  hasNonAccCycle : Bool
  nCycleStates   : Int
  hasFastLit     : Bool
  classLut       : Buffer  -- 256 bytes: byte -> equiv class
  transOff       : Buffer  -- nStates * nClasses * 4 bytes: Int32 (nextState * nClasses, or -1)
  transPack      : Buffer  -- nStates * nClasses * 8 bytes: Bits64 fused transition + target meta
  acceptKind     : Buffer  -- nStates * 2 bytes: Int16 (-1 or winning TokId)
  acceptIsSkip   : Buffer  -- nStates bytes: Bits8 (0/1)
  inNonAccCycle  : Buffer  -- nStates bytes: Bits8 (0/1)
  cycleIdx       : Buffer  -- nStates * 2 bytes: Int16 (-1 or dense 0..nCycleStates-1)
  swarTag        : Buffer  -- nStates bytes: Bits8 (0..5)
  swarP0         : Buffer  -- nStates bytes: Bits8
  swarP1         : Buffer  -- nStates bytes: Bits8
  swarP2         : Buffer  -- nStates bytes: Bits8
  swarP3         : Buffer  -- nStates bytes: Bits8 (255 = unused)
  swarBsLo       : Buffer  -- nStates * 8 bytes: Bits64 (ASCII 0..63 mask, bit 10 cleared)
  swarBsHi       : Buffer  -- nStates * 8 bytes: Bits64 (ASCII 64..127 mask)
  fastLitMap     : Buffer  -- 256 bytes: Bits8 (0 = none, 1..8 = literal byte length)
  fastLitTok     : Buffer  -- 256 * 4 bytes: Bits32 (tokId | (isSkip << 16))
  fastLitWord    : Buffer  -- 256 * 8 bytes: Bits64 (packed little-endian literal bytes)
  fastLitMask    : Buffer  -- 256 * 8 bytes: Bits64 (word mask for literal length)

------------------------------------------------------------------------------
-- Portable Buffer Zeroing & Resizing (Zero `copyData`, Zero `Nat` Cursors)
------------------------------------------------------------------------------

zeroWords64Bin : HasIO io => Fuel -> (n : Bits32) -> (off : Int) -> Buffer -> io Int
zeroWords64Bin FZ0 n off buf =
  if n == 0
    then pure off
    else do
      setBits64 buf off 0
      pure (off + 8)
zeroWords64Bin (FS0 b) n off buf =
  if n == 0
    then pure off
    else if n == 1
      then do
        setBits64 buf off 0
        pure (off + 8)
      else do
        let half = prim__shr_Bits32 n 1
        off1 <- zeroWords64Bin b half off buf
        off2 <- zeroWords64Bin b half off1 buf
        if prim__and_Bits32 n 1 == 0
          then pure off2
          else do
            setBits64 buf off2 0
            pure (off2 + 8)

zeroTailBytes : HasIO io => Fuel -> (off : Int) -> (end : Int) -> Buffer -> io ()
zeroTailBytes FZ0 _ _ _ = pure ()
zeroTailBytes (FS0 k) off end buf =
  if off < end
    then do
      setBits8 buf off 0
      zeroTailBytes k (off + 1) end buf
    else pure ()

zeroBufBytes : HasIO io => Buffer -> (nBytes : Int) -> io ()
zeroBufBytes buf nBytes =
  if nBytes <= 0
    then pure ()
    else do
      let fullWords = prim__shr_Int nBytes 3
      endW <- zeroWords64Bin fuel28 (cast fullWords) 0 buf
      zeroTailBytes fuel7 endW nBytes buf

copyWords64Bin : HasIO io => Fuel -> (n : Bits32) -> (off : Int) -> Buffer -> Buffer -> io Int
copyWords64Bin FZ0 n off src dst =
  if n == 0
    then pure off
    else do
      w <- getBits64 src off
      setBits64 dst off w
      pure (off + 8)
copyWords64Bin (FS0 b) n off src dst =
  if n == 0
    then pure off
    else if n == 1
      then do
        w <- getBits64 src off
        setBits64 dst off w
        pure (off + 8)
      else do
        let half = prim__shr_Bits32 n 1
        off1 <- copyWords64Bin b half off src dst
        off2 <- copyWords64Bin b half off1 src dst
        if prim__and_Bits32 n 1 == 0
          then pure off2
          else do
            w <- getBits64 src off2
            setBits64 dst off2 w
            pure (off2 + 8)

copyTailBytes : HasIO io => Fuel -> (off : Int) -> (end : Int) -> Buffer -> Buffer -> io ()
copyTailBytes FZ0 _ _ _ _ = pure ()
copyTailBytes (FS0 k) off end src dst =
  if off < end
    then do
      b <- getBits8 src off
      setBits8 dst off b
      copyTailBytes k (off + 1) end src dst
    else pure ()

copyBufBytesLocal : HasIO io => Buffer -> (nBytes : Int) -> Buffer -> io ()
copyBufBytesLocal src nBytes dst =
  if nBytes <= 0
    then pure ()
    else do
      let fullWords = prim__shr_Int nBytes 3
      endW <- copyWords64Bin fuel28 (cast fullWords) 0 src dst
      copyTailBytes fuel7 endW nBytes src dst

------------------------------------------------------------------------------
-- FastDfaBuf Builder (`buildFastDfa`)
------------------------------------------------------------------------------

notBits64 : Bits64 -> Bits64
notBits64 w = prim__xor_Bits64 0xffffffffffffffff w

spaceMaskFromByteSet : ByteSet -> Bits8
spaceMaskFromByteSet bs =
  let m0 : Bits8 = if memberBS 0x20 bs then SPACE_BIT_SP  else 0
      m1 : Bits8 = if memberBS 0x09 bs then SPACE_BIT_TAB else 0
      m2 : Bits8 = if memberBS 0x0a bs then SPACE_BIT_LF  else 0
      m3 : Bits8 = if memberBS 0x0b bs then SPACE_BIT_VT  else 0
      m4 : Bits8 = if memberBS 0x0c bs then SPACE_BIT_FF  else 0
      m5 : Bits8 = if memberBS 0x0d bs then SPACE_BIT_CR  else 0
  in prim__or_Bits8 m0
       (prim__or_Bits8 m1
         (prim__or_Bits8 m2
           (prim__or_Bits8 m3
             (prim__or_Bits8 m4 m5))))

fillClassLut : HasIO io => Buffer -> Int -> Vect k Bits8 -> io ()
fillClassLut _ _ [] = pure ()
fillClassLut buf idx (c :: cs) = do
  setBits8 buf idx c
  fillClassLut buf (idx + 1) cs

fillAcceptKind : HasIO io => Buffer -> Int -> Vect k Int16 -> io ()
fillAcceptKind _ _ [] = pure ()
fillAcceptKind buf s (k :: ks) = do
  setInt16 buf (prim__shl_Int s 1) k
  fillAcceptKind buf (s + 1) ks

fillAcceptSkip : HasIO io => Buffer -> Int -> Vect k Bool -> io ()
fillAcceptSkip _ _ [] = pure ()
fillAcceptSkip buf s (sk :: sks) = do
  setBits8 buf s (if sk then 1 else 0)
  fillAcceptSkip buf (s + 1) sks

fillCycleInfo : HasIO io => {nStates : Nat} -> Buffer -> Buffer -> BitMask nStates ->
                List (Fin nStates) -> Int -> io Int
fillCycleInfo _ _ _ [] nextCyc = pure nextCyc
fillCycleInfo cycBuf idxBuf mask (sf :: rest) nextCyc = do
  let s = finToInt sf
  if member sf mask
    then do
      setBits8 cycBuf s 1
      setInt16 idxBuf (prim__shl_Int s 1) (cast nextCyc)
      fillCycleInfo cycBuf idxBuf mask rest (nextCyc + 1)
    else do
      setBits8 cycBuf s 0
      setInt16 idxBuf (prim__shl_Int s 1) (-1)
      fillCycleInfo cycBuf idxBuf mask rest nextCyc

clearLfBit64 : Bits64 -> Bits64
clearLfBit64 w0 = prim__and_Bits64 w0 (notBits64 (prim__shl_Bits64 1 10))

writeSwarEntry : HasIO io => Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer ->
                 Int -> SwarSelfLoop -> io ()
writeSwarEntry tagB p0B p1B p2B p3B bsLoB bsHiB s sw = do
  let off8 = prim__shl_Int s 3
  case sw of
    SwarNone => do
      setBits8 tagB s SWAR_NONE
      setBits8 p0B s 0
      setBits8 p1B s 0
      setBits8 p2B s 0
      setBits8 p3B s 255
      setBits64 bsLoB off8 0
      setBits64 bsHiB off8 0
    SwarSpace bs => do
      setBits8 tagB s SWAR_SPACE
      setBits8 p0B s (spaceMaskFromByteSet bs)
      setBits8 p1B s 0
      setBits8 p2B s 0
      setBits8 p3B s 255
      setBits64 bsLoB off8 0
      setBits64 bsHiB off8 0
    SwarRange lo hi =>
      if lo <= 10 && 10 <= hi
        then do
          setBits8 tagB s SWAR_RANGE_EXCEPT
          setBits8 p0B s lo
          setBits8 p1B s hi
          setBits8 p2B s 10
          setBits8 p3B s 255
          setBits64 bsLoB off8 0
          setBits64 bsHiB off8 0
        else do
          setBits8 tagB s SWAR_RANGE
          setBits8 p0B s lo
          setBits8 p1B s hi
          setBits8 p2B s 0
          setBits8 p3B s 255
          setBits64 bsLoB off8 0
          setBits64 bsHiB off8 0
    SwarRangeExcept lo hi e1 Nothing =>
      if lo <= 10 && 10 <= hi && e1 /= 10
        then do
          setBits8 tagB s SWAR_RANGE_EXCEPT
          setBits8 p0B s lo
          setBits8 p1B s hi
          setBits8 p2B s e1
          setBits8 p3B s 10
          setBits64 bsLoB off8 0
          setBits64 bsHiB off8 0
        else do
          setBits8 tagB s SWAR_RANGE_EXCEPT
          setBits8 p0B s lo
          setBits8 p1B s hi
          setBits8 p2B s e1
          setBits8 p3B s 255
          setBits64 bsLoB off8 0
          setBits64 bsHiB off8 0
    SwarRangeExcept lo hi e1 (Just e2) =>
      if lo <= 10 && 10 <= hi && e1 /= 10 && e2 /= 10
        then do
          let bs = diffBS (diffBS (rangeBS lo hi) (singleBS e1)) (singleBS e2)
          setBits8 tagB s SWAR_BITSET
          setBits8 p0B s 0
          setBits8 p1B s 0
          setBits8 p2B s 0
          setBits8 p3B s 255
          setBits64 bsLoB off8 (clearLfBit64 bs.w0)
          setBits64 bsHiB off8 bs.w1
        else do
          setBits8 tagB s SWAR_RANGE_EXCEPT
          setBits8 p0B s lo
          setBits8 p1B s hi
          setBits8 p2B s e1
          setBits8 p3B s e2
          setBits64 bsLoB off8 0
          setBits64 bsHiB off8 0
    SwarIdent allowUnder => do
      setBits8 tagB s SWAR_IDENT
      setBits8 p0B s (if allowUnder then 1 else 0)
      setBits8 p1B s 0
      setBits8 p2B s 0
      setBits8 p3B s 255
      setBits64 bsLoB off8 0
      setBits64 bsHiB off8 0
    SwarBitSet bs => do
      setBits8 tagB s SWAR_BITSET
      setBits8 p0B s 0
      setBits8 p1B s 0
      setBits8 p2B s 0
      setBits8 p3B s 255
      setBits64 bsLoB off8 (clearLfBit64 bs.w0)
      setBits64 bsHiB off8 bs.w1

fillSwarLoops : HasIO io => Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer ->
                Int -> Vect k SwarSelfLoop -> io ()
fillSwarLoops _ _ _ _ _ _ _ _ [] = pure ()
fillSwarLoops tagB p0B p1B p2B p3B bsLoB bsHiB s (sw :: rest) = do
  writeSwarEntry tagB p0B p1B p2B p3B bsLoB bsHiB s sw
  fillSwarLoops tagB p0B p1B p2B p3B bsLoB bsHiB (s + 1) rest

fillTransBuffers : HasIO io => Int -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer ->
                   Int -> Vect k Int16 -> io ()
fillTransBuffers _ _ _ _ _ _ _ _ [] = pure ()
fillTransBuffers stride transOffB transPackB accKindB accSkipB cycB swarTagB idx (t :: ts) = do
  let off4 = prim__shl_Int idx 2
  let off8 = prim__shl_Int idx 3
  if t < 0
    then do
      setInt32 transOffB off4 (-1)
      setBits64 transPackB off8 0
    else do
      let ns : Int = cast t
      let nOff : Int = ns * stride
      setInt32 transOffB off4 (cast nOff)
      accK <- getInt16 accKindB (prim__shl_Int ns 1)
      isSk <- getBits8 accSkipB ns
      inCyc <- getBits8 cycB ns
      swT <- getBits8 swarTagB ns
      let accBit  : Bits64 = if accK >= 0 then 2 else 0
      let skipBit : Bits64 = if isSk /= 0 then 4 else 0
      let cycBit  : Bits64 = if inCyc /= 0 then 8 else 0
      let swBits  : Bits64 = prim__shl_Bits64 (prim__and_Bits64 (cast swT) 0x0f) 4
      let stBits  : Bits64 = prim__shl_Bits64 (prim__and_Bits64 (cast ns) 0xffff) 8
      let offBits : Bits64 = prim__shl_Bits64 (prim__and_Bits64 (cast nOff) 0xffffff) 24
      let kVal    : Bits64 = if accK >= 0 then cast (the Int (cast accK)) else 0xffff
      let kBits   : Bits64 = prim__shl_Bits64 (prim__and_Bits64 kVal 0xffff) 48
      let packed  : Bits64 =
            prim__or_Bits64 1
              (prim__or_Bits64 accBit
                (prim__or_Bits64 skipBit
                  (prim__or_Bits64 cycBit
                    (prim__or_Bits64 swBits
                      (prim__or_Bits64 stBits
                        (prim__or_Bits64 offBits kBits))))))
      setBits64 transPackB off8 packed
  fillTransBuffers stride transOffB transPackB accKindB accSkipB cycB swarTagB (idx + 1) ts

bytesHasNewline : List Bits8 -> Bool
bytesHasNewline [] = False
bytesHasNewline (b :: bs) = b == 10 || b == 13 || bytesHasNewline bs

fillFastLits : HasIO io => Buffer -> Buffer -> Buffer -> Buffer ->
               List (ConstLiteral nTok) -> Bool -> io Bool
fillFastLits _ _ _ _ [] anyHit = pure anyHit
fillFastLits lenB tokB wordB maskB (c :: rest) anyHit =
  if c.hasOutgoing || c.byteLen < 1 || c.byteLen > 8 || bytesHasNewline c.bytes
    then fillFastLits lenB tokB wordB maskB rest anyHit
    else case c.bytes of
      [] => fillFastLits lenB tokB wordB maskB rest anyHit
      (b0 :: _) => do
        let idx : Int = cast b0
        curLen <- getBits8 lenB idx
        if curLen /= 0
          then fillFastLits lenB tokB wordB maskB rest anyHit
          else do
            let tid32 : Bits32 = cast (finToInt c.tokId)
            let tokPack : Bits32 =
                  if c.isSkip then prim__or_Bits32 tid32 0x10000 else tid32
            setBits8 lenB idx c.byteLen
            setBits32 tokB (prim__shl_Int idx 2) tokPack
            setBits64 wordB (prim__shl_Int idx 3) c.packedLE
            setBits64 maskB (prim__shl_Int idx 3) c.wordMaskLE
            fillFastLits lenB tokB wordB maskB rest True

-- Check if state at `stOff` has ZERO outgoing transitions across `0..nc-1`.
stateNoOutgoing : HasIO io => Fuel -> Int -> Int -> Buffer -> Int -> io Bool
stateNoOutgoing FZ0 _ _ _ _ = pure True
stateNoOutgoing (FS0 k) nc stOff transOffB c =
  if c >= nc
    then pure True
    else do
      t <- getInt32 transOffB (prim__shl_Int (stOff + c) 2)
      if t >= 0 then pure False else stateNoOutgoing k nc stOff transOffB (c + 1)

-- Verify state at `stOff` is a pure self-looping Skip state whose self-loop
-- classes all also transition `startOff -> stOff` (soundness for `FAST_SKIP_*`).
isPureSelfLoopSkip : HasIO io => Fuel -> Int -> Int -> Int -> Buffer -> Int -> io Bool
isPureSelfLoopSkip FZ0 _ _ _ _ _ = pure True
isPureSelfLoopSkip (FS0 k) nc startOff stOff transOffB c =
  if c >= nc
    then pure True
    else do
      t <- getInt32 transOffB (prim__shl_Int (stOff + c) 2)
      if t < 0
        then isPureSelfLoopSkip k nc startOff stOff transOffB (c + 1)
        else if cast {to = Int} t == stOff
          then do
            ts <- getInt32 transOffB (prim__shl_Int (startOff + c) 2)
            if cast {to = Int} ts == stOff
              then isPureSelfLoopSkip k nc startOff stOff transOffB (c + 1)
              else pure False
          else pure False

-- Check all 256 byte values for non-self-loop continuing transitions out of `stOff`.
-- Packs result into a single `Bits64`:
--   mode == 0 (0 continuing bytes)
--   mode == 1 (1..3 exact continuing bytes c1, c2, c3)
--   mode == 2 (bounding box [minC..maxC] with minC > 0x20 && maxC <= 0x7f)
--   mode == 3 (unsuitable; fall back to general DFA)
packRangeCont : Bits8 -> Bits8 -> Int -> Bits8 -> Bits8 -> Bits8 -> Int -> Int -> Bits64
packRangeCont rLo rHi nCont c1 c2 c3 minC maxC =
  let lo64 : Bits64 = cast rLo
      hi64 : Bits64 = prim__shl_Bits64 (cast rHi) 8
  in if nCont == 0
       then prim__or_Bits64 lo64 hi64
       else if nCont <= 3
         then let c2' : Bits8 = if nCont >= 2 then c2 else c1
                  c3' : Bits8 = if nCont >= 3 then c3 else c1
              in prim__or_Bits64 lo64
                   (prim__or_Bits64 hi64
                     (prim__or_Bits64 (prim__shl_Bits64 1 16)
                       (prim__or_Bits64 (prim__shl_Bits64 (cast c1) 24)
                         (prim__or_Bits64 (prim__shl_Bits64 (cast c2') 32)
                           (prim__shl_Bits64 (cast c3') 40)))))
         else if minC > 0x20 && maxC <= 0x7f
           then prim__or_Bits64 lo64
                  (prim__or_Bits64 hi64
                    (prim__or_Bits64 (prim__shl_Bits64 2 16)
                      (prim__or_Bits64 (prim__shl_Bits64 (cast minC) 24)
                        (prim__shl_Bits64 (cast maxC) 32))))
           else prim__shl_Bits64 3 16

scanRangeCont : HasIO io => Fuel -> Buffer -> Buffer -> Int -> Bits8 -> Bits8 ->
                Int -> Int -> Bits8 -> Bits8 -> Bits8 -> Int -> Int -> io Bits64
scanRangeCont FZ0 _ _ _ rLo rHi _ nCont c1 c2 c3 minC maxC =
  pure (packRangeCont rLo rHi nCont c1 c2 c3 minC maxC)
scanRangeCont (FS0 k) classLutB transOffB stOff rLo rHi x nCont c1 c2 c3 minC maxC =
  if x >= 256
    then pure (packRangeCont rLo rHi nCont c1 c2 c3 minC maxC)
    else do
      cls <- getBits8 classLutB x
      t32 <- getInt32 transOffB (prim__shl_Int (stOff + cast cls) 2)
      let t : Int = cast t32
      let xb : Bits8 = cast x
      let isSelf = t == stOff && rLo <= rHi && xb >= rLo && xb <= rHi
      if t < 0 || isSelf
        then scanRangeCont k classLutB transOffB stOff rLo rHi (x + 1) nCont c1 c2 c3 minC maxC
        else
          let nCont' = nCont + 1
              c1' = if nCont == 0 then xb else c1
              c2' = if nCont == 1 then xb else c2
              c3' = if nCont == 2 then xb else c3
              minC' = if x < minC then x else minC
              maxC' = if x > maxC then x else maxC
          in scanRangeCont k classLutB transOffB stOff rLo rHi (x + 1) nCont' c1' c2' c3' minC' maxC'

isIdentByte : Bool -> Bits8 -> Bool
isIdentByte allowUnder b =
  (b >= 0x30 && b <= 0x39) ||
  (b >= 0x41 && b <= 0x5a) ||
  (b >= 0x61 && b <= 0x7a) ||
  (allowUnder && b == 0x5f)

-- Verify no byte outside `isIdentByte allowU` has a live transition out of `stOff`.
identHasNoOtherCont : HasIO io => Fuel -> Buffer -> Buffer -> Int -> Bool -> Int -> io Bool
identHasNoOtherCont FZ0 _ _ _ _ _ = pure True
identHasNoOtherCont (FS0 k) classLutB transOffB stOff allowU x =
  if x >= 256
    then pure True
    else do
      let xb : Bits8 = cast x
      if isIdentByte allowU xb
        then identHasNoOtherCont k classLutB transOffB stOff allowU (x + 1)
        else do
          cls <- getBits8 classLutB x
          t32 <- getInt32 transOffB (prim__shl_Int (stOff + cast cls) 2)
          if t32 >= 0
            then pure False
            else identHasNoOtherCont k classLutB transOffB stOff allowU (x + 1)

tryDelimClose : HasIO io => Int -> Buffer -> Buffer -> Buffer -> Int ->
                Bits8 -> Bits8 -> Bits8 -> Bits8 ->
                Int -> Buffer -> Buffer -> Buffer -> io Bool
tryDelimClose nc classLutB transOffB transPackB stOff lo hi closeB otherB bIdx lenB tokB wordB =
  if closeB >= 0x80 || closeB == 10
    then pure False
    else do
      cCls <- getBits8 classLutB (cast closeB)
      eClose <- getBits64 transPackB (prim__shl_Int (stOff + cast cCls) 3)
      if eClose /= 0 && prim__and_Bits64 eClose 2 /= 0 && prim__and_Bits64 eClose 4 == 0
        then do
          let s2Off : Int = cast (prim__and_Bits64 (prim__shr_Bits64 eClose 24) 0xffffff)
          noOut <- stateNoOutgoing fuel256 nc s2Off transOffB 0
          if noOut
            then do
              let tid32 : Bits32 = cast (prim__and_Bits64 (prim__shr_Bits64 eClose 48) 0xffff)
              let packW : Bits64 =
                    prim__or_Bits64 (cast lo)
                      (prim__or_Bits64 (prim__shl_Bits64 (cast hi) 8)
                        (prim__or_Bits64 (prim__shl_Bits64 (cast closeB) 16)
                          (prim__shl_Bits64 (cast otherB) 24)))
              setBits8 lenB bIdx FAST_DELIM_STR
              setBits32 tokB (prim__shl_Int bIdx 2) tid32
              setBits64 wordB (prim__shl_Int bIdx 3) packW
              pure True
            else pure False
        else pure False

-- Populate derived general DFA fast-lead rules (`FAST_SKIP_BYTE`, `FAST_SKIP_LF`,
-- `FAST_DELIM_STR`, `FAST_ACC_RANGE`, `FAST_ACC_IDENT`) for ASCII start bytes `0..127`
-- that are not already occupied by terminal `ConstLiteral`s `1..8`.
fillFastLeadRules : HasIO io => Fuel -> Int -> Int ->
                    Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer ->
                    Buffer -> Buffer -> Buffer -> Buffer -> Buffer ->
                    Buffer -> Buffer -> Buffer -> Int -> Bool -> io Bool
fillFastLeadRules FZ0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ anyHit = pure anyHit
fillFastLeadRules (FS0 k) nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                  swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB bIdx anyHit =
  if bIdx >= 128
    then pure anyHit
    else do
      curTag <- getBits8 lenB bIdx
      if curTag /= 0
        then fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
               swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) anyHit
        else do
          cls0 <- getBits8 classLutB bIdx
          e0 <- getBits64 transPackB (prim__shl_Int (startOff + cast cls0) 3)
          if e0 == 0
            then fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                   swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) anyHit
            else do
              let stOff : Int = cast (prim__and_Bits64 (prim__shr_Bits64 e0 24) 0xffffff)
              let ns : Int = cast (prim__and_Bits64 (prim__shr_Bits64 e0 8) 0xffff)
              accK <- getInt16 accKindB (prim__shl_Int ns 1)
              isSk <- getBits8 accSkipB ns
              inCyc <- getBits8 cycB ns
              swTag <- getBits8 swarTagB ns
              if accK >= 0 && isSk /= 0 && inCyc == 0
                then do
                  pureSkip <- isPureSelfLoopSkip fuel256 nc startOff stOff transOffB 0
                  if pureSkip
                    then do
                      setBits8 lenB bIdx (if bIdx == 10 then FAST_SKIP_LF else FAST_SKIP_BYTE)
                      fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                        swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) True
                    else fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                           swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) anyHit
                else if bIdx /= 10 && accK < 0 && swTag == SWAR_RANGE_EXCEPT
                  then do
                    lo <- getBits8 swarP0B ns
                    hi <- getBits8 swarP1B ns
                    e1 <- getBits8 swarP2B ns
                    e2raw <- getBits8 swarP3B ns
                    hitDelim <- if lo >= 0x20 && hi <= 0x7f
                                  then do
                                    let o1 : Bits8 = if e2raw == 255 then e1 else e2raw
                                    h1 <- tryDelimClose nc classLutB transOffB transPackB stOff lo hi e1 o1 bIdx lenB tokB wordB
                                    if h1
                                      then pure True
                                      else if e2raw < 0x80 && e2raw /= 10
                                        then tryDelimClose nc classLutB transOffB transPackB stOff lo hi e2raw e1 bIdx lenB tokB wordB
                                        else pure False
                                  else pure False
                    fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                      swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) (anyHit || hitDelim)
                  else if bIdx /= 10 && accK >= 0 && isSk == 0 && swTag == SWAR_IDENT
                    then do
                      au8 <- getBits8 swarP0B ns
                      let allowU = au8 /= 0
                      okId <- identHasNoOtherCont fuel256 classLutB transOffB stOff allowU 0
                      if okId
                        then do
                          setBits8 lenB bIdx FAST_ACC_IDENT
                          setBits32 tokB (prim__shl_Int bIdx 2) (cast (the Int (cast accK)))
                          setBits64 wordB (prim__shl_Int bIdx 3) (if allowU then 1 else 0)
                          fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                            swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) True
                        else fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                               swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) anyHit
                    else if bIdx /= 10 && accK >= 0 && isSk == 0 && (swTag == SWAR_NONE || swTag == SWAR_RANGE)
                      then do
                        lo : Bits8 <- if swTag == SWAR_RANGE then getBits8 swarP0B ns else pure 1
                        hi : Bits8 <- if swTag == SWAR_RANGE then getBits8 swarP1B ns else pure 0
                        if swTag == SWAR_NONE || (lo >= 0x20 && hi <= 0x7f)
                          then do
                            packed <- scanRangeCont fuel256 classLutB transOffB stOff lo hi 0 0 0 0 0 256 (-1)
                            let mode : Bits64 = prim__and_Bits64 (prim__shr_Bits64 packed 16) 0xff
                            if mode <= 2
                              then do
                                setBits8 lenB bIdx FAST_ACC_RANGE
                                setBits32 tokB (prim__shl_Int bIdx 2) (cast (the Int (cast accK)))
                                setBits64 wordB (prim__shl_Int bIdx 3) packed
                                fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                                  swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) True
                              else fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                                     swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) anyHit
                          else fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                                 swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) anyHit
                      else fillFastLeadRules k nc startOff classLutB transOffB transPackB accKindB accSkipB cycB
                             swarTagB swarP0B swarP1B swarP2B swarP3B lenB tokB wordB (bIdx + 1) anyHit

||| Compile a `CompiledDfa nTok` ONCE into flat `Data.Buffer`-backed scanner
||| tables ready for zero-allocation SWAR pull-lexing and SoA `TokenTape` emission.
export
buildFastDfa : HasIO io => CompiledDfa nTok -> io (Maybe (FastDfaBuf nTok))
buildFastDfa dfa = do
  let nsInt : Int = cast dfa.nStates
  let ncInt : Int = cast dfa.nClasses
  let stCap : Int = if nsInt < 1 then 1 else nsInt
  let trCells : Int = nsInt * ncInt
  let trCap : Int = if trCells < 1 then 1 else trCells
  Just classLutB   <- newBuffer 256                       | Nothing => pure Nothing
  Just transOffB   <- newBuffer (prim__shl_Int trCap 2)   | Nothing => pure Nothing
  Just transPackB  <- newBuffer (prim__shl_Int trCap 3)   | Nothing => pure Nothing
  Just accKindB    <- newBuffer (prim__shl_Int stCap 1)   | Nothing => pure Nothing
  Just accSkipB    <- newBuffer stCap                     | Nothing => pure Nothing
  Just cycB        <- newBuffer stCap                     | Nothing => pure Nothing
  Just cycIdxB     <- newBuffer (prim__shl_Int stCap 1)   | Nothing => pure Nothing
  Just swarTagB    <- newBuffer stCap                     | Nothing => pure Nothing
  Just swarP0B     <- newBuffer stCap                     | Nothing => pure Nothing
  Just swarP1B     <- newBuffer stCap                     | Nothing => pure Nothing
  Just swarP2B     <- newBuffer stCap                     | Nothing => pure Nothing
  Just swarP3B     <- newBuffer stCap                     | Nothing => pure Nothing
  Just swarBsLoB   <- newBuffer (prim__shl_Int stCap 3)   | Nothing => pure Nothing
  Just swarBsHiB   <- newBuffer (prim__shl_Int stCap 3)   | Nothing => pure Nothing
  Just fastLitMapB <- newBuffer 256                       | Nothing => pure Nothing
  Just fastLitTokB <- newBuffer 1024                      | Nothing => pure Nothing
  Just fastLitWrdB <- newBuffer 2048                      | Nothing => pure Nothing
  Just fastLitMskB <- newBuffer 2048                      | Nothing => pure Nothing
  zeroBufBytes fastLitMapB 256
  fillClassLut classLutB 0 dfa.classOfByte
  if nsInt == 0
    then do
      setInt32 transOffB 0 (-1)
      setBits64 transPackB 0 0
      setInt16 accKindB 0 (-1)
      setBits8 accSkipB 0 0
      setBits8 cycB 0 0
      setInt16 cycIdxB 0 (-1)
      setBits8 swarTagB 0 SWAR_NONE
      setBits8 swarP0B 0 0
      setBits8 swarP1B 0 0
      setBits8 swarP2B 0 0
      setBits8 swarP3B 0 255
      setBits64 swarBsLoB 0 0
      setBits64 swarBsHiB 0 0
      pure (Just (MkFastDfaBuf
        0 ncInt (-1) (-1) False 0 False
        classLutB transOffB transPackB accKindB accSkipB cycB cycIdxB
        swarTagB swarP0B swarP1B swarP2B swarP3B swarBsLoB swarBsHiB
        fastLitMapB fastLitTokB fastLitWrdB fastLitMskB))
    else do
      fillAcceptKind accKindB 0 dfa.acceptKind
      fillAcceptSkip accSkipB 0 dfa.acceptIsSkip
      nCyc <- fillCycleInfo cycB cycIdxB dfa.inNonAccCycle (allFinsList dfa.nStates) 0
      fillSwarLoops swarTagB swarP0B swarP1B swarP2B swarP3B swarBsLoB swarBsHiB 0 dfa.swarLoops
      fillTransBuffers ncInt transOffB transPackB accKindB accSkipB cycB swarTagB 0 dfa.trans
      hasFL0 <- fillFastLits fastLitMapB fastLitTokB fastLitWrdB fastLitMskB dfa.constLiterals False
      let startS = dfa.startState
      let startOff = if startS < 0 then -1 else startS * ncInt
      hasFL <- if startOff >= 0
                 then fillFastLeadRules fuel256 ncInt startOff
                        classLutB transOffB transPackB accKindB accSkipB cycB
                        swarTagB swarP0B swarP1B swarP2B swarP3B
                        fastLitMapB fastLitTokB fastLitWrdB 0 hasFL0
                 else pure hasFL0
      pure (Just (MkFastDfaBuf
        nsInt ncInt startS startOff (nCyc > 0) nCyc hasFL
        classLutB transOffB transPackB accKindB accSkipB cycB cycIdxB
        swarTagB swarP0B swarP1B swarP2B swarP3B swarBsLoB swarBsHiB
        fastLitMapB fastLitTokB fastLitWrdB fastLitMskB))

------------------------------------------------------------------------------
-- 8-Byte Borrow-Free SWAR Bitwise Word Predicates
------------------------------------------------------------------------------

HI_BITS64 : Bits64
HI_BITS64 = 0x8080808080808080

allInRange64 : Bits64 -> Bits64 -> Bits64 -> Bool
allInRange64 w subLo addHi =
  let geLoFail = notBits64 (prim__or_Bits64 w HI_BITS64 - subLo)
      leHiFail = w + addHi
      anyFail  = prim__and_Bits64 (prim__or_Bits64 w (prim__or_Bits64 leHiFail geLoFail)) HI_BITS64
  in anyFail == 0

allInRangeExc1_64 : Bits64 -> Bits64 -> Bits64 -> Bits64 -> Bool
allInRangeExc1_64 w subLo addHi splatE1 =
  let geLoFail = notBits64 (prim__or_Bits64 w HI_BITS64 - subLo)
      leHiFail = w + addHi
      x1       = prim__xor_Bits64 w splatE1
      hit1     = prim__and_Bits64 (x1 - 0x0101010101010101) (notBits64 x1)
      anyFail  = prim__and_Bits64
                   (prim__or_Bits64 w (prim__or_Bits64 leHiFail (prim__or_Bits64 geLoFail hit1)))
                   HI_BITS64
  in anyFail == 0

allInRangeExc2_64 : Bits64 -> Bits64 -> Bits64 -> Bits64 -> Bits64 -> Bool
allInRangeExc2_64 w subLo addHi splatE1 splatE2 =
  let geLoFail = notBits64 (prim__or_Bits64 w HI_BITS64 - subLo)
      leHiFail = w + addHi
      x1       = prim__xor_Bits64 w splatE1
      hit1     = prim__and_Bits64 (x1 - 0x0101010101010101) (notBits64 x1)
      x2       = prim__xor_Bits64 w splatE2
      hit2     = prim__and_Bits64 (x2 - 0x0101010101010101) (notBits64 x2)
      anyFail  = prim__and_Bits64
                   (prim__or_Bits64 w
                     (prim__or_Bits64 leHiFail
                       (prim__or_Bits64 geLoFail
                         (prim__or_Bits64 hit1 hit2))))
                   HI_BITS64
  in anyFail == 0

allIdent64 : Bool -> Bits64 -> Bool
allIdent64 allowUnder w =
  if prim__and_Bits64 w HI_BITS64 /= 0
    then False
    else
      let wl = prim__or_Bits64 w 0x2020202020202020
          isAlpha = prim__and_Bits64
                      (prim__or_Bits64 wl HI_BITS64 - 0x6161616161616161)
                      (notBits64 (wl + 0x0505050505050505))
          isDigit = prim__and_Bits64
                      (prim__or_Bits64 w HI_BITS64 - 0x3030303030303030)
                      (notBits64 (w + 0x4646464646464646))
          ok = if allowUnder
                 then let xu = prim__xor_Bits64 w 0x5f5f5f5f5f5f5f5f
                          isUnder = notBits64 (xu + 0x7f7f7f7f7f7f7f7f)
                      in prim__or_Bits64 isAlpha (prim__or_Bits64 isDigit isUnder)
                 else prim__or_Bits64 isAlpha isDigit
      in prim__and_Bits64 ok HI_BITS64 == HI_BITS64

inBitSet128 : Bits64 -> Bits64 -> Bits8 -> Bool
inBitSet128 w0 w1 b =
  if b >= 128 then False
  else if b < 64 then prim__and_Bits64 w0 (prim__shl_Bits64 1 (cast b)) /= 0
  else prim__and_Bits64 w1 (prim__shl_Bits64 1 (cast (b - 64))) /= 0

------------------------------------------------------------------------------
-- 8-Byte SWAR Self-Loop Accelerators (Tail-Recursive `fuel256` Loops!)
------------------------------------------------------------------------------

-- Convention:
--   return >= 0  => leaf exhausted 256 iterations, continue at `pos`
--   return < 0   => terminated at `endPos = -(ret + 1)`

-- 1. Pure `' '` (0x20) 8-byte SWAR run skipper.

spaces8Tail : HasIO io => Fuel -> SourceBuf -> Int -> Int -> io Int
spaces8Tail FZ0 _ _ p = pure (-(p + 1))
spaces8Tail (FS0 k) src len p =
  if p < len
    then do
      b <- byteAt src p
      if b == 32 then spaces8Tail k src len (p + 1) else pure (-(p + 1))
    else pure (-(p + 1))

spaces8Run : HasIO io => Fuel -> SourceBuf -> Int -> Int -> io Int
spaces8Run FZ0 _ _ p = pure p
spaces8Run (FS0 k) src len p =
  if p + 8 <= len
    then do
      w <- u64At src p
      if w == 0x2020202020202020
        then spaces8Run k src len (p + 8)
        else spaces8Tail fuel8 src len p
    else spaces8Tail fuel8 src len p

spaces8Bin : HasIO io => Fuel -> SourceBuf -> Int -> Int -> io Int
spaces8Bin FZ0 src len p = spaces8Run fuel256 src len p
spaces8Bin (FS0 k) src len p = do
  p1 <- spaces8Bin k src len p
  if p1 < 0 then pure p1 else spaces8Bin k src len p1

spaces8Exp : HasIO io => List Fuel -> SourceBuf -> Int -> Int -> io Int
spaces8Exp [] _ _ p = pure p
spaces8Exp (f :: fs) src len p = do
  p1 <- spaces8Bin f src len p
  if p1 < 0 then pure (-(p1 + 1)) else spaces8Exp fs src len p1

spaceMaskAllows : Bits8 -> Bits8 -> Bool
spaceMaskAllows mask b =
  if b == 32 then prim__and_Bits8 mask SPACE_BIT_SP /= 0
  else if b == 10 then prim__and_Bits8 mask SPACE_BIT_LF /= 0
  else if b == 9  then prim__and_Bits8 mask SPACE_BIT_TAB /= 0
  else if b == 13 then prim__and_Bits8 mask SPACE_BIT_CR /= 0
  else if b == 11 then prim__and_Bits8 mask SPACE_BIT_VT /= 0
  else if b == 12 then prim__and_Bits8 mask SPACE_BIT_FF /= 0
  else False

-- Tail-recursive whitespace skipper keeping `(pos, line, col)` in CPU registers!
spaceRun : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Buffer -> Int -> Int -> Int -> io Bool
spaceRun FZ0 _ _ _ sc pos line col = do
  setInt64 sc 0 (cast pos)
  setInt64 sc 8 (cast line)
  setInt64 sc 16 (cast col)
  pure True
spaceRun (FS0 k) src len mask sc pos line col =
  if pos >= len
    then do
      setInt64 sc 0 (cast pos)
      setInt64 sc 8 (cast line)
      setInt64 sc 16 (cast col)
      pure False
    else do
      b <- byteAt src pos
      if b == 32 && prim__and_Bits8 mask SPACE_BIT_SP /= 0
        then if pos + 8 <= len
          then do
            w <- u64At src pos
            if w == 0x2020202020202020
              then do
                p' <- spaces8Exp ramp20 src len (pos + 8)
                spaceRun k src len mask sc p' line (col + (p' - pos))
              else spaceRun k src len mask sc (pos + 1) line (col + 1)
          else spaceRun k src len mask sc (pos + 1) line (col + 1)
        else if b == 10 && prim__and_Bits8 mask SPACE_BIT_LF /= 0
          then spaceRun k src len mask sc (pos + 1) (line + 1) 1
          else if spaceMaskAllows mask b
            then spaceRun k src len mask sc (pos + 1) line (col + 1)
            else do
              setInt64 sc 0 (cast pos)
              setInt64 sc 8 (cast line)
              setInt64 sc 16 (cast col)
              pure False

spaceBin : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Buffer -> io Bool
spaceBin FZ0 src len mask sc = do
  p64 <- getInt64 sc 0
  l64 <- getInt64 sc 8
  c64 <- getInt64 sc 16
  spaceRun fuel256 src len mask sc (cast p64) (cast l64) (cast c64)
spaceBin (FS0 k) src len mask sc = do
  cont <- spaceBin k src len mask sc
  if cont then spaceBin k src len mask sc else pure False

spaceExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bits8 -> Buffer -> io ()
spaceExp [] _ _ _ _ = pure ()
spaceExp (f :: fs) src len mask sc = do
  cont <- spaceBin f src len mask sc
  if cont then spaceExp fs src len mask sc else pure ()

swarSkipSpaceVoid : HasIO io => SourceBuf -> Int -> Bits8 -> Buffer -> Int -> Int -> Int -> io ()
swarSkipSpaceVoid src len mask sc pos line col =
  if pos < 0 || pos >= len
    then do
      setInt64 sc 0 (cast pos)
      setInt64 sc 8 (cast line)
      setInt64 sc 16 (cast col)
    else do
      cont <- spaceRun fuel256 src len mask sc pos line col
      if cont then spaceExp ramp22 src len mask sc else pure ()

||| Skip ASCII whitespace matching `spaceMask` (bit 0 = `' '`, bit 1 = `'\t'`,
||| bit 2 = `'\n'`, bit 3 = `'\v'`, bit 4 = `'\f'`, bit 5 = `'\r'`) using an
||| 8-byte SWAR `' '` fast path and accurate `(line, col)` tracking.
export
swarSkipSpaceMask : HasIO io => SourceBuf -> (spaceMask : Bits8) ->
                    (pos, line, col : Int) -> io (Int, Int, Int)
swarSkipSpaceMask src mask pos line col = do
  let len = sourceLen src
  if pos < 0 || pos >= len
    then pure (pos, line, col)
    else do
      Just sc <- newBuffer 24 | Nothing => pure (pos, line, col)
      swarSkipSpaceVoid src len mask sc pos line col
      pf64 <- getInt64 sc 0
      lf64 <- getInt64 sc 8
      cf64 <- getInt64 sc 16
      pure (cast pf64, cast lf64, cast cf64)

||| Skip ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`) using an 8-byte SWAR
||| fast path for space runs plus accurate `(line, col)` byte fallback.
export
swarSkipSpace : HasIO io => SourceBuf -> (pos, line, col : Int) -> io (Int, Int, Int)
swarSkipSpace src pos line col = swarSkipSpaceMask src ASCII_SPACE_MASK pos line col

-- 2. 8-byte SWAR inclusive range skipper (`lo <= b <= hi`).

rangeTail : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Int -> io Int
rangeTail FZ0 _ _ _ _ p = pure (-(p + 1))
rangeTail (FS0 k) src len lo hi p =
  if p < len
    then do
      b <- byteAt src p
      if b >= lo && b <= hi then rangeTail k src len lo hi (p + 1) else pure (-(p + 1))
    else pure (-(p + 1))

rangeByteRun : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Int -> io Int
rangeByteRun FZ0 _ _ _ _ p = pure p
rangeByteRun (FS0 k) src len lo hi p =
  if p >= len
    then pure (-(p + 1))
    else do
      b <- byteAt src p
      if b >= lo && b <= hi then rangeByteRun k src len lo hi (p + 1) else pure (-(p + 1))

rangeByteBin : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Int -> io Int
rangeByteBin FZ0 src len lo hi p = rangeByteRun fuel256 src len lo hi p
rangeByteBin (FS0 k) src len lo hi p = do
  p1 <- rangeByteBin k src len lo hi p
  if p1 < 0 then pure p1 else rangeByteBin k src len lo hi p1

rangeByteExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Int -> io Int
rangeByteExp [] _ _ _ _ p = pure p
rangeByteExp (f :: fs) src len lo hi p = do
  p1 <- rangeByteBin f src len lo hi p
  if p1 < 0 then pure (-(p1 + 1)) else rangeByteExp fs src len lo hi p1

rangeSwarRun : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits64 -> Bits64 -> Int -> io Int
rangeSwarRun FZ0 _ _ _ _ _ _ p = pure p
rangeSwarRun (FS0 k) src len lo hi subLo addHi p =
  if p + 8 <= len
    then do
      w <- u64At src p
      if allInRange64 w subLo addHi
        then rangeSwarRun k src len lo hi subLo addHi (p + 8)
        else rangeTail fuel8 src len lo hi p
    else rangeTail fuel8 src len lo hi p

rangeSwarBin : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits64 -> Bits64 -> Int -> io Int
rangeSwarBin FZ0 src len lo hi subLo addHi p = rangeSwarRun fuel256 src len lo hi subLo addHi p
rangeSwarBin (FS0 k) src len lo hi subLo addHi p = do
  p1 <- rangeSwarBin k src len lo hi subLo addHi p
  if p1 < 0 then pure p1 else rangeSwarBin k src len lo hi subLo addHi p1

rangeSwarExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits64 -> Bits64 -> Int -> io Int
rangeSwarExp [] _ _ _ _ _ _ p = pure p
rangeSwarExp (f :: fs) src len lo hi subLo addHi p = do
  p1 <- rangeSwarBin f src len lo hi subLo addHi p
  if p1 < 0 then pure (-(p1 + 1)) else rangeSwarExp fs src len lo hi subLo addHi p1

swarSkipRangePos : HasIO io => SourceBuf -> Int -> Bits8 -> Bits8 -> Int -> io Int
swarSkipRangePos src len lo hi pos =
  if pos < 0 || pos >= len || lo > hi
    then pure pos
    else if hi <= 0x7f
      then do
        -- Fast inline probe for 1-3 byte numbers (`14`, `72`, `467`).
        b0 <- byteAt src pos
        if b0 < lo || b0 > hi
          then pure pos
          else let p1 = pos + 1 in
            if p1 >= len then pure p1
            else do
              b1 <- byteAt src p1
              if b1 < lo || b1 > hi
                then pure p1
                else let p2 = p1 + 1 in
                  if p2 >= len then pure p2
                  else do
                    b2 <- byteAt src p2
                    if b2 < lo || b2 > hi
                      then pure p2
                      else
                        let subLo = splatByte64 lo
                            addHi = splatByte64 (127 - hi)
                        in do
                          r <- rangeSwarRun fuel256 src len lo hi subLo addHi (p2 + 1)
                          if r < 0
                            then pure (-(r + 1))
                            else rangeSwarExp ramp20 src len lo hi subLo addHi r
      else rangeByteExp ramp22 src len lo hi pos

||| Skip consecutive bytes in inclusive range `[lo..hi]` starting at `(pos, col)`.
||| Scans 8 bytes at a time via borrow-free SWAR when `hi <= 0x7F`, updating `col`
||| in O(1) (`col + (pos' - pos)`).
export
swarSkipRange : HasIO io => SourceBuf -> (lo, hi : Bits8) -> (pos, col : Int) -> io (Int, Int)
swarSkipRange src lo hi pos col = do
  let len = sourceLen src
  p' <- swarSkipRangePos src len lo hi pos
  pure (p', col + (p' - pos))

-- 3. 8-byte SWAR range-except skipper (`lo <= b <= hi && b /= exc1 && b /= exc2`).

rangeExc1Tail : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Int -> io Int
rangeExc1Tail FZ0 _ _ _ _ _ p = pure (-(p + 1))
rangeExc1Tail (FS0 k) src len lo hi e1 p =
  if p < len
    then do
      b <- byteAt src p
      if b >= lo && b <= hi && b /= e1
        then rangeExc1Tail k src len lo hi e1 (p + 1)
        else pure (-(p + 1))
    else pure (-(p + 1))

rangeExc1SwarRun : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 ->
                   Bits64 -> Bits64 -> Bits64 -> Int -> io Int
rangeExc1SwarRun FZ0 _ _ _ _ _ _ _ _ p = pure p
rangeExc1SwarRun (FS0 k) src len lo hi e1 subLo addHi splE1 p =
  if p + 8 <= len
    then do
      w <- u64At src p
      if allInRangeExc1_64 w subLo addHi splE1
        then rangeExc1SwarRun k src len lo hi e1 subLo addHi splE1 (p + 8)
        else rangeExc1Tail fuel8 src len lo hi e1 p
    else rangeExc1Tail fuel8 src len lo hi e1 p

rangeExc1SwarBin : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 ->
                   Bits64 -> Bits64 -> Bits64 -> Int -> io Int
rangeExc1SwarBin FZ0 src len lo hi e1 subLo addHi splE1 p =
  rangeExc1SwarRun fuel256 src len lo hi e1 subLo addHi splE1 p
rangeExc1SwarBin (FS0 k) src len lo hi e1 subLo addHi splE1 p = do
  p1 <- rangeExc1SwarBin k src len lo hi e1 subLo addHi splE1 p
  if p1 < 0 then pure p1 else rangeExc1SwarBin k src len lo hi e1 subLo addHi splE1 p1

rangeExc1SwarExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 ->
                   Bits64 -> Bits64 -> Bits64 -> Int -> io Int
rangeExc1SwarExp [] _ _ _ _ _ _ _ _ p = pure p
rangeExc1SwarExp (f :: fs) src len lo hi e1 subLo addHi splE1 p = do
  p1 <- rangeExc1SwarBin f src len lo hi e1 subLo addHi splE1 p
  if p1 < 0 then pure (-(p1 + 1)) else rangeExc1SwarExp fs src len lo hi e1 subLo addHi splE1 p1

rangeExc2Tail : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 -> Int -> io Int
rangeExc2Tail FZ0 _ _ _ _ _ _ p = pure (-(p + 1))
rangeExc2Tail (FS0 k) src len lo hi e1 e2 p =
  if p < len
    then do
      b <- byteAt src p
      if b >= lo && b <= hi && b /= e1 && b /= e2
        then rangeExc2Tail k src len lo hi e1 e2 (p + 1)
        else pure (-(p + 1))
    else pure (-(p + 1))

rangeExc2SwarRun : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 ->
                   Bits64 -> Bits64 -> Bits64 -> Bits64 -> Int -> io Int
rangeExc2SwarRun FZ0 _ _ _ _ _ _ _ _ _ _ p = pure p
rangeExc2SwarRun (FS0 k) src len lo hi e1 e2 subLo addHi splE1 splE2 p =
  if p + 8 <= len
    then do
      w <- u64At src p
      if allInRangeExc2_64 w subLo addHi splE1 splE2
        then rangeExc2SwarRun k src len lo hi e1 e2 subLo addHi splE1 splE2 (p + 8)
        else rangeExc2Tail fuel8 src len lo hi e1 e2 p
    else rangeExc2Tail fuel8 src len lo hi e1 e2 p

rangeExc2SwarBin : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 ->
                   Bits64 -> Bits64 -> Bits64 -> Bits64 -> Int -> io Int
rangeExc2SwarBin FZ0 src len lo hi e1 e2 subLo addHi splE1 splE2 p =
  rangeExc2SwarRun fuel256 src len lo hi e1 e2 subLo addHi splE1 splE2 p
rangeExc2SwarBin (FS0 k) src len lo hi e1 e2 subLo addHi splE1 splE2 p = do
  p1 <- rangeExc2SwarBin k src len lo hi e1 e2 subLo addHi splE1 splE2 p
  if p1 < 0 then pure p1 else rangeExc2SwarBin k src len lo hi e1 e2 subLo addHi splE1 splE2 p1

rangeExc2SwarExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 ->
                   Bits64 -> Bits64 -> Bits64 -> Bits64 -> Int -> io Int
rangeExc2SwarExp [] _ _ _ _ _ _ _ _ _ _ p = pure p
rangeExc2SwarExp (f :: fs) src len lo hi e1 e2 subLo addHi splE1 splE2 p = do
  p1 <- rangeExc2SwarBin f src len lo hi e1 e2 subLo addHi splE1 splE2 p
  if p1 < 0 then pure (-(p1 + 1)) else rangeExc2SwarExp fs src len lo hi e1 e2 subLo addHi splE1 splE2 p1

rangeExcByteRun : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Int -> Int -> io Int
rangeExcByteRun FZ0 _ _ _ _ _ _ p = pure p
rangeExcByteRun (FS0 k) src len lo hi e1 e2 p =
  if p >= len
    then pure (-(p + 1))
    else do
      b <- byteAt src p
      if b >= lo && b <= hi && b /= e1 && (e2 < 0 || e2 > 255 || cast {to = Int} b /= e2)
        then rangeExcByteRun k src len lo hi e1 e2 (p + 1)
        else pure (-(p + 1))

rangeExcByteBin : HasIO io => Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Int -> Int -> io Int
rangeExcByteBin FZ0 src len lo hi e1 e2 p = rangeExcByteRun fuel256 src len lo hi e1 e2 p
rangeExcByteBin (FS0 k) src len lo hi e1 e2 p = do
  p1 <- rangeExcByteBin k src len lo hi e1 e2 p
  if p1 < 0 then pure p1 else rangeExcByteBin k src len lo hi e1 e2 p1

rangeExcByteExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Int -> Int -> io Int
rangeExcByteExp [] _ _ _ _ _ _ p = pure p
rangeExcByteExp (f :: fs) src len lo hi e1 e2 p = do
  p1 <- rangeExcByteBin f src len lo hi e1 e2 p
  if p1 < 0 then pure (-(p1 + 1)) else rangeExcByteExp fs src len lo hi e1 e2 p1

swarSkipRangeExc1Pos : HasIO io => SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Int -> io Int
swarSkipRangeExc1Pos src len lo hi e1 pos =
  if pos < 0 || pos >= len || lo > hi
    then pure pos
    else if hi <= 0x7f
      then do
        let subLo = splatByte64 lo
        let addHi = splatByte64 (127 - hi)
        let splE1 = splatByte64 e1
        r <- rangeExc1SwarRun fuel256 src len lo hi e1 subLo addHi splE1 pos
        if r < 0
          then pure (-(r + 1))
          else rangeExc1SwarExp ramp20 src len lo hi e1 subLo addHi splE1 r
      else rangeExcByteExp ramp22 src len lo hi e1 (-1) pos

swarSkipRangeExc2Pos : HasIO io => SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> Bits8 -> Int -> io Int
swarSkipRangeExc2Pos src len lo hi e1 e2 pos =
  if pos < 0 || pos >= len || lo > hi
    then pure pos
    else if hi <= 0x7f
      then do
        -- Straight-line 4-byte fast probe for short JSON keys/strings (`"m0"`, `"k61"`).
        b0 <- byteAt src pos
        if b0 < lo || b0 > hi || b0 == e1 || b0 == e2
          then pure pos
          else let p1 = pos + 1 in
            if p1 >= len then pure p1
            else do
              b1 <- byteAt src p1
              if b1 < lo || b1 > hi || b1 == e1 || b1 == e2
                then pure p1
                else let p2 = p1 + 1 in
                  if p2 >= len then pure p2
                  else do
                    b2 <- byteAt src p2
                    if b2 < lo || b2 > hi || b2 == e1 || b2 == e2
                      then pure p2
                      else let p3 = p2 + 1 in
                        if p3 >= len then pure p3
                        else do
                          b3 <- byteAt src p3
                          if b3 < lo || b3 > hi || b3 == e1 || b3 == e2
                            then pure p3
                            else do
                              let subLo = splatByte64 lo
                              let addHi = splatByte64 (127 - hi)
                              let splE1 = splatByte64 e1
                              let splE2 = splatByte64 e2
                              r <- rangeExc2SwarRun fuel256 src len lo hi e1 e2 subLo addHi splE1 splE2 (p3 + 1)
                              if r < 0
                                then pure (-(r + 1))
                                else rangeExc2SwarExp ramp20 src len lo hi e1 e2 subLo addHi splE1 splE2 r
      else rangeExcByteExp ramp22 src len lo hi e1 (cast e2) pos

||| Skip consecutive bytes in `[lo..hi]` excluding `exc1` and (when `0 <= exc2 <= 255`)
||| `exc2`, scanning 8 bytes at a time via SWAR when `hi <= 0x7F` (e.g. JSON string
||| bodies `[0x20..0x7F] \ {'"', '\\'}`). Pass `exc2 = -1` (or `255` for ASCII) for
||| single-byte exclusion.
export
swarSkipRangeExcept : HasIO io => SourceBuf -> (lo, hi, exc1 : Bits8) -> (exc2 : Int) ->
                      (pos, col : Int) -> io (Int, Int)
swarSkipRangeExcept src lo hi exc1 exc2 pos col = do
  let len = sourceLen src
  p' <- if exc2 < 0 || exc2 > 255
          then swarSkipRangeExc1Pos src len lo hi exc1 pos
          else swarSkipRangeExc2Pos src len lo hi exc1 (cast exc2) pos
  pure (p', col + (p' - pos))

-- 4. 8-byte SWAR ASCII identifier trail skipper (`[0-9A-Za-z]` or `[0-9A-Za-z_]`).

identTail : HasIO io => Fuel -> SourceBuf -> Int -> Bool -> Int -> io Int
identTail FZ0 _ _ _ p = pure (-(p + 1))
identTail (FS0 k) src len allowU p =
  if p < len
    then do
      b <- byteAt src p
      if isIdentByte allowU b then identTail k src len allowU (p + 1) else pure (-(p + 1))
    else pure (-(p + 1))

identSwarRun : HasIO io => Fuel -> SourceBuf -> Int -> Bool -> Int -> io Int
identSwarRun FZ0 _ _ _ p = pure p
identSwarRun (FS0 k) src len allowU p =
  if p + 8 <= len
    then do
      w <- u64At src p
      if allIdent64 allowU w
        then identSwarRun k src len allowU (p + 8)
        else identTail fuel8 src len allowU p
    else identTail fuel8 src len allowU p

identSwarBin : HasIO io => Fuel -> SourceBuf -> Int -> Bool -> Int -> io Int
identSwarBin FZ0 src len allowU p = identSwarRun fuel256 src len allowU p
identSwarBin (FS0 k) src len allowU p = do
  p1 <- identSwarBin k src len allowU p
  if p1 < 0 then pure p1 else identSwarBin k src len allowU p1

identSwarExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bool -> Int -> io Int
identSwarExp [] _ _ _ p = pure p
identSwarExp (f :: fs) src len allowU p = do
  p1 <- identSwarBin f src len allowU p
  if p1 < 0 then pure (-(p1 + 1)) else identSwarExp fs src len allowU p1

swarSkipIdentPos : HasIO io => SourceBuf -> Int -> Bool -> Int -> io Int
swarSkipIdentPos src len allowU pos =
  if pos < 0 || pos >= len
    then pure pos
    else do
      r <- identSwarRun fuel256 src len allowU pos
      if r < 0
        then pure (-(r + 1))
        else identSwarExp ramp20 src len allowU r

||| Skip ASCII identifier trail characters using 8-byte borrow-free SWAR,
||| matching `Dfa.SwarIdent`: `[0-9A-Za-z]` when `allowUnder = False` and
||| `[0-9A-Za-z_]` when `allowUnder = True`.
export
swarSkipIdent : HasIO io => SourceBuf -> (allowUnder : Bool) -> (pos, col : Int) -> io (Int, Int)
swarSkipIdent src allowUnder pos col = do
  let len = sourceLen src
  p' <- swarSkipIdentPos src len allowUnder pos
  pure (p', col + (p' - pos))

-- 5. Register-resident 128-bit ASCII bitset skipper (accelerates `Dfa.SwarBitSet`).

bitSetRun : HasIO io => Fuel -> SourceBuf -> Int -> Bits64 -> Bits64 -> Int -> io Int
bitSetRun FZ0 _ _ _ _ p = pure p
bitSetRun (FS0 k) src len w0 w1 p =
  if p >= len
    then pure (-(p + 1))
    else do
      b <- byteAt src p
      if inBitSet128 w0 w1 b then bitSetRun k src len w0 w1 (p + 1) else pure (-(p + 1))

bitSetBin : HasIO io => Fuel -> SourceBuf -> Int -> Bits64 -> Bits64 -> Int -> io Int
bitSetBin FZ0 src len w0 w1 p = bitSetRun fuel256 src len w0 w1 p
bitSetBin (FS0 k) src len w0 w1 p = do
  p1 <- bitSetBin k src len w0 w1 p
  if p1 < 0 then pure p1 else bitSetBin k src len w0 w1 p1

bitSetExp : HasIO io => List Fuel -> SourceBuf -> Int -> Bits64 -> Bits64 -> Int -> io Int
bitSetExp [] _ _ _ _ p = pure p
bitSetExp (f :: fs) src len w0 w1 p = do
  p1 <- bitSetBin f src len w0 w1 p
  if p1 < 0 then pure (-(p1 + 1)) else bitSetExp fs src len w0 w1 p1

swarSkipBitSetPos : HasIO io => SourceBuf -> Int -> Bits64 -> Bits64 -> Int -> io Int
swarSkipBitSetPos src len w0 w1 pos =
  if pos < 0 || pos >= len
    then pure pos
    else do
      r <- bitSetRun fuel256 src len w0 w1 pos
      if r < 0
        then pure (-(r + 1))
        else bitSetExp ramp22 src len w0 w1 r

||| Skip consecutive ASCII bytes belonging to the 128-bit mask `(w0, w1)`
||| (`w0` covers `0x00..0x3F` with bit 10 cleared for newline safety; `w1` covers `0x40..0x7F`).
export
swarSkipBitSet : HasIO io => SourceBuf -> (w0, w1 : Bits64) -> (pos, col : Int) -> io (Int, Int)
swarSkipBitSet src w0 w1 pos col = do
  let len = sourceLen src
  p' <- swarSkipBitSetPos src len (clearLfBit64 w0) w1 pos
  pure (p', col + (p' - pos))

------------------------------------------------------------------------------
-- Lazy Reps (1998) Failure Memoization & PullOutcome
------------------------------------------------------------------------------

-- Fast raw `Buffer` bitset operations (zero `Nat`, zero `primIO` closures!).
setBitBuf : HasIO io => Buffer -> Int -> Int -> io ()
setBitBuf buf nBits bitIdx =
  if bitIdx >= 0 && bitIdx < nBits
    then do
      let wordOff = prim__shl_Int (prim__shr_Int bitIdx 6) 3
      let mask : Bits64 = prim__shl_Bits64 1 (prim__and_Bits64 (cast bitIdx) 63)
      cur <- getBits64 buf wordOff
      setBits64 buf wordOff (prim__or_Bits64 cur mask)
    else pure ()

testBitBuf : HasIO io => Buffer -> Int -> Int -> io Bool
testBitBuf buf nBits bitIdx =
  if bitIdx >= 0 && bitIdx < nBits
    then do
      let wordOff = prim__shl_Int (prim__shr_Int bitIdx 6) 3
      let mask : Bits64 = prim__shl_Bits64 1 (prim__and_Bits64 (cast bitIdx) 63)
      cur <- getBits64 buf wordOff
      pure (prim__and_Bits64 cur mask /= 0)
    else pure False

||| Internal state of lazy per-state Reps failure memoization.
||| `failed` (and `failedBuf`) remain `Nothing` until an actual backtrack out
||| of a state with `inNonAccCycle == 1` occurs (zero allocation on normal files).
public export
record LazyRepsState where
  constructor MkLazyRepsState
  hasBacktracked : Bool
  failed         : Maybe MutBitSet
  failedBits     : Int
  failedBuf      : Maybe Buffer

||| Mutable handle for per-state lazy Reps failure memoization shared across
||| repeated `scanNextToken` pull calls over the same `SourceBuf`.
public export
record LazyRepsMemo where
  constructor MkLazyRepsMemo
  btFlag   : Buffer
  stateRef : MutRef LazyRepsState

||| Create a fresh, unallocated `LazyRepsMemo` (allocates zero bitset memory
||| unless a scan actually backtracks out of a non-accepting cycle).
export
newLazyRepsMemo : HasIO io => io LazyRepsMemo
newLazyRepsMemo = do
  bf <- case !(newBuffer 1) of
          Just b  => do setBits8 b 0 0; pure b
          Nothing => emptyBuffer
  r <- newMutRef (MkLazyRepsState False Nothing 0 Nothing)
  pure (MkLazyRepsMemo bf r)

||| Query whether a `LazyRepsMemo` has ever triggered a cycle backtrack.
export
lazyRepsHasBacktracked : HasIO io => LazyRepsMemo -> io Bool
lazyRepsHasBacktracked m = do
  st <- readMutRef m.stateRef
  pure st.hasBacktracked

||| Query whether the underlying `MutBitSet` of a `LazyRepsMemo` was allocated.
export
lazyRepsIsAllocated : HasIO io => LazyRepsMemo -> io Bool
lazyRepsIsAllocated m = do
  st <- readMutRef m.stateRef
  case st.failed of
    Nothing => pure False
    Just _  => pure True

||| Result of a single `scanNextToken` pull-lexing step (zero `Token` heap object).
public export
data PullOutcome : Type where
  PullTok : (tokId : Int) -> (startByte : Int) -> (endByte : Int) ->
            (startLC : Bits64) -> (endLC : Bits64) ->
            (nextPos : Int) -> (nextLine : Int) -> (nextCol : Int) -> PullOutcome
  PullEof : (pos : Int) -> (line : Int) -> (col : Int) -> PullOutcome
  PullErr : LexError -> PullOutcome

public export
Eq PullOutcome where
  PullTok t1 s1 e1 sl1 el1 np1 nl1 nc1 == other = case other of
    PullTok t2 s2 e2 sl2 el2 np2 nl2 nc2 =>
      t1 == t2 && s1 == s2 && e1 == e2 && sl1 == sl2 && el1 == el2 &&
      np1 == np2 && nl1 == nl2 && nc1 == nc2
    PullEof _ _ _ => False
    PullErr _     => False
  PullEof p1 l1 c1 == other = case other of
    PullEof p2 l2 c2          => p1 == p2 && l1 == l2 && c1 == c2
    PullTok _ _ _ _ _ _ _ _   => False
    PullErr _                 => False
  PullErr e1 == other = case other of
    PullErr e2                => e1 == e2
    PullTok _ _ _ _ _ _ _ _   => False
    PullEof _ _ _             => False

public export
Show PullOutcome where
  show (PullTok tid sb eb slc elc np nl nc) =
    "PullTok " ++ show tid ++ " [" ++ show sb ++ ".." ++ show eb ++ ") " ++
    show (unpackLine slc) ++ ":" ++ show (unpackCol slc) ++ "-" ++
    show (unpackLine elc) ++ ":" ++ show (unpackCol elc) ++
    " next=" ++ show np ++ "(" ++ show nl ++ ":" ++ show nc ++ ")"
  show (PullEof p l c) =
    "PullEof " ++ show p ++ " (" ++ show l ++ ":" ++ show c ++ ")"
  show (PullErr e) = "PullErr (" ++ show e ++ ")"

------------------------------------------------------------------------------
-- Core Zero-Allocation DFA Scanner Engine (SWAR + Tail-Rec Loops + Lazy Reps)
------------------------------------------------------------------------------

SC_BYTES : Int
SC_BYTES = 104

stepLine : Bits8 -> Int -> Int
stepLine b line = if b == 10 then line + 1 else line

stepCol : Bits8 -> Int -> Int
stepCol b col =
  if b == 10 then 1
  else if prim__and_Bits8 b 0xc0 == 0x80 then col
  else col + 1

runSwarNonSpacePos : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int ->
                     Bits8 -> Int -> Int -> io Int
runSwarNonSpacePos dfa src len swTag st pos =
  if swTag == SWAR_RANGE_EXCEPT
    then do
      lo <- getBits8 dfa.swarP0 st
      hi <- getBits8 dfa.swarP1 st
      e1 <- getBits8 dfa.swarP2 st
      e2 <- getBits8 dfa.swarP3 st
      if e2 == 255
        then swarSkipRangeExc1Pos src len lo hi e1 pos
        else swarSkipRangeExc2Pos src len lo hi e1 e2 pos
    else if swTag == SWAR_RANGE
      then do
        lo <- getBits8 dfa.swarP0 st
        hi <- getBits8 dfa.swarP1 st
        swarSkipRangePos src len lo hi pos
      else if swTag == SWAR_IDENT
        then do
          au <- getBits8 dfa.swarP0 st
          swarSkipIdentPos src len (au /= 0) pos
        else if swTag == SWAR_BITSET
          then do
            let off8 = prim__shl_Int st 3
            w0 <- getBits64 dfa.swarBsLo off8
            w1 <- getBits64 dfa.swarBsHi off8
            swarSkipBitSetPos src len w0 w1 pos
          else pure pos

-- Tail-recursive failure-memo replay (zero `Nat`, zero per-step allocations!).
replayRun : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Buffer -> Int -> Int -> Buffer -> Int -> Int -> io Bool
replayRun FZ0 _ _ _ _ _ rsc rp rsOff = do
  setInt64 rsc 0 (cast rp)
  setInt64 rsc 8 (cast rsOff)
  pure True
replayRun (FS0 k) dfa src fBuf nBits stopAt rsc rp rsOff =
  if rp >= stopAt
    then pure False
    else do
      b <- byteAt src rp
      cls <- getBits8 dfa.classLut (cast b)
      entry <- getBits64 dfa.transPack (prim__shl_Int (rsOff + cast cls) 3)
      if entry == 0
        then pure False
        else do
          let rp1 = rp + 1
          let nextOff : Int = cast (prim__and_Bits64 (prim__shr_Bits64 entry 24) 0xffffff)
          if prim__and_Bits64 entry 8 /= 0
            then do
              let ns : Int = cast (prim__and_Bits64 (prim__shr_Bits64 entry 8) 0xffff)
              cIdx16 <- getInt16 dfa.cycleIdx (prim__shl_Int ns 1)
              let cIdx : Int = cast cIdx16
              if cIdx >= 0
                then setBitBuf fBuf nBits (rp1 * dfa.nCycleStates + cIdx)
                else pure ()
            else pure ()
          replayRun k dfa src fBuf nBits stopAt rsc rp1 nextOff

replayBin : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Buffer -> Int -> Int -> Buffer -> io Bool
replayBin FZ0 dfa src fBuf nBits stopAt rsc = do
  rp64 <- getInt64 rsc 0
  rs64 <- getInt64 rsc 8
  replayRun fuel256 dfa src fBuf nBits stopAt rsc (cast rp64) (cast rs64)
replayBin (FS0 k) dfa src fBuf nBits stopAt rsc = do
  cont <- replayBin k dfa src fBuf nBits stopAt rsc
  if cont then replayBin k dfa src fBuf nBits stopAt rsc else pure False

replayExp : HasIO io => List Fuel -> FastDfaBuf nTok -> SourceBuf -> Buffer -> Int -> Int -> Buffer -> io ()
replayExp [] _ _ _ _ _ _ = pure ()
replayExp (f :: fs) dfa src fBuf nBits stopAt rsc = do
  cont <- replayBin f dfa src fBuf nBits stopAt rsc
  if cont then replayExp fs dfa src fBuf nBits stopAt rsc else pure ()

recordBacktrackMemo : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int ->
                      Int -> Int -> Int -> Int -> Int -> Int ->
                      Maybe LazyRepsMemo -> io ()
recordBacktrackMemo dfa src len startPos lastAccKind lastAccState lastEnd stopAt hitMemo mMemo =
  case mMemo of
    Nothing => pure ()
    Just memo =>
      if not dfa.hasNonAccCycle || dfa.nCycleStates <= 0
        then pure ()
        else do
          st0 <- readMutRef memo.stateRef
          (nBits, fBuf) <- case st0.failedBuf of
            Just existing => pure (st0.failedBits, existing)
            Nothing => do
              let totInt : Int = (len + 1) * dfa.nCycleStates
              let nBytes : Int = prim__shl_Int (prim__shr_Int (totInt + 63) 6) 3
              freshMb <- newMutBitSet (cast totInt)
              fb <- case !(newBuffer (max 8 nBytes)) of
                      Just b  => do zeroBufBytes b (max 8 nBytes); pure b
                      Nothing => emptyBuffer
              writeMutRef memo.stateRef (MkLazyRepsState True (Just freshMb) totInt (Just fb))
              setBits8 memo.btFlag 0 1
              pure (totInt, fb)
          if not st0.hasBacktracked
            then setBits8 memo.btFlag 0 1
            else pure ()
          let rsOff0 = if lastAccKind >= 0 then lastAccState * dfa.nClasses else dfa.startOff
          let rp0    = if lastAccKind >= 0 then lastEnd else startPos
          let stop   = if hitMemo /= 0 then stopAt - 1 else stopAt
          if rp0 < stop && rsOff0 >= 0
            then do
              Just rsc <- newBuffer 16 | Nothing => pure ()
              cont <- replayRun fuel256 dfa src fBuf nBits stop rsc rp0 rsOff0
              if cont then replayExp ramp22 dfa src fBuf nBits stop rsc else pure ()
            else pure ()

-- Tail-recursive fast DFA loop (keeps all state in registers across 256 steps!).
dfaFastRun : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Buffer ->
             Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> io Bool
dfaFastRun FZ0 _ _ _ sc _ p l c sOff aK aSk aE aL aC aS cycF = do
  setInt64 sc 0 (cast p)
  setInt64 sc 8 (cast l)
  setInt64 sc 16 (cast c)
  setInt64 sc 24 (cast sOff)
  setInt64 sc 32 (cast aK)
  setInt64 sc 40 (cast aSk)
  setInt64 sc 48 (cast aE)
  setInt64 sc 56 (cast aL)
  setInt64 sc 64 (cast aC)
  setInt64 sc 72 (cast aS)
  setInt64 sc 80 (cast cycF)
  pure True
dfaFastRun (FS0 k) dfa src len sc spSc p l c sOff aK aSk aE aL aC aS cycF =
  if p >= len
    then do
      setInt64 sc 0 (cast p)
      setInt64 sc 32 (cast aK)
      setInt64 sc 40 (cast aSk)
      setInt64 sc 48 (cast aE)
      setInt64 sc 56 (cast aL)
      setInt64 sc 64 (cast aC)
      setInt64 sc 72 (cast aS)
      setInt64 sc 80 (cast cycF)
      pure False
    else do
      b <- byteAt src p
      cls <- getBits8 dfa.classLut (cast b)
      entry <- getBits64 dfa.transPack (prim__shl_Int (sOff + cast cls) 3)
      if entry == 0
        then do
          setInt64 sc 0 (cast p)
          setInt64 sc 32 (cast aK)
          setInt64 sc 40 (cast aSk)
          setInt64 sc 48 (cast aE)
          setInt64 sc 56 (cast aL)
          setInt64 sc 64 (cast aC)
          setInt64 sc 72 (cast aS)
          setInt64 sc 80 (cast cycF)
          pure False
        else do
          let p1 = p + 1
          let l1 = stepLine b l
          let c1 = stepCol b c
          let nextOff : Int = cast (prim__and_Bits64 (prim__shr_Bits64 entry 24) 0xffffff)
          let swTag : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 entry 4) 0x0f)
          let ns : Int = cast (prim__and_Bits64 (prim__shr_Bits64 entry 8) 0xffff)
          let isAcc = prim__and_Bits64 entry 2 /= 0
          let inCyc = prim__and_Bits64 entry 8 /= 0
          if swTag == SWAR_NONE
            then if isAcc
              then dfaFastRun k dfa src len sc spSc p1 l1 c1 nextOff
                     (cast (prim__shr_Bits64 entry 48))
                     (if prim__and_Bits64 entry 4 /= 0 then 1 else 0)
                     p1 l1 c1 ns 0
              else dfaFastRun k dfa src len sc spSc p1 l1 c1 nextOff
                     aK aSk aE aL aC aS (if inCyc then 1 else cycF)
            else if swTag == SWAR_SPACE
              then do
                spMask <- getBits8 dfa.swarP0 ns
                swarSkipSpaceVoid src len spMask spSc p1 l1 c1
                p2_64 <- getInt64 spSc 0
                l2_64 <- getInt64 spSc 8
                c2_64 <- getInt64 spSc 16
                let p2 : Int = cast p2_64
                let l2 : Int = cast l2_64
                let c2 : Int = cast c2_64
                if isAcc
                  then dfaFastRun k dfa src len sc spSc p2 l2 c2 nextOff
                         (cast (prim__shr_Bits64 entry 48))
                         (if prim__and_Bits64 entry 4 /= 0 then 1 else 0)
                         p2 l2 c2 ns 0
                  else dfaFastRun k dfa src len sc spSc p2 l2 c2 nextOff
                         aK aSk aE aL aC aS (if inCyc then 1 else cycF)
              else do
                p2 <- runSwarNonSpacePos dfa src len swTag ns p1
                let c2 = c1 + (p2 - p1)
                if isAcc
                  then dfaFastRun k dfa src len sc spSc p2 l1 c2 nextOff
                         (cast (prim__shr_Bits64 entry 48))
                         (if prim__and_Bits64 entry 4 /= 0 then 1 else 0)
                         p2 l1 c2 ns 0
                  else dfaFastRun k dfa src len sc spSc p2 l1 c2 nextOff
                         aK aSk aE aL aC aS (if inCyc then 1 else cycF)

dfaFastBin : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Buffer -> io Bool
dfaFastBin FZ0 dfa src len sc spSc = do
  p <- getInt64 sc 0
  l <- getInt64 sc 8
  c <- getInt64 sc 16
  sOff <- getInt64 sc 24
  aK <- getInt64 sc 32
  aSk <- getInt64 sc 40
  aE <- getInt64 sc 48
  aL <- getInt64 sc 56
  aC <- getInt64 sc 64
  aS <- getInt64 sc 72
  cycF <- getInt64 sc 80
  dfaFastRun fuel256 dfa src len sc spSc
    (cast p) (cast l) (cast c) (cast sOff) (cast aK) (cast aSk)
    (cast aE) (cast aL) (cast aC) (cast aS) (cast cycF)
dfaFastBin (FS0 k) dfa src len sc spSc = do
  cont <- dfaFastBin k dfa src len sc spSc
  if cont then dfaFastBin k dfa src len sc spSc else pure False

dfaFastExp : HasIO io => List Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Buffer -> io ()
dfaFastExp [] _ _ _ _ _ = pure ()
dfaFastExp (f :: fs) dfa src len sc spSc = do
  cont <- dfaFastBin f dfa src len sc spSc
  if cont then dfaFastExp fs dfa src len sc spSc else pure ()

-- Tail-recursive memo-aware DFA inner loop (zero `Nat`, raw `Buffer` bitset!).
dfaMemoRun : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Int -> Buffer -> Buffer ->
             Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> io Bool
dfaMemoRun FZ0 _ _ _ _ _ sc _ p l c sOff aK aSk aE aL aC aS cycF = do
  setInt64 sc 0 (cast p)
  setInt64 sc 8 (cast l)
  setInt64 sc 16 (cast c)
  setInt64 sc 24 (cast sOff)
  setInt64 sc 32 (cast aK)
  setInt64 sc 40 (cast aSk)
  setInt64 sc 48 (cast aE)
  setInt64 sc 56 (cast aL)
  setInt64 sc 64 (cast aC)
  setInt64 sc 72 (cast aS)
  setInt64 sc 80 (cast cycF)
  pure True
dfaMemoRun (FS0 k) dfa src len fBuf nBits sc spSc p l c sOff aK aSk aE aL aC aS cycF =
  if p >= len
    then do
      setInt64 sc 0 (cast p)
      setInt64 sc 32 (cast aK)
      setInt64 sc 40 (cast aSk)
      setInt64 sc 48 (cast aE)
      setInt64 sc 56 (cast aL)
      setInt64 sc 64 (cast aC)
      setInt64 sc 72 (cast aS)
      setInt64 sc 80 (cast cycF)
      pure False
    else do
      b <- byteAt src p
      cls <- getBits8 dfa.classLut (cast b)
      entry <- getBits64 dfa.transPack (prim__shl_Int (sOff + cast cls) 3)
      if entry == 0
        then do
          setInt64 sc 0 (cast p)
          setInt64 sc 32 (cast aK)
          setInt64 sc 40 (cast aSk)
          setInt64 sc 48 (cast aE)
          setInt64 sc 56 (cast aL)
          setInt64 sc 64 (cast aC)
          setInt64 sc 72 (cast aS)
          setInt64 sc 80 (cast cycF)
          pure False
        else do
          let p1 = p + 1
          let l1 = stepLine b l
          let c1 = stepCol b c
          let nextOff : Int = cast (prim__and_Bits64 (prim__shr_Bits64 entry 24) 0xffffff)
          let ns : Int = cast (prim__and_Bits64 (prim__shr_Bits64 entry 8) 0xffff)
          let isAcc = prim__and_Bits64 entry 2 /= 0
          let inCyc = prim__and_Bits64 entry 8 /= 0
          if isAcc
            then do
              let swTag : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 entry 4) 0x0f)
              let accK : Int = cast (prim__shr_Bits64 entry 48)
              let isSk : Int = if prim__and_Bits64 entry 4 /= 0 then 1 else 0
              if swTag == SWAR_NONE
                then dfaMemoRun k dfa src len fBuf nBits sc spSc p1 l1 c1 nextOff accK isSk p1 l1 c1 ns 0
                else if swTag == SWAR_SPACE
                  then do
                    spMask <- getBits8 dfa.swarP0 ns
                    swarSkipSpaceVoid src len spMask spSc p1 l1 c1
                    p2_64 <- getInt64 spSc 0
                    l2_64 <- getInt64 spSc 8
                    c2_64 <- getInt64 spSc 16
                    let p2 : Int = cast p2_64
                    let l2 : Int = cast l2_64
                    let c2 : Int = cast c2_64
                    dfaMemoRun k dfa src len fBuf nBits sc spSc p2 l2 c2 nextOff accK isSk p2 l2 c2 ns 0
                  else do
                    p2 <- runSwarNonSpacePos dfa src len swTag ns p1
                    let c2 = c1 + (p2 - p1)
                    dfaMemoRun k dfa src len fBuf nBits sc spSc p2 l1 c2 nextOff accK isSk p2 l1 c2 ns 0
            else if inCyc
              then do
                cIdx16 <- getInt16 dfa.cycleIdx (prim__shl_Int ns 1)
                let cIdx : Int = cast cIdx16
                hit <- if cIdx >= 0
                         then testBitBuf fBuf nBits (p1 * dfa.nCycleStates + cIdx)
                         else pure False
                if hit
                  then do
                    setInt64 sc 0 (cast p1)
                    setInt64 sc 32 (cast aK)
                    setInt64 sc 40 (cast aSk)
                    setInt64 sc 48 (cast aE)
                    setInt64 sc 56 (cast aL)
                    setInt64 sc 64 (cast aC)
                    setInt64 sc 72 (cast aS)
                    setInt64 sc 80 1
                    setInt64 sc 88 1
                    pure False
                  else dfaMemoRun k dfa src len fBuf nBits sc spSc p1 l1 c1 nextOff aK aSk aE aL aC aS 1
              else dfaMemoRun k dfa src len fBuf nBits sc spSc p1 l1 c1 nextOff aK aSk aE aL aC aS cycF

dfaMemoBin : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Int -> Buffer -> Buffer -> io Bool
dfaMemoBin FZ0 dfa src len fBuf nBits sc spSc = do
  p <- getInt64 sc 0
  l <- getInt64 sc 8
  c <- getInt64 sc 16
  sOff <- getInt64 sc 24
  aK <- getInt64 sc 32
  aSk <- getInt64 sc 40
  aE <- getInt64 sc 48
  aL <- getInt64 sc 56
  aC <- getInt64 sc 64
  aS <- getInt64 sc 72
  cycF <- getInt64 sc 80
  dfaMemoRun fuel256 dfa src len fBuf nBits sc spSc
    (cast p) (cast l) (cast c) (cast sOff) (cast aK) (cast aSk)
    (cast aE) (cast aL) (cast aC) (cast aS) (cast cycF)
dfaMemoBin (FS0 k) dfa src len fBuf nBits sc spSc = do
  cont <- dfaMemoBin k dfa src len fBuf nBits sc spSc
  if cont then dfaMemoBin k dfa src len fBuf nBits sc spSc else pure False

dfaMemoExp : HasIO io => List Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Int -> Buffer -> Buffer -> io ()
dfaMemoExp [] _ _ _ _ _ _ _ = pure ()
dfaMemoExp (f :: fs) dfa src len fBuf nBits sc spSc = do
  cont <- dfaMemoBin f dfa src len fBuf nBits sc spSc
  if cont then dfaMemoExp fs dfa src len fBuf nBits sc spSc else pure ()

runMemoTail : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Int -> Buffer -> Buffer ->
              Int -> Maybe LazyRepsMemo ->
              Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> io Bool
runMemoTail dfa src len fBuf nBits sc spSc startPos mMemo curP curL curC curOff aK aSk aS cycF = do
  setInt64 sc 88 0
  cont <- dfaMemoRun fuel256 dfa src len fBuf nBits sc spSc
            curP curL curC curOff aK aSk curP curL curC aS cycF
  if cont then dfaMemoExp ramp22 dfa src len fBuf nBits sc spSc else pure ()
  hitCyc64 <- getInt64 sc 80
  finalAccK64 <- getInt64 sc 32
  let finalAccK : Int = cast finalAccK64
  if hitCyc64 /= 0
    then do
      finalAccS64 <- getInt64 sc 72
      finalEnd64  <- getInt64 sc 48
      stopP64     <- getInt64 sc 0
      hMemo64     <- getInt64 sc 88
      recordBacktrackMemo dfa src len startPos finalAccK (cast finalAccS64) (cast finalEnd64) (cast stopP64) (cast hMemo64) mMemo
    else pure ()
  pure (finalAccK >= 0)

scanFastAfterFirst : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Buffer ->
                     Int -> Maybe LazyRepsMemo ->
                     Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> io Bool
scanFastAfterFirst dfa src len sc spSc startPos mMemo p2 l2 c2 nextOff0 accK0 accSk0 ns0 cycFlag0 =
  if p2 >= len
    then do
      if cycFlag0 /= 0
        then recordBacktrackMemo dfa src len startPos accK0 ns0 p2 p2 0 mMemo
        else pure ()
      setInt64 sc 32 (cast accK0)
      setInt64 sc 40 (cast accSk0)
      setInt64 sc 48 (cast p2)
      setInt64 sc 56 (cast l2)
      setInt64 sc 64 (cast c2)
      pure (accK0 >= 0)
    else do
      bNext <- byteAt src p2
      clsNext <- getBits8 dfa.classLut (cast bNext)
      eNext <- getBits64 dfa.transPack (prim__shl_Int (nextOff0 + cast clsNext) 3)
      if eNext == 0
        then do
          if cycFlag0 /= 0
            then recordBacktrackMemo dfa src len startPos accK0 ns0 p2 p2 0 mMemo
            else pure ()
          setInt64 sc 32 (cast accK0)
          setInt64 sc 40 (cast accSk0)
          setInt64 sc 48 (cast p2)
          setInt64 sc 56 (cast l2)
          setInt64 sc 64 (cast c2)
          pure (accK0 >= 0)
        else do
          let p3a = p2 + 1
          let l3a = stepLine bNext l2
          let c3a = stepCol bNext c2
          let nextOff1 : Int = cast (prim__and_Bits64 (prim__shr_Bits64 eNext 24) 0xffffff)
          let ns1 : Int = cast (prim__and_Bits64 (prim__shr_Bits64 eNext 8) 0xffff)
          let swTag1 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 eNext 4) 0x0f)
          let isAcc1 = prim__and_Bits64 eNext 2 /= 0
          let inCyc1 = prim__and_Bits64 eNext 8 /= 0
          p3 <- if swTag1 == SWAR_NONE
                  then pure p3a
                  else if swTag1 == SWAR_SPACE
                    then do
                      spMask <- getBits8 dfa.swarP0 ns1
                      swarSkipSpaceVoid src len spMask spSc p3a l3a c3a
                      p3_64 <- getInt64 spSc 0
                      pure (cast p3_64)
                    else runSwarNonSpacePos dfa src len swTag1 ns1 p3a
          l3 <- if swTag1 == SWAR_SPACE
                  then do l3_64 <- getInt64 spSc 8; pure (cast l3_64)
                  else pure l3a
          c3 <- if swTag1 == SWAR_SPACE
                  then do c3_64 <- getInt64 spSc 16; pure (cast c3_64)
                  else pure (c3a + (p3 - p3a))
          let accK1  : Int = if isAcc1 then cast (prim__shr_Bits64 eNext 48) else accK0
          let accSk1 : Int = if isAcc1 then (if prim__and_Bits64 eNext 4 /= 0 then 1 else 0) else accSk0
          let accE1  : Int = if isAcc1 then p3 else p2
          let accL1  : Int = if isAcc1 then l3 else l2
          let accC1  : Int = if isAcc1 then c3 else c2
          let accS1  : Int = if isAcc1 then ns1 else ns0
          let cycF1  : Int = if isAcc1 then 0 else (if inCyc1 then 1 else cycFlag0)
          if p3 >= len
            then do
              if cycF1 /= 0
                then recordBacktrackMemo dfa src len startPos accK1 accS1 accE1 p3 0 mMemo
                else pure ()
              setInt64 sc 32 (cast accK1)
              setInt64 sc 40 (cast accSk1)
              setInt64 sc 48 (cast accE1)
              setInt64 sc 56 (cast accL1)
              setInt64 sc 64 (cast accC1)
              pure (accK1 >= 0)
            else do
              bThird <- byteAt src p3
              clsThird <- getBits8 dfa.classLut (cast bThird)
              eThird <- getBits64 dfa.transPack (prim__shl_Int (nextOff1 + cast clsThird) 3)
              if eThird == 0
                then do
                  if cycF1 /= 0
                    then recordBacktrackMemo dfa src len startPos accK1 accS1 accE1 p3 0 mMemo
                    else pure ()
                  setInt64 sc 32 (cast accK1)
                  setInt64 sc 40 (cast accSk1)
                  setInt64 sc 48 (cast accE1)
                  setInt64 sc 56 (cast accL1)
                  setInt64 sc 64 (cast accC1)
                  pure (accK1 >= 0)
                else do
                  cont <- dfaFastRun fuel256 dfa src len sc spSc
                            p3 l3 c3 nextOff1 accK1 accSk1 accE1 accL1 accC1 accS1 cycF1
                  if cont then dfaFastExp ramp22 dfa src len sc spSc else pure ()
                  hitCyc64 <- getInt64 sc 80
                  finalAccK64 <- getInt64 sc 32
                  let finalAccK : Int = cast finalAccK64
                  if hitCyc64 /= 0
                    then do
                      finalAccS64 <- getInt64 sc 72
                      finalEnd64  <- getInt64 sc 48
                      stopP64     <- getInt64 sc 0
                      recordBacktrackMemo dfa src len startPos finalAccK (cast finalAccS64) (cast finalEnd64) (cast stopP64) 0 mMemo
                    else pure ()
                  pure (finalAccK >= 0)

scanRawAt : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Buffer ->
            Int -> Int -> Int -> Maybe LazyRepsMemo -> io Bool
scanRawAt dfa src len sc spSc startPos startLine startCol mMemo =
  if dfa.startOff < 0
    then do
      setInt64 sc 32 (-1)
      pure False
    else do
      b0 <- byteAt src startPos
      hitFL <- if dfa.hasFastLit
                 then do
                   let idx0 : Int = cast b0
                   litLen8 <- getBits8 dfa.fastLitMap idx0
                   if litLen8 == 0
                     then pure False
                     else if litLen8 == 1
                       then do
                         tp <- getBits32 dfa.fastLitTok (prim__shl_Int idx0 2)
                         let tid : Int = cast (prim__and_Bits32 tp 0xffff)
                         let sk  : Int = if prim__and_Bits32 tp 0x10000 /= 0 then 1 else 0
                         setInt64 sc 32 (cast tid)
                         setInt64 sc 40 (cast sk)
                         setInt64 sc 48 (cast (startPos + 1))
                         setInt64 sc 56 (cast startLine)
                         setInt64 sc 64 (cast (startCol + 1))
                         pure True
                       else if litLen8 <= 8
                         then do
                           let litLen : Int = cast litLen8
                           if startPos + litLen <= len
                             then do
                               w <- u64At src startPos
                               ew <- getBits64 dfa.fastLitWord (prim__shl_Int idx0 3)
                               mw <- getBits64 dfa.fastLitMask (prim__shl_Int idx0 3)
                               if prim__and_Bits64 w mw == ew
                                 then do
                                   tp <- getBits32 dfa.fastLitTok (prim__shl_Int idx0 2)
                                   let tid : Int = cast (prim__and_Bits32 tp 0xffff)
                                   let sk  : Int = if prim__and_Bits32 tp 0x10000 /= 0 then 1 else 0
                                   setInt64 sc 32 (cast tid)
                                   setInt64 sc 40 (cast sk)
                                   setInt64 sc 48 (cast (startPos + litLen))
                                   setInt64 sc 56 (cast startLine)
                                   setInt64 sc 64 (cast (startCol + litLen))
                                   pure True
                                 else pure False
                             else pure False
                         else pure False
                 else pure False
      if hitFL
        then pure True
        else do
          cls0 <- getBits8 dfa.classLut (cast b0)
          e0 <- getBits64 dfa.transPack (prim__shl_Int (dfa.startOff + cast cls0) 3)
          if e0 == 0
            then do
              setInt64 sc 32 (-1)
              pure False
            else do
              let p1 = startPos + 1
              let l1 = stepLine b0 startLine
              let c1 = stepCol b0 startCol
              let nextOff0 : Int = cast (prim__and_Bits64 (prim__shr_Bits64 e0 24) 0xffffff)
              let ns0 : Int = cast (prim__and_Bits64 (prim__shr_Bits64 e0 8) 0xffff)
              let isAcc0 = prim__and_Bits64 e0 2 /= 0
              let inCyc0 = prim__and_Bits64 e0 8 /= 0
              let swTag0 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 e0 4) 0x0f)
              btActive <- if dfa.hasNonAccCycle
                            then case mMemo of
                              Nothing   => pure False
                              Just memo => do
                                bf <- getBits8 memo.btFlag 0
                                pure (bf /= 0)
                            else pure False
              if not btActive
                then do
                  let accK0 : Int = if isAcc0 then cast (prim__shr_Bits64 e0 48) else -1
                  let accSk0 : Int = if isAcc0 && prim__and_Bits64 e0 4 /= 0 then 1 else 0
                  let cycFlag0 : Int = if not isAcc0 && inCyc0 then 1 else 0
                  if swTag0 == SWAR_NONE
                    then scanFastAfterFirst dfa src len sc spSc startPos mMemo p1 l1 c1 nextOff0 accK0 accSk0 ns0 cycFlag0
                    else if swTag0 == SWAR_SPACE
                      then do
                        spMask <- getBits8 dfa.swarP0 ns0
                        swarSkipSpaceVoid src len spMask spSc p1 l1 c1
                        p2_64 <- getInt64 spSc 0
                        l2_64 <- getInt64 spSc 8
                        c2_64 <- getInt64 spSc 16
                        scanFastAfterFirst dfa src len sc spSc startPos mMemo (cast p2_64) (cast l2_64) (cast c2_64) nextOff0 accK0 accSk0 ns0 cycFlag0
                      else do
                        p2 <- runSwarNonSpacePos dfa src len swTag0 ns0 p1
                        scanFastAfterFirst dfa src len sc spSc startPos mMemo p2 l1 (c1 + (p2 - p1)) nextOff0 accK0 accSk0 ns0 cycFlag0
                else case mMemo of
                  Nothing => pure False
                  Just memo => do
                    st <- readMutRef memo.stateRef
                    case st.failedBuf of
                      Nothing => do
                        let accK0 : Int = if isAcc0 then cast (prim__shr_Bits64 e0 48) else -1
                        let accSk0 : Int = if isAcc0 && prim__and_Bits64 e0 4 /= 0 then 1 else 0
                        let cycFlag0 : Int = if not isAcc0 && inCyc0 then 1 else 0
                        scanFastAfterFirst dfa src len sc spSc startPos mMemo p1 l1 c1 nextOff0 accK0 accSk0 ns0 cycFlag0
                      Just fBuf =>
                        let nBits = st.failedBits in
                        if isAcc0
                          then do
                            let accK0 : Int = cast (prim__shr_Bits64 e0 48)
                            let accSk0 : Int = if prim__and_Bits64 e0 4 /= 0 then 1 else 0
                            if swTag0 == SWAR_NONE
                              then runMemoTail dfa src len fBuf nBits sc spSc startPos mMemo p1 l1 c1 nextOff0 accK0 accSk0 ns0 0
                              else if swTag0 == SWAR_SPACE
                                then do
                                  spMask <- getBits8 dfa.swarP0 ns0
                                  swarSkipSpaceVoid src len spMask spSc p1 l1 c1
                                  p2_64 <- getInt64 spSc 0
                                  l2_64 <- getInt64 spSc 8
                                  c2_64 <- getInt64 spSc 16
                                  runMemoTail dfa src len fBuf nBits sc spSc startPos mMemo (cast p2_64) (cast l2_64) (cast c2_64) nextOff0 accK0 accSk0 ns0 0
                                else do
                                  p2 <- runSwarNonSpacePos dfa src len swTag0 ns0 p1
                                  runMemoTail dfa src len fBuf nBits sc spSc startPos mMemo p2 l1 (c1 + (p2 - p1)) nextOff0 accK0 accSk0 ns0 0
                          else if inCyc0
                            then do
                              cIdx16 <- getInt16 dfa.cycleIdx (prim__shl_Int ns0 1)
                              let cIdx : Int = cast cIdx16
                              hit0 <- if cIdx >= 0
                                        then testBitBuf fBuf nBits (p1 * dfa.nCycleStates + cIdx)
                                        else pure False
                              if hit0
                                then do
                                  setInt64 sc 32 (-1)
                                  pure False
                                else runMemoTail dfa src len fBuf nBits sc spSc startPos mMemo p1 l1 c1 nextOff0 (-1) 0 (-1) 1
                            else runMemoTail dfa src len fBuf nBits sc spSc startPos mMemo p1 l1 c1 nextOff0 (-1) 0 (-1) 0

------------------------------------------------------------------------------
-- Single-Token Pull-Lexing (`scanNextToken` — Zero-`newBuffer` Fast Path!)
------------------------------------------------------------------------------

pullSkipRun : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Buffer -> Buffer ->
              Maybe LazyRepsMemo -> Int -> Int -> Int -> io Bool
pullSkipRun FZ0 _ _ _ psc _ _ _ pos line col = do
  setInt64 psc 0 (cast pos)
  setInt64 psc 8 (cast line)
  setInt64 psc 16 (cast col)
  pure True
pullSkipRun (FS0 k) dfa src len psc rawSc spSc mMemo pos line col =
  if pos >= len
    then do
      setInt64 psc 0 (cast pos)
      setInt64 psc 8 (cast line)
      setInt64 psc 16 (cast col)
      setInt64 psc 88 2
      pure False
    else do
      ok <- scanRawAt dfa src len rawSc spSc pos line col mMemo
      if not ok
        then do
          b0 <- byteAt src pos
          setInt64 psc 0 (cast pos)
          setInt64 psc 8 (cast line)
          setInt64 psc 16 (cast col)
          setInt64 psc 88 3
          setInt64 psc 96 (cast b0)
          pure False
        else do
          accSkip64 <- getInt64 rawSc 40
          endP64 <- getInt64 rawSc 48
          endL64 <- getInt64 rawSc 56
          endC64 <- getInt64 rawSc 64
          let endP : Int = cast endP64
          let endL : Int = cast endL64
          let endC : Int = cast endC64
          if accSkip64 /= 0
            then if endP <= pos
              then do
                b0 <- byteAt src pos
                setInt64 psc 0 (cast pos)
                setInt64 psc 8 (cast line)
                setInt64 psc 16 (cast col)
                setInt64 psc 88 3
                setInt64 psc 96 (cast b0)
                pure False
              else pullSkipRun k dfa src len psc rawSc spSc mMemo endP endL endC
            else do
              accK64 <- getInt64 rawSc 32
              setInt64 psc 32 accK64
              setInt64 psc 40 (cast pos)
              setInt64 psc 48 (cast endP)
              setBits64 psc 56 (packLC line col)
              setBits64 psc 64 (packLC endL endC)
              setInt64 psc 72 (cast endL)
              setInt64 psc 80 (cast endC)
              setInt64 psc 88 1
              pure False

pullSkipBin : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Int -> Buffer -> Buffer -> Buffer ->
              Maybe LazyRepsMemo -> io Bool
pullSkipBin FZ0 dfa src len psc rawSc spSc mMemo = do
  p <- getInt64 psc 0
  l <- getInt64 psc 8
  c <- getInt64 psc 16
  pullSkipRun fuel256 dfa src len psc rawSc spSc mMemo (cast p) (cast l) (cast c)
pullSkipBin (FS0 k) dfa src len psc rawSc spSc mMemo = do
  cont <- pullSkipBin k dfa src len psc rawSc spSc mMemo
  if cont then pullSkipBin k dfa src len psc rawSc spSc mMemo else pure False

pullSkipExp : HasIO io => List Fuel -> FastDfaBuf nTok -> SourceBuf -> Int ->
              Buffer -> Buffer -> Buffer -> Maybe LazyRepsMemo -> io ()
pullSkipExp [] _ _ _ _ _ _ _ = pure ()
pullSkipExp (f :: fs) dfa src len psc rawSc spSc mMemo = do
  cont <- pullSkipBin f dfa src len psc rawSc spSc mMemo
  if cont then pullSkipExp fs dfa src len psc rawSc spSc mMemo else pure ()

scanNextTokenSlow : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int ->
                    Int -> Int -> Int -> Maybe LazyRepsMemo -> io PullOutcome
scanNextTokenSlow dfa src len pos line col mMemo = do
  Just rawSc <- newBuffer SC_BYTES | Nothing => do
    b0 <- byteAt src pos
    pure (PullErr (UnexpectedByte pos line col b0))
  Just spSc <- newBuffer 24 | Nothing => do
    b0 <- byteAt src pos
    pure (PullErr (UnexpectedByte pos line col b0))
  Just psc <- newBuffer 104 | Nothing => do
    b0 <- byteAt src pos
    pure (PullErr (UnexpectedByte pos line col b0))
  setInt64 psc 88 0
  cont <- pullSkipRun fuel256 dfa src len psc rawSc spSc mMemo pos line col
  if cont then pullSkipExp ramp22 dfa src len psc rawSc spSc mMemo else pure ()
  status <- getInt64 psc 88
  if status == 1
    then do
      tid64 <- getInt64 psc 32
      sb64  <- getInt64 psc 40
      eb64  <- getInt64 psc 48
      slc   <- getBits64 psc 56
      elc   <- getBits64 psc 64
      nl64  <- getInt64 psc 72
      nc64  <- getInt64 psc 80
      let eb : Int = cast eb64
      pure (PullTok (cast tid64) (cast sb64) eb slc elc eb (cast nl64) (cast nc64))
    else if status == 2
      then do
        ep64 <- getInt64 psc 0
        el64 <- getInt64 psc 8
        ec64 <- getInt64 psc 16
        pure (PullEof (cast ep64) (cast el64) (cast ec64))
      else do
        ep64 <- getInt64 psc 0
        el64 <- getInt64 psc 8
        ec64 <- getInt64 psc 16
        eb64 <- getInt64 psc 96
        pure (PullErr (UnexpectedByte (cast ep64) (cast el64) (cast ec64) (cast eb64)))

scanNextFastDispatch : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int ->
                       Int -> Int -> Int -> Int -> Bits8 -> Maybe LazyRepsMemo -> io PullOutcome
scanNextFastDispatch dfa src len pos line col idx0 litTag mMemo =
  if litTag == 1
    then do
      tp <- getBits32 dfa.fastLitTok (prim__shl_Int idx0 2)
      let tid : Int = cast (prim__and_Bits32 tp 0xffff)
      if prim__and_Bits32 tp 0x10000 == 0
        then pure (PullTok tid pos (pos + 1) (packLC line col) (packLC line (col + 1)) (pos + 1) line (col + 1))
        else scanNextTokenSlow dfa src len (pos + 1) line (col + 1) mMemo
    else if litTag >= 2 && litTag <= 8 && pos + cast {to = Int} litTag <= len
      then do
        let litLen : Int = cast litTag
        w <- u64At src pos
        ew <- getBits64 dfa.fastLitWord (prim__shl_Int idx0 3)
        mw <- getBits64 dfa.fastLitMask (prim__shl_Int idx0 3)
        if prim__and_Bits64 w mw == ew
          then do
            tp <- getBits32 dfa.fastLitTok (prim__shl_Int idx0 2)
            let tid : Int = cast (prim__and_Bits32 tp 0xffff)
            let np = pos + litLen
            let nc = col + litLen
            if prim__and_Bits32 tp 0x10000 == 0
              then pure (PullTok tid pos np (packLC line col) (packLC line nc) np line nc)
              else scanNextTokenSlow dfa src len np line nc mMemo
          else scanNextTokenSlow dfa src len pos line col mMemo
      else if litTag == FAST_DELIM_STR
        then do
          pw <- getBits64 dfa.fastLitWord (prim__shl_Int idx0 3)
          let lo : Bits8 = cast (prim__and_Bits64 pw 0xff)
          let hi : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 8) 0xff)
          let closeB : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 16) 0xff)
          let otherB : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 24) 0xff)
          p2 <- swarSkipRangeExc2Pos src len lo hi closeB otherB (pos + 1)
          if p2 < len
            then do
              bEnd <- byteAt src p2
              if bEnd == closeB
                then do
                  tp <- getBits32 dfa.fastLitTok (prim__shl_Int idx0 2)
                  let np = p2 + 1
                  let nc = col + (np - pos)
                  pure (PullTok (cast tp) pos np (packLC line col) (packLC line nc) np line nc)
                else scanNextTokenSlow dfa src len pos line col mMemo
            else scanNextTokenSlow dfa src len pos line col mMemo
        else if litTag == FAST_ACC_RANGE
          then do
            pw <- getBits64 dfa.fastLitWord (prim__shl_Int idx0 3)
            let rLo : Bits8 = cast (prim__and_Bits64 pw 0xff)
            let rHi : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 8) 0xff)
            let mode : Bits64 = prim__and_Bits64 (prim__shr_Bits64 pw 16) 0xff
            p2 <- if rLo <= rHi
                    then swarSkipRangePos src len rLo rHi (pos + 1)
                    else pure (pos + 1)
            doneFast <- if mode == 0 || p2 >= len
                          then pure True
                          else do
                            b2 <- byteAt src p2
                            if mode == 1
                              then let c1 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 24) 0xff)
                                       c2 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 32) 0xff)
                                       c3 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 40) 0xff)
                                   in pure (b2 /= c1 && b2 /= c2 && b2 /= c3)
                              else let minC : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 24) 0xff)
                                       maxC : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 32) 0xff)
                                   in pure (b2 < minC || b2 > maxC)
            if doneFast
              then do
                tp <- getBits32 dfa.fastLitTok (prim__shl_Int idx0 2)
                let nc = col + (p2 - pos)
                pure (PullTok (cast tp) pos p2 (packLC line col) (packLC line nc) p2 line nc)
              else scanNextTokenSlow dfa src len pos line col mMemo
          else if litTag == FAST_ACC_IDENT
            then do
              pw <- getBits64 dfa.fastLitWord (prim__shl_Int idx0 3)
              p2 <- swarSkipIdentPos src len (pw /= 0) (pos + 1)
              tp <- getBits32 dfa.fastLitTok (prim__shl_Int idx0 2)
              let nc = col + (p2 - pos)
              pure (PullTok (cast tp) pos p2 (packLC line col) (packLC line nc) p2 line nc)
            else scanNextTokenSlow dfa src len pos line col mMemo

scanNextFastLoop : HasIO io => Fuel -> FastDfaBuf nTok -> SourceBuf -> Int ->
                   Int -> Int -> Int -> Maybe LazyRepsMemo -> io PullOutcome
scanNextFastLoop FZ0 dfa src len pos line col mMemo =
  scanNextTokenSlow dfa src len pos line col mMemo
scanNextFastLoop (FS0 sf') dfa src len pos line col mMemo =
  if pos >= len
    then pure (PullEof pos line col)
    else do
      b0 <- byteAt src pos
      let idx0 : Int = cast b0
      litTag <- getBits8 dfa.fastLitMap idx0
      if litTag == FAST_SKIP_BYTE
        then scanNextFastLoop sf' dfa src len (pos + 1) line (col + 1) mMemo
        else if litTag == FAST_SKIP_LF
          then scanNextFastLoop sf' dfa src len (pos + 1) (line + 1) 1 mMemo
          else scanNextFastDispatch dfa src len pos line col idx0 litTag mMemo

scanNextFast0 : HasIO io => FastDfaBuf nTok -> SourceBuf -> Int ->
                Int -> Int -> Int -> Maybe LazyRepsMemo -> io PullOutcome
scanNextFast0 dfa src len pos line col mMemo =
  if pos >= len
    then pure (PullEof pos line col)
    else do
      b0 <- byteAt src pos
      let idx0 : Int = cast b0
      litTag <- getBits8 dfa.fastLitMap idx0
      if litTag == FAST_SKIP_BYTE
        then scanNextFastLoop fuel256 dfa src len (pos + 1) line (col + 1) mMemo
        else if litTag == FAST_SKIP_LF
          then scanNextFastLoop fuel256 dfa src len (pos + 1) (line + 1) 1 mMemo
          else scanNextFastDispatch dfa src len pos line col idx0 litTag mMemo

||| Pull-lex the next non-skip token starting at `(pos, line, col)` in `src`,
||| automatically skipping any `Skip` tokens in a tight zero-allocation loop.
||| Pass `Just memo` (from `newLazyRepsMemo`) to guarantee worst-case O(n) across
||| pathological unclosed-delimiter backtracks with zero overhead on normal inputs.
export
scanNextToken : HasIO io => FastDfaBuf nTok -> SourceBuf ->
                (pos, line, col : Int) -> Maybe LazyRepsMemo -> io PullOutcome
scanNextToken dfa src pos line col mMemo =
  let len = sourceLen src
  in if pos >= len
       then pure (PullEof pos line col)
       else do
         b0 <- byteAt src pos
         let idx0 : Int = cast b0
         litTag <- getBits8 dfa.fastLitMap idx0
         if litTag == FAST_SKIP_BYTE
           then scanNextFast0 dfa src len (pos + 1) line (col + 1) mMemo
           else if litTag == FAST_SKIP_LF
             then scanNextFast0 dfa src len (pos + 1) (line + 1) 1 mMemo
             else scanNextFastDispatch dfa src len pos line col idx0 litTag mMemo

------------------------------------------------------------------------------
-- Portable Growable SoA Tape Column Store (Zero `copyData`, Zero `MutRef`)
------------------------------------------------------------------------------

record TapeCols where
  constructor MkTapeCols
  tcCap     : Int
  tcTags    : Buffer
  tcAux     : Buffer
  tcByteOff : Buffer
  tcByteLen : Buffer
  tcStartLC : Buffer
  tcEndLC   : Buffer

allocTapeCols : HasIO io => Int -> io (Maybe TapeCols)
allocTapeCols reqCap = do
  let c = if reqCap < 16 then 16 else reqCap
  Just bTags <- newBuffer c                   | Nothing => pure Nothing
  Just bAux  <- newBuffer (prim__shl_Int c 2) | Nothing => pure Nothing
  Just bOff  <- newBuffer (prim__shl_Int c 2) | Nothing => pure Nothing
  Just bLen  <- newBuffer (prim__shl_Int c 2) | Nothing => pure Nothing
  Just bSLC  <- newBuffer (prim__shl_Int c 3) | Nothing => pure Nothing
  Just bELC  <- newBuffer (prim__shl_Int c 3) | Nothing => pure Nothing
  pure (Just (MkTapeCols c bTags bAux bOff bLen bSLC bELC))

growTapeCols : HasIO io => TapeCols -> (usedCount : Int) -> io (Maybe TapeCols)
growTapeCols old used = do
  let newCap = max 16 (old.tcCap + old.tcCap)
  Just nxt <- allocTapeCols newCap | Nothing => pure Nothing
  if used > 0
    then do
      copyBufBytesLocal old.tcTags    used                   nxt.tcTags
      copyBufBytesLocal old.tcAux     (prim__shl_Int used 2) nxt.tcAux
      copyBufBytesLocal old.tcByteOff (prim__shl_Int used 2) nxt.tcByteOff
      copyBufBytesLocal old.tcByteLen (prim__shl_Int used 2) nxt.tcByteLen
      copyBufBytesLocal old.tcStartLC (prim__shl_Int used 3) nxt.tcStartLC
      copyBufBytesLocal old.tcEndLC   (prim__shl_Int used 3) nxt.tcEndLC
    else pure ()
  pure (Just nxt)

writeTapeSlotNoAux : HasIO io => TapeCols -> (idx : Int) -> (tag : Bits8) ->
                     (byteOff : Int) -> (byteLen : Int) ->
                     (startLC : Bits64) -> (endLC : Bits64) -> io ()
writeTapeSlotNoAux cols idx tag off blen slc elc = do
  let off4 = prim__shl_Int idx 2
  let off8 = prim__shl_Int idx 3
  setBits8  cols.tcTags    idx  tag
  setBits32 cols.tcByteOff off4 (cast off)
  setBits32 cols.tcByteLen off4 (cast blen)
  setBits64 cols.tcStartLC off8 slc
  setBits64 cols.tcEndLC   off8 elc

writeTapeSlot : HasIO io => TapeCols -> (idx : Int) -> (tag : Bits8) -> (aux : Bits32) ->
                (byteOff : Int) -> (byteLen : Int) ->
                (startLC : Bits64) -> (endLC : Bits64) -> io ()
writeTapeSlot cols idx tag aux off blen slc elc = do
  let off4 = prim__shl_Int idx 2
  let off8 = prim__shl_Int idx 3
  setBits8  cols.tcTags    idx  tag
  if aux /= 0 then setBits32 cols.tcAux off4 aux else pure ()
  setBits32 cols.tcByteOff off4 (cast off)
  setBits32 cols.tcByteLen off4 (cast blen)
  setBits64 cols.tcStartLC off8 slc
  setBits64 cols.tcEndLC   off8 elc

freezeTapeDirect : HasIO io => TapeCols -> (count : Int) -> SourceBuf -> (eofLC : Bits64) -> io TokenTape
freezeTapeDirect cols0 count src eofLC = do
  cols <- if count + 3 > cols0.tcCap
            then case !(growTapeCols cols0 count) of
              Just g  => pure g
              Nothing => pure cols0
            else pure cols0
  let eofOff = sourceLen src
  writeTapeSlotNoAux cols count       TOK_END_INPUT eofOff 0 eofLC eofLC
  writeTapeSlotNoAux cols (count + 1) TOK_END_INPUT eofOff 0 eofLC eofLC
  writeTapeSlotNoAux cols (count + 2) TOK_END_INPUT eofOff 0 eofLC eofLC
  pure (MkTokenTape count cols.tcTags cols.tcAux cols.tcByteOff cols.tcByteLen cols.tcStartLC cols.tcEndLC src)

------------------------------------------------------------------------------
-- Batch Flat-Buffer SoA Lexing (`lexToTape` — Tail-Recursive Register Loop!)
------------------------------------------------------------------------------

-- Single pointer context passed into the tail-recursive `batchRun` loop so
-- LLVM keeps `(pos, line, col, cnt)` in CPU registers across 256 consecutive
-- tokens with ZERO per-token RC bumps and ZERO scratch-buffer traffic!
record BatchCtx (nTok : Nat) where
  constructor MkBatchCtx
  bcDfa      : FastDfaBuf nTok
  bcFastMap  : Buffer
  bcFastTok  : Buffer
  bcFastWord : Buffer
  bcFastMask : Buffer
  bcSrc      : SourceBuf
  bcLen      : Int
  bcCols     : TapeCols
  bcBsc      : Buffer
  bcRawSc    : Buffer
  bcSpSc     : Buffer
  bcMemo     : Maybe LazyRepsMemo

-- Cold fallback for tokens not handled directly by `fastLitMap` (e.g. negative
-- numbers, escaped/UTF-8 strings, floats, backtracking/Reps, or lex errors).
-- Writes updated `(pos, line, col, cnt)` into `ctx.bcBsc` and returns `True`
-- to continue or `False` on lex error (`status = 1`).
batchSlowStep : HasIO io => BatchCtx nTok -> Int -> Int -> Int -> Int -> io Bool
batchSlowStep ctx pos line col cnt = do
  ok <- scanRawAt ctx.bcDfa ctx.bcSrc ctx.bcLen ctx.bcRawSc ctx.bcSpSc pos line col ctx.bcMemo
  if not ok
    then do
      b0 <- byteAt ctx.bcSrc pos
      setInt64 ctx.bcBsc 0 (cast pos)
      setInt64 ctx.bcBsc 8 (cast line)
      setInt64 ctx.bcBsc 16 (cast col)
      setInt64 ctx.bcBsc 24 (cast cnt)
      setInt64 ctx.bcBsc 32 1
      setInt64 ctx.bcBsc 40 (cast b0)
      pure False
    else do
      accSkip64 <- getInt64 ctx.bcRawSc 40
      endP64    <- getInt64 ctx.bcRawSc 48
      endL64    <- getInt64 ctx.bcRawSc 56
      endC64    <- getInt64 ctx.bcRawSc 64
      let endP : Int = cast endP64
      let endL : Int = cast endL64
      let endC : Int = cast endC64
      if endP <= pos
        then do
          b0 <- byteAt ctx.bcSrc pos
          setInt64 ctx.bcBsc 0 (cast pos)
          setInt64 ctx.bcBsc 8 (cast line)
          setInt64 ctx.bcBsc 16 (cast col)
          setInt64 ctx.bcBsc 24 (cast cnt)
          setInt64 ctx.bcBsc 32 1
          setInt64 ctx.bcBsc 40 (cast b0)
          pure False
        else if accSkip64 == 0
          then do
            accK64 <- getInt64 ctx.bcRawSc 32
            writeTapeSlotNoAux ctx.bcCols cnt (cast accK64) pos (endP - pos)
              (packLC line col) (packLC endL endC)
            setInt64 ctx.bcBsc 0 (cast endP)
            setInt64 ctx.bcBsc 8 (cast endL)
            setInt64 ctx.bcBsc 16 (cast endC)
            setInt64 ctx.bcBsc 24 (cast (cnt + 1))
            pure True
          else do
            setInt64 ctx.bcBsc 0 (cast endP)
            setInt64 ctx.bcBsc 8 (cast endL)
            setInt64 ctx.bcBsc 16 (cast endC)
            setInt64 ctx.bcBsc 24 (cast cnt)
            pure True

-- Tail-recursive 256-token register-resident inner loop.
-- All hot paths (`FAST_SKIP_BYTE`, `FAST_SKIP_LF`, terminal literals `1..8`,
-- `FAST_DELIM_STR`, `FAST_ACC_RANGE`, `FAST_ACC_IDENT`) execute inline with
-- ZERO `dfa` ownership transfers, ZERO RC churn, and ZERO `tcAux` writes!
batchRun : HasIO io => Fuel -> BatchCtx nTok -> Int -> Int -> Int -> Int -> io Bool
batchRun FZ0 ctx pos line col cnt = do
  setInt64 ctx.bcBsc 0 (cast pos)
  setInt64 ctx.bcBsc 8 (cast line)
  setInt64 ctx.bcBsc 16 (cast col)
  setInt64 ctx.bcBsc 24 (cast cnt)
  pure True
batchRun (FS0 k) ctx pos line col cnt =
  if pos >= ctx.bcLen
    then do
      setInt64 ctx.bcBsc 0 (cast pos)
      setInt64 ctx.bcBsc 8 (cast line)
      setInt64 ctx.bcBsc 16 (cast col)
      setInt64 ctx.bcBsc 24 (cast cnt)
      pure False
    else do
      let src = ctx.bcSrc
      b0 <- byteAt src pos
      let idx0 : Int = cast b0
      tag <- getBits8 ctx.bcFastMap idx0
      if tag == FAST_SKIP_BYTE
        then batchRun k ctx (pos + 1) line (col + 1) cnt
        else if tag == FAST_SKIP_LF
          then batchRun k ctx (pos + 1) (line + 1) 1 cnt
          else if cnt + 3 >= ctx.bcCols.tcCap
            then do
              setInt64 ctx.bcBsc 0 (cast pos)
              setInt64 ctx.bcBsc 8 (cast line)
              setInt64 ctx.bcBsc 16 (cast col)
              setInt64 ctx.bcBsc 24 (cast cnt)
              setInt64 ctx.bcBsc 32 2
              pure False
            else do
              let len = ctx.bcLen
              let cols = ctx.bcCols
              if tag == 1
                then do
                  tp <- getBits32 ctx.bcFastTok (prim__shl_Int idx0 2)
                  let nextP = pos + 1
                  let nextC = col + 1
                  if prim__and_Bits32 tp 0x10000 == 0
                    then do
                      writeTapeSlotNoAux cols cnt (cast (prim__and_Bits32 tp 0xffff)) pos 1
                        (packLC line col) (packLC line nextC)
                      batchRun k ctx nextP line nextC (cnt + 1)
                    else batchRun k ctx nextP line nextC cnt
                else if tag >= 2 && tag <= 8 && pos + cast {to = Int} tag <= len
                  then do
                    let litLen : Int = cast tag
                    w <- u64At src pos
                    ew <- getBits64 ctx.bcFastWord (prim__shl_Int idx0 3)
                    mw <- getBits64 ctx.bcFastMask (prim__shl_Int idx0 3)
                    if prim__and_Bits64 w mw == ew
                      then do
                        tp <- getBits32 ctx.bcFastTok (prim__shl_Int idx0 2)
                        let nextP = pos + litLen
                        let nextC = col + litLen
                        if prim__and_Bits32 tp 0x10000 == 0
                          then do
                            writeTapeSlotNoAux cols cnt (cast (prim__and_Bits32 tp 0xffff)) pos litLen
                              (packLC line col) (packLC line nextC)
                            batchRun k ctx nextP line nextC (cnt + 1)
                          else batchRun k ctx nextP line nextC cnt
                      else do
                        ok <- batchSlowStep ctx pos line col cnt
                        if ok
                          then do
                            np <- getInt64 ctx.bcBsc 0
                            nl <- getInt64 ctx.bcBsc 8
                            nc <- getInt64 ctx.bcBsc 16
                            nn <- getInt64 ctx.bcBsc 24
                            batchRun k ctx (cast np) (cast nl) (cast nc) (cast nn)
                          else pure False
                  else if tag == FAST_DELIM_STR
                    then do
                      pw <- getBits64 ctx.bcFastWord (prim__shl_Int idx0 3)
                      let lo : Bits8 = cast (prim__and_Bits64 pw 0xff)
                      let hi : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 8) 0xff)
                      let closeB : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 16) 0xff)
                      let otherB : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 24) 0xff)
                      p2 <- swarSkipRangeExc2Pos src len lo hi closeB otherB (pos + 1)
                      if p2 < len
                        then do
                          bEnd <- byteAt src p2
                          if bEnd == closeB
                            then do
                              tp <- getBits32 ctx.bcFastTok (prim__shl_Int idx0 2)
                              let nextP = p2 + 1
                              let nextC = col + (nextP - pos)
                              writeTapeSlotNoAux cols cnt (cast tp) pos (nextP - pos)
                                (packLC line col) (packLC line nextC)
                              batchRun k ctx nextP line nextC (cnt + 1)
                            else do
                              ok <- batchSlowStep ctx pos line col cnt
                              if ok
                                then do
                                  np <- getInt64 ctx.bcBsc 0
                                  nl <- getInt64 ctx.bcBsc 8
                                  nc <- getInt64 ctx.bcBsc 16
                                  nn <- getInt64 ctx.bcBsc 24
                                  batchRun k ctx (cast np) (cast nl) (cast nc) (cast nn)
                                else pure False
                        else do
                          ok <- batchSlowStep ctx pos line col cnt
                          if ok
                            then do
                              np <- getInt64 ctx.bcBsc 0
                              nl <- getInt64 ctx.bcBsc 8
                              nc <- getInt64 ctx.bcBsc 16
                              nn <- getInt64 ctx.bcBsc 24
                              batchRun k ctx (cast np) (cast nl) (cast nc) (cast nn)
                            else pure False
                    else if tag == FAST_ACC_RANGE
                      then do
                        pw <- getBits64 ctx.bcFastWord (prim__shl_Int idx0 3)
                        let rLo : Bits8 = cast (prim__and_Bits64 pw 0xff)
                        let rHi : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 8) 0xff)
                        let mode : Bits64 = prim__and_Bits64 (prim__shr_Bits64 pw 16) 0xff
                        p2 <- if rLo <= rHi
                                then swarSkipRangePos src len rLo rHi (pos + 1)
                                else pure (pos + 1)
                        doneFast <- if mode == 0 || p2 >= len
                                      then pure True
                                      else do
                                        b2 <- byteAt src p2
                                        if mode == 1
                                          then let c1 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 24) 0xff)
                                                   c2 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 32) 0xff)
                                                   c3 : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 40) 0xff)
                                               in pure (b2 /= c1 && b2 /= c2 && b2 /= c3)
                                          else let minC : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 24) 0xff)
                                                   maxC : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 pw 32) 0xff)
                                               in pure (b2 < minC || b2 > maxC)
                        if doneFast
                          then do
                            tp <- getBits32 ctx.bcFastTok (prim__shl_Int idx0 2)
                            let nextC = col + (p2 - pos)
                            writeTapeSlotNoAux cols cnt (cast tp) pos (p2 - pos)
                              (packLC line col) (packLC line nextC)
                            batchRun k ctx p2 line nextC (cnt + 1)
                          else do
                            ok <- batchSlowStep ctx pos line col cnt
                            if ok
                              then do
                                np <- getInt64 ctx.bcBsc 0
                                nl <- getInt64 ctx.bcBsc 8
                                nc <- getInt64 ctx.bcBsc 16
                                nn <- getInt64 ctx.bcBsc 24
                                batchRun k ctx (cast np) (cast nl) (cast nc) (cast nn)
                              else pure False
                      else if tag == FAST_ACC_IDENT
                        then do
                          pw <- getBits64 ctx.bcFastWord (prim__shl_Int idx0 3)
                          p2 <- swarSkipIdentPos src len (pw /= 0) (pos + 1)
                          tp <- getBits32 ctx.bcFastTok (prim__shl_Int idx0 2)
                          let nextC = col + (p2 - pos)
                          writeTapeSlotNoAux cols cnt (cast tp) pos (p2 - pos)
                            (packLC line col) (packLC line nextC)
                          batchRun k ctx p2 line nextC (cnt + 1)
                        else do
                          ok <- batchSlowStep ctx pos line col cnt
                          if ok
                            then do
                              np <- getInt64 ctx.bcBsc 0
                              nl <- getInt64 ctx.bcBsc 8
                              nc <- getInt64 ctx.bcBsc 16
                              nn <- getInt64 ctx.bcBsc 24
                              batchRun k ctx (cast np) (cast nl) (cast nc) (cast nn)
                            else pure False

batchBin : HasIO io => Fuel -> BatchCtx nTok -> io Bool
batchBin FZ0 ctx = do
  p <- getInt64 ctx.bcBsc 0
  l <- getInt64 ctx.bcBsc 8
  c <- getInt64 ctx.bcBsc 16
  cnt <- getInt64 ctx.bcBsc 24
  batchRun fuel1024 ctx (cast p) (cast l) (cast c) (cast cnt)
batchBin (FS0 k) ctx = do
  cont <- batchBin k ctx
  if cont then batchBin k ctx else pure False

batchExp : HasIO io => List Fuel -> BatchCtx nTok -> io ()
batchExp [] _ = pure ()
batchExp (f :: fs) ctx = do
  cont <- batchBin f ctx
  if cont then batchExp fs ctx else pure ()

batchGrowLoop : HasIO io => Fuel -> BatchCtx nTok -> io TapeCols
batchGrowLoop FZ0 ctx = pure ctx.bcCols
batchGrowLoop (FS0 k) ctx = do
  setInt64 ctx.bcBsc 32 0
  batchExp ramp22 ctx
  status <- getInt64 ctx.bcBsc 32
  if status == 2
    then do
      cnt64 <- getInt64 ctx.bcBsc 24
      case !(growTapeCols ctx.bcCols (cast cnt64)) of
        Just cols' =>
          batchGrowLoop k (MkBatchCtx ctx.bcDfa ctx.bcFastMap ctx.bcFastTok ctx.bcFastWord ctx.bcFastMask
                             ctx.bcSrc ctx.bcLen cols' ctx.bcBsc ctx.bcRawSc ctx.bcSpSc ctx.bcMemo)
        Nothing => pure ctx.bcCols
    else pure ctx.bcCols

||| Batch-lex `src` directly into a flat `Buffer` Structure-of-Arrays `TokenTape`
||| with zero intermediate `List Token` allocation and automatic lazy Reps O(n)
||| protection on non-accepting DFA cycles.
export
lexToTape : HasIO io => FastDfaBuf nTok -> SourceBuf -> io (Either LexError TokenTape)
lexToTape dfa src = do
  let len = sourceLen src
  let initCap = max 16 (prim__shr_Int len 2 + prim__shr_Int len 3 + prim__shr_Int len 4 + 1)
  Just cols0 <- allocTapeCols initCap | Nothing => do
    tape <- emptyTokenTape src
    pure (Right tape)
  if len <= 0
    then do
      tape <- freezeTapeDirect cols0 0 src (packLC 1 1)
      pure (Right tape)
    else do
      Just bsc   <- newBuffer 64       | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      Just rawSc <- newBuffer SC_BYTES | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      Just spSc  <- newBuffer 24       | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      setInt64 bsc 0 0
      setInt64 bsc 8 1
      setInt64 bsc 16 1
      setInt64 bsc 24 0
      setInt64 bsc 32 0
      setInt64 bsc 40 0
      mMemo <- if dfa.hasNonAccCycle
                 then do
                   m <- newLazyRepsMemo
                   pure (Just m)
                 else pure Nothing
      let ctx0 = MkBatchCtx dfa dfa.fastLitMap dfa.fastLitTok dfa.fastLitWord dfa.fastLitMask
                   src len cols0 bsc rawSc spSc mMemo
      colsFinal <- batchGrowLoop fuel28 ctx0
      errF <- getInt64 bsc 32
      if errF == 1
        then do
          ep64 <- getInt64 bsc 0
          el64 <- getInt64 bsc 8
          ec64 <- getInt64 bsc 16
          eb64 <- getInt64 bsc 40
          pure (Left (UnexpectedByte (cast ep64) (cast el64) (cast ec64) (cast eb64)))
        else do
          cnt64 <- getInt64 bsc 24
          fl64  <- getInt64 bsc 8
          fc64  <- getInt64 bsc 16
          tape <- freezeTapeDirect colsFinal (cast cnt64) src (packLC (cast fl64) (cast fc64))
          pure (Right tape)

||| Copy `str` into a sentinel-padded `SourceBuf` and batch-lex directly into a
||| flat `TokenTape`.
export
lexStringToTape : HasIO io => FastDfaBuf nTok -> String -> io (Either LexError TokenTape)
lexStringToTape dfa str = do
  src <- sourceFromString str
  lexToTape dfa src

------------------------------------------------------------------------------
-- Multi-Mode Stateful Lexer Extension (Closed `Fin nModes`, Explicit Stack)
------------------------------------------------------------------------------

||| Mode-transition action fired upon matching a token in a multi-mode lexer.
public export
data ModeAction : (nModes : Nat) -> Type where
  StayMode     : ModeAction nModes
  PushMode     : Fin nModes -> ModeAction nModes
  PopMode      : ModeAction nModes
  EmitSkip     : ModeAction nModes
  SetAux       : Bits32 -> ModeAction nModes
  PushModeSkip : Fin nModes -> ModeAction nModes
  PopModeSkip  : ModeAction nModes

public export
Eq (ModeAction nModes) where
  StayMode == other = case other of
    StayMode       => True
    PushMode _     => False
    PopMode        => False
    EmitSkip       => False
    SetAux _       => False
    PushModeSkip _ => False
    PopModeSkip    => False
  PushMode m1 == other = case other of
    PushMode m2    => m1 == m2
    StayMode       => False
    PopMode        => False
    EmitSkip       => False
    SetAux _       => False
    PushModeSkip _ => False
    PopModeSkip    => False
  PopMode == other = case other of
    PopMode        => True
    StayMode       => False
    PushMode _     => False
    EmitSkip       => False
    SetAux _       => False
    PushModeSkip _ => False
    PopModeSkip    => False
  EmitSkip == other = case other of
    EmitSkip       => True
    StayMode       => False
    PushMode _     => False
    PopMode        => False
    SetAux _       => False
    PushModeSkip _ => False
    PopModeSkip    => False
  SetAux a1 == other = case other of
    SetAux a2      => a1 == a2
    StayMode       => False
    PushMode _     => False
    PopMode        => False
    EmitSkip       => False
    PushModeSkip _ => False
    PopModeSkip    => False
  PushModeSkip m1 == other = case other of
    PushModeSkip m2 => m1 == m2
    StayMode        => False
    PushMode _      => False
    PopMode         => False
    EmitSkip        => False
    SetAux _        => False
    PopModeSkip     => False
  PopModeSkip == other = case other of
    PopModeSkip    => True
    StayMode       => False
    PushMode _     => False
    PopMode        => False
    EmitSkip       => False
    SetAux _       => False
    PushModeSkip _ => False

public export
Show (ModeAction nModes) where
  show StayMode         = "StayMode"
  show (PushMode m)     = "PushMode " ++ show (finToNat m)
  show PopMode          = "PopMode"
  show EmitSkip         = "EmitSkip"
  show (SetAux a)       = "SetAux " ++ show a
  show (PushModeSkip m) = "PushModeSkip " ++ show (finToNat m)
  show PopModeSkip      = "PopModeSkip"

||| Closed multi-mode lexer specification over `nModes` modes and `nTok` shared
||| token kinds. Each mode owns its own compiled `FastDfaBuf nTok` and a total
||| transition table `onToken`.
public export
record MultiModeSpec (nModes : Nat) (nTok : Nat) where
  constructor MkMultiModeSpec
  startMode : Fin nModes
  modes     : Vect nModes (FastDfaBuf nTok)
  onToken   : Fin nModes -> Fin nTok -> ModeAction nModes

ACT_STAY      : Bits8
ACT_STAY      = 0

ACT_PUSH      : Bits8
ACT_PUSH      = 1

ACT_POP       : Bits8
ACT_POP       = 2

ACT_EMIT_SKIP : Bits8
ACT_EMIT_SKIP = 3

ACT_SET_AUX   : Bits8
ACT_SET_AUX   = 4

ACT_PUSH_SKIP : Bits8
ACT_PUSH_SKIP = 5

ACT_POP_SKIP  : Bits8
ACT_POP_SKIP  = 6

record ModeFrame (nModes : Nat) where
  constructor MkModeFrame
  returnMode : Fin nModes
  openByte   : Int
  openLC     : Bits64

record MultiModeRun (nModes : Nat) (nTok : Nat) where
  constructor MkMultiModeRun
  mmCurMode : Fin nModes
  mmStack   : List (ModeFrame nModes)

fillModeArray : HasIO io => MutArray nModes (FastDfaBuf nTok) ->
                MutArray nModes (Maybe LazyRepsMemo) ->
                List (Fin nModes) -> Vect nModes (FastDfaBuf nTok) -> io ()
fillModeArray _ _ [] _ = pure ()
fillModeArray modeArr memoArr (mf :: rest) dfas = do
  let d = index mf dfas
  writeMutArrayFin modeArr mf d
  mm <- if d.hasNonAccCycle
          then do
            m <- newLazyRepsMemo
            pure (Just m)
          else pure Nothing
  writeMutArrayFin memoArr mf mm
  fillModeArray modeArr memoArr rest dfas

fillActionRow : HasIO io => {nModes, nTok : Nat} -> Buffer -> Buffer -> Int ->
                (Fin nModes -> Fin nTok -> ModeAction nModes) ->
                Fin nModes -> List (Fin nTok) -> io ()
fillActionRow _ _ _ _ _ [] = pure ()
fillActionRow tagB argB base onTok mf (tf :: rest) = do
  let idx = base + finToInt tf
  case onTok mf tf of
    StayMode => do
      setBits8 tagB idx ACT_STAY
      setBits32 argB (prim__shl_Int idx 2) 0
    PushMode dst => do
      setBits8 tagB idx ACT_PUSH
      setBits32 argB (prim__shl_Int idx 2) (cast (finToInt dst))
    PopMode => do
      setBits8 tagB idx ACT_POP
      setBits32 argB (prim__shl_Int idx 2) 0
    EmitSkip => do
      setBits8 tagB idx ACT_EMIT_SKIP
      setBits32 argB (prim__shl_Int idx 2) 0
    SetAux a => do
      setBits8 tagB idx ACT_SET_AUX
      setBits32 argB (prim__shl_Int idx 2) a
    PushModeSkip dst => do
      setBits8 tagB idx ACT_PUSH_SKIP
      setBits32 argB (prim__shl_Int idx 2) (cast (finToInt dst))
    PopModeSkip => do
      setBits8 tagB idx ACT_POP_SKIP
      setBits32 argB (prim__shl_Int idx 2) 0
  fillActionRow tagB argB base onTok mf rest

fillActionTable : HasIO io => {nModes, nTok : Nat} -> Buffer -> Buffer -> Int ->
                  (Fin nModes -> Fin nTok -> ModeAction nModes) ->
                  List (Fin nModes) -> List (Fin nTok) -> io ()
fillActionTable _ _ _ _ [] _ = pure ()
fillActionTable tagB argB nTokInt onTok (mf :: rest) allToks = do
  fillActionRow tagB argB (finToInt mf * nTokInt) onTok mf allToks
  fillActionTable tagB argB nTokInt onTok rest allToks

record MultiModeCtx (nModes : Nat) (nTok : Nat) where
  constructor MkMultiModeCtx
  mcNTokInt : Int
  mcModeArr : MutArray nModes (FastDfaBuf nTok)
  mcMemoArr : MutArray nModes (Maybe LazyRepsMemo)
  mcActTag  : Buffer
  mcActArg  : Buffer
  mcSrc     : SourceBuf
  mcLen     : Int
  mcCols    : TapeCols
  mcRunRef  : MutRef (MultiModeRun nModes nTok)
  mcBsc     : Buffer
  mcRawSc   : Buffer
  mcSpSc    : Buffer

mmRun : HasIO io => {nModes, nTok : Nat} -> Fuel -> MultiModeCtx nModes nTok ->
        Int -> Int -> Int -> Int -> io Bool
mmRun FZ0 ctx pos line col cnt = do
  setInt64 ctx.mcBsc 0 (cast pos)
  setInt64 ctx.mcBsc 8 (cast line)
  setInt64 ctx.mcBsc 16 (cast col)
  setInt64 ctx.mcBsc 24 (cast cnt)
  pure True
mmRun {nModes} (FS0 k) ctx pos line col cnt =
  if pos >= ctx.mcLen
    then do
      setInt64 ctx.mcBsc 0 (cast pos)
      setInt64 ctx.mcBsc 8 (cast line)
      setInt64 ctx.mcBsc 16 (cast col)
      setInt64 ctx.mcBsc 24 (cast cnt)
      pure False
    else if cnt + 3 >= ctx.mcCols.tcCap
      then do
        setInt64 ctx.mcBsc 0 (cast pos)
        setInt64 ctx.mcBsc 8 (cast line)
        setInt64 ctx.mcBsc 16 (cast col)
        setInt64 ctx.mcBsc 24 (cast cnt)
        setInt64 ctx.mcBsc 32 2
        pure False
      else do
        runSt <- readMutRef ctx.mcRunRef
        let curM = runSt.mmCurMode
        dfa <- readMutArrayFin ctx.mcModeArr curM
        mMemo <- readMutArrayFin ctx.mcMemoArr curM
        ok <- scanRawAt dfa ctx.mcSrc ctx.mcLen ctx.mcRawSc ctx.mcSpSc pos line col mMemo
        if not ok
          then do
            b0 <- byteAt ctx.mcSrc pos
            setInt64 ctx.mcBsc 0 (cast pos)
            setInt64 ctx.mcBsc 8 (cast line)
            setInt64 ctx.mcBsc 16 (cast col)
            setInt64 ctx.mcBsc 24 (cast cnt)
            setInt64 ctx.mcBsc 32 1
            setInt64 ctx.mcBsc 40 (cast b0)
            pure False
          else do
            accK64    <- getInt64 ctx.mcRawSc 32
            accSkip64 <- getInt64 ctx.mcRawSc 40
            endP64    <- getInt64 ctx.mcRawSc 48
            endL64    <- getInt64 ctx.mcRawSc 56
            endC64    <- getInt64 ctx.mcRawSc 64
            let accK : Int = cast accK64
            let endP : Int = cast endP64
            let endL : Int = cast endL64
            let endC : Int = cast endC64
            if endP <= pos
              then do
                b0 <- byteAt ctx.mcSrc pos
                setInt64 ctx.mcBsc 0 (cast pos)
                setInt64 ctx.mcBsc 8 (cast line)
                setInt64 ctx.mcBsc 16 (cast col)
                setInt64 ctx.mcBsc 24 (cast cnt)
                setInt64 ctx.mcBsc 32 1
                setInt64 ctx.mcBsc 40 (cast b0)
                pure False
              else do
                let aIdx = finToInt curM * ctx.mcNTokInt + accK
                actTag <- if accK >= 0 && accK < ctx.mcNTokInt
                            then getBits8 ctx.mcActTag aIdx
                            else pure ACT_STAY
                actArg <- if accK >= 0 && accK < ctx.mcNTokInt
                            then getBits32 ctx.mcActArg (prim__shl_Int aIdx 2)
                            else pure 0
                let slc = packLC line col
                let elc = packLC endL endC
                let blen = endP - pos
                if actTag == ACT_STAY
                  then if accSkip64 == 0
                    then do
                      writeTapeSlot ctx.mcCols cnt (cast accK) 0 pos blen slc elc
                      mmRun k ctx endP endL endC (cnt + 1)
                    else mmRun k ctx endP endL endC cnt
                  else if actTag == ACT_PUSH
                    then do
                      let cnt1 = if accSkip64 == 0 then cnt + 1 else cnt
                      if accSkip64 == 0
                        then writeTapeSlot ctx.mcCols cnt (cast accK) 0 pos blen slc elc
                        else pure ()
                      case natToFin (cast actArg) nModes of
                        Nothing => pure ()
                        Just dstM =>
                          writeMutRef ctx.mcRunRef (MkMultiModeRun dstM (MkModeFrame curM pos slc :: runSt.mmStack))
                      mmRun k ctx endP endL endC cnt1
                    else if actTag == ACT_POP
                      then do
                        let cnt1 = if accSkip64 == 0 then cnt + 1 else cnt
                        if accSkip64 == 0
                          then writeTapeSlot ctx.mcCols cnt (cast accK) 0 pos blen slc elc
                          else pure ()
                        case runSt.mmStack of
                          [] => pure ()
                          (top :: restStk) =>
                            writeMutRef ctx.mcRunRef (MkMultiModeRun top.returnMode restStk)
                        mmRun k ctx endP endL endC cnt1
                      else if actTag == ACT_EMIT_SKIP
                        then mmRun k ctx endP endL endC cnt
                        else if actTag == ACT_SET_AUX
                          then if accSkip64 == 0
                            then do
                              writeTapeSlot ctx.mcCols cnt (cast accK) actArg pos blen slc elc
                              mmRun k ctx endP endL endC (cnt + 1)
                            else mmRun k ctx endP endL endC cnt
                          else if actTag == ACT_PUSH_SKIP
                            then do
                              case natToFin (cast actArg) nModes of
                                Nothing => pure ()
                                Just dstM =>
                                  writeMutRef ctx.mcRunRef (MkMultiModeRun dstM (MkModeFrame curM pos slc :: runSt.mmStack))
                              mmRun k ctx endP endL endC cnt
                            else do
                              case runSt.mmStack of
                                [] => pure ()
                                (top :: restStk) =>
                                  writeMutRef ctx.mcRunRef (MkMultiModeRun top.returnMode restStk)
                              mmRun k ctx endP endL endC cnt

mmBin : HasIO io => {nModes, nTok : Nat} -> Fuel -> MultiModeCtx nModes nTok -> io Bool
mmBin FZ0 ctx = do
  p <- getInt64 ctx.mcBsc 0
  l <- getInt64 ctx.mcBsc 8
  c <- getInt64 ctx.mcBsc 16
  cnt <- getInt64 ctx.mcBsc 24
  mmRun fuel256 ctx (cast p) (cast l) (cast c) (cast cnt)
mmBin (FS0 k) ctx = do
  cont <- mmBin k ctx
  if cont then mmBin k ctx else pure False

mmExp : HasIO io => {nModes, nTok : Nat} -> List Fuel -> MultiModeCtx nModes nTok -> io ()
mmExp [] _ = pure ()
mmExp (f :: fs) ctx = do
  cont <- mmBin f ctx
  if cont then mmExp fs ctx else pure ()

mmGrowLoop : HasIO io => {nModes, nTok : Nat} -> Fuel -> MultiModeCtx nModes nTok -> io TapeCols
mmGrowLoop FZ0 ctx = pure ctx.mcCols
mmGrowLoop (FS0 k) ctx = do
  setInt64 ctx.mcBsc 32 0
  mmExp ramp22 ctx
  status <- getInt64 ctx.mcBsc 32
  if status == 2
    then do
      cnt64 <- getInt64 ctx.mcBsc 24
      case !(growTapeCols ctx.mcCols (cast cnt64)) of
        Just cols' =>
          mmGrowLoop k (MkMultiModeCtx ctx.mcNTokInt ctx.mcModeArr ctx.mcMemoArr
                          ctx.mcActTag ctx.mcActArg ctx.mcSrc ctx.mcLen cols'
                          ctx.mcRunRef ctx.mcBsc ctx.mcRawSc ctx.mcSpSc)
        Nothing => pure ctx.mcCols
    else pure ctx.mcCols

||| Lex `src` using a closed multi-mode `MultiModeSpec` directly into the
||| unified flat `Buffer` SoA `TokenTape`. Reports `UnclosedDelimiter` with the
||| exact byte offset, line, and column of the unclosed opening delimiter if the
||| mode stack is non-empty at EOF.
export
lexMultiModeToTape : HasIO io => {nModes, nTok : Nat} ->
                     MultiModeSpec nModes nTok -> SourceBuf ->
                     io (Either LexError TokenTape)
lexMultiModeToTape {nModes} {nTok} spec src = do
  let len = sourceLen src
  let initCap = max 16 (prim__shr_Int len 2 + prim__shr_Int len 3 + prim__shr_Int len 4 + 1)
  Just cols0 <- allocTapeCols initCap | Nothing => do
    tape <- emptyTokenTape src
    pure (Right tape)
  if len <= 0
    then do
      tape <- freezeTapeDirect cols0 0 src (packLC 1 1)
      pure (Right tape)
    else do
      let nModesInt : Int = cast nModes
      let nTokInt   : Int = cast nTok
      let actCells  : Int = max 1 (nModesInt * nTokInt)
      Just actTagB <- newBuffer actCells                     | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      Just actArgB <- newBuffer (prim__shl_Int actCells 2)   | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      Just bsc     <- newBuffer 64                           | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      Just rawSc   <- newBuffer SC_BYTES                     | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      Just spSc    <- newBuffer 24                           | Nothing => do
        b0 <- byteAt src 0
        pure (Left (UnexpectedByte 0 1 1 b0))
      let initDfa = index spec.startMode spec.modes
      modeArr <- newMutArray nModes initDfa
      memoArr <- newMutArray nModes Nothing
      let allM = allFinsList nModes
      let allT = allFinsList nTok
      fillModeArray modeArr memoArr allM spec.modes
      fillActionTable actTagB actArgB nTokInt spec.onToken allM allT
      runRef <- newMutRef (MkMultiModeRun spec.startMode [])
      setInt64 bsc 0 0
      setInt64 bsc 8 1
      setInt64 bsc 16 1
      setInt64 bsc 24 0
      setInt64 bsc 32 0
      setInt64 bsc 40 0
      let ctx0 = MkMultiModeCtx nTokInt modeArr memoArr actTagB actArgB src len cols0 runRef bsc rawSc spSc
      colsFinal <- mmGrowLoop fuel28 ctx0
      errF <- getInt64 bsc 32
      if errF == 1
        then do
          ep64 <- getInt64 bsc 0
          el64 <- getInt64 bsc 8
          ec64 <- getInt64 bsc 16
          eb64 <- getInt64 bsc 40
          pure (Left (UnexpectedByte (cast ep64) (cast el64) (cast ec64) (cast eb64)))
        else do
          finalRun <- readMutRef runRef
          case finalRun.mmStack of
            (unclosed :: _) =>
              pure (Left (UnclosedDelimiter
                            unclosed.openByte
                            (unpackLine unclosed.openLC)
                            (unpackCol unclosed.openLC)))
            [] => do
              cnt64 <- getInt64 bsc 24
              fl64  <- getInt64 bsc 8
              fc64  <- getInt64 bsc 16
              tape <- freezeTapeDirect colsFinal (cast cnt64) src (packLC (cast fl64) (cast fc64))
              pure (Right tape)

||| Copy `str` into a sentinel-padded `SourceBuf` and lex with a `MultiModeSpec`
||| directly into a flat `TokenTape`.
export
lexStringMultiModeToTape : HasIO io => {nModes, nTok : Nat} ->
                           MultiModeSpec nModes nTok -> String ->
                           io (Either LexError TokenTape)
lexStringMultiModeToTape spec str = do
  src <- sourceFromString str
  lexMultiModeToTape spec src
