-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified Dense-Indexed SPPF Structure & Single Iterative Walker (`walkSppf`).
|||
||| Provides:
||| - Dense `Int`-indexed `SppfNode` / `PackedFamily` / `LeoStep` arenas (`IntArena`)
|||   with zero `Maybe` element boxing and zero `Nat` cursor overhead.
||| - Zero-`Nat` binary-split total loops (`whileBinary`, `forIntRange`) and
|||   direct growable `"HDT1"` event buffer encoder shared by `Det`, `Gll`, and `Sppf`.
||| - ONE unified iterative walker (`walkSppf`) supporting both strict unambiguity
|||   checking (`extractEvents`, `encodeSppfHdt1`) and deterministic first-branch
|||   extraction (`extractFirstEvents`), unrolling Leo right-recursion chains
|||   directly into outermost-first `TaskReduce` frames with zero call-stack recursion.
module Typecomb.Engine.Sppf

import Data.Bits
import Data.Buffer
import Data.IOArray.Prims
import Data.List
import Data.SnocList
import Typecomb.Core.Cursor
import Typecomb.Hadal.Tape

%default total

------------------------------------------------------------------------------
-- Zero-Nat-Cursor Binary-Split Total Loop Combinators (Shared by Det/Gll/Sppf)
------------------------------------------------------------------------------

||| Execute `step st` repeatedly up to `2^bits` times until `step` returns
||| `Left done`. Structural recursion is bounded by `bits` (<= 30), with ZERO
||| `Nat` cursor arithmetic per iteration.
export
whileBinary : HasIO io => (bits : Nat) -> st -> (st -> io (Either res st)) -> io (Either res st)
whileBinary Z st step = step st
whileBinary (S b) st step = do
  Right st1 <- whileBinary b st step
    | Left done => pure (Left done)
  whileBinary b st1 step

repeatIntBits32 : HasIO io =>
                  (bits : Nat) ->
                  (n : Bits32) ->
                  (idx : Int) ->
                  acc ->
                  (Int -> acc -> io (Either err acc)) ->
                  io (Either err (Int, acc))
repeatIntBits32 Z n idx acc step =
  if n == 0 then pure (Right (idx, acc))
  else do
    Right acc1 <- step idx acc
      | Left e => pure (Left e)
    pure (Right (idx + 1, acc1))
repeatIntBits32 (S b) n idx acc step =
  if n == 0 then pure (Right (idx, acc))
  else if n == 1 then do
    Right acc1 <- step idx acc
      | Left e => pure (Left e)
    pure (Right (idx + 1, acc1))
  else do
    let half = prim__shr_Bits32 n 1
    Right (idx1, acc1) <- repeatIntBits32 b half idx acc step
      | Left e => pure (Left e)
    Right (idx2, acc2) <- repeatIntBits32 b half idx1 acc1 step
      | Left e => pure (Left e)
    if (n .&. 1) == 0
      then pure (Right (idx2, acc2))
      else do
        Right acc3 <- step idx2 acc2
          | Left e => pure (Left e)
        pure (Right (idx2 + 1, acc3))

||| Execute `step i acc` for each machine `Int` `i` in `[lo, hi)` using a
||| binary-split `Bits32` counter (ZERO `Nat` cursor arithmetic).
export
forIntRange : HasIO io =>
              (lo : Int) -> (hi : Int) -> acc ->
              (Int -> acc -> io (Either err acc)) ->
              io (Either err acc)
forIntRange lo hi acc step =
  if lo >= hi then pure (Right acc)
  else do
    res <- repeatIntBits32 30 (cast (hi - lo)) lo acc step
    case res of
      Left e => pure (Left e)
      Right (_, finalAcc) => pure (Right finalAcc)

||| Pure binary-split `while` loop (max `2^bits` steps, recursion depth `bits`).
export
whileBinaryPure : (bits : Nat) -> st -> (st -> Either res st) -> Either res st
whileBinaryPure Z st step = step st
whileBinaryPure (S b) st step =
  case whileBinaryPure b st step of
    Left done => Left done
    Right st1 => whileBinaryPure b st1 step

------------------------------------------------------------------------------
-- Dense Int-Indexed Mutable Arena (`IntArena a`) — Zero Boxing, Zero Nat Math
------------------------------------------------------------------------------

copyArrayBits32 : (bits : Nat) -> (n : Bits32) -> (idx : Int) ->
                  ArrayData a -> ArrayData a -> PrimIO Int
copyArrayBits32 Z n idx src dst w =
  if n == 0 then MkIORes idx w
  else let MkIORes x w1 = prim__arrayGet src idx w
           MkIORes _ w2 = prim__arraySet dst idx x w1
       in MkIORes (idx + 1) w2
copyArrayBits32 (S b) n idx src dst w =
  if n == 0 then MkIORes idx w
  else if n == 1 then
    let MkIORes x w1 = prim__arrayGet src idx w
        MkIORes _ w2 = prim__arraySet dst idx x w1
    in MkIORes (idx + 1) w2
  else
    let half = prim__shr_Bits32 n 1
        MkIORes idx1 w1 = copyArrayBits32 b half idx src dst w
        MkIORes idx2 w2 = copyArrayBits32 b half idx1 src dst w1
    in if (n .&. 1) == 0
         then MkIORes idx2 w2
         else let MkIORes x w3 = prim__arrayGet src idx2 w2
                  MkIORes _ w4 = prim__arraySet dst idx2 x w3
              in MkIORes (idx2 + 1) w4

record IntArenaState (a : Type) where
  constructor MkIntArenaState
  iaLen : Int
  iaCap : Int
  iaDef : a
  iaBuf : ArrayData a

||| Dense growable `Int`-indexed mutable array backed directly by `ArrayData a`.
export
data IntArena : Type -> Type where
  MkIntArena : ArrayData (IntArenaState a) -> IntArena a

newIntArenaPrim : Int -> a -> PrimIO (ArrayData (IntArenaState a))
newIntArenaPrim initCap defVal w =
  let cap = if initCap < 8 then 8 else initCap
      MkIORes buf  w1 = prim__newArray cap defVal w
      MkIORes cell w2 = prim__newArray 1 (MkIntArenaState 0 cap defVal buf) w1
  in MkIORes cell w2

pushIntArenaPrim : ArrayData (IntArenaState a) -> a -> PrimIO Int
pushIntArenaPrim cell x w =
  let MkIORes st w1 = prim__arrayGet cell 0 w
      idx = st.iaLen
  in if idx < st.iaCap
       then let MkIORes _ w2 = prim__arraySet st.iaBuf idx x w1
                MkIORes _ w3 = prim__arraySet cell 0 (MkIntArenaState (idx + 1) st.iaCap st.iaDef st.iaBuf) w2
            in MkIORes idx w3
       else let newCap = if st.iaCap < 8 then 8 else st.iaCap + st.iaCap
                MkIORes newBuf w2 = prim__newArray newCap st.iaDef w1
                MkIORes _      w3 = copyArrayBits32 30 (cast idx) 0 st.iaBuf newBuf w2
                MkIORes _      w4 = prim__arraySet newBuf idx x w3
                MkIORes _      w5 = prim__arraySet cell 0 (MkIntArenaState (idx + 1) newCap st.iaDef newBuf) w4
            in MkIORes idx w5

popIntArenaPrim : ArrayData (IntArenaState a) -> PrimIO (Maybe a)
popIntArenaPrim cell w =
  let MkIORes st w1 = prim__arrayGet cell 0 w
  in if st.iaLen <= 0
       then MkIORes Nothing w1
       else let idx = st.iaLen - 1
                MkIORes x w2 = prim__arrayGet st.iaBuf idx w1
                MkIORes _ w3 = prim__arraySet cell 0 (MkIntArenaState idx st.iaCap st.iaDef st.iaBuf) w2
            in MkIORes (Just x) w3

readIntArenaPrim : ArrayData (IntArenaState a) -> Int -> PrimIO a
readIntArenaPrim cell idx w =
  let MkIORes st w1 = prim__arrayGet cell 0 w
  in if idx >= 0 && idx < st.iaLen
       then prim__arrayGet st.iaBuf idx w1
       else MkIORes st.iaDef w1

writeIntArenaPrim : ArrayData (IntArenaState a) -> Int -> a -> PrimIO ()
writeIntArenaPrim cell idx x w =
  let MkIORes st w1 = prim__arrayGet cell 0 w
  in if idx >= 0 && idx < st.iaLen
       then prim__arraySet st.iaBuf idx x w1
       else MkIORes () w1

clearIntArenaPrim : ArrayData (IntArenaState a) -> PrimIO ()
clearIntArenaPrim cell w =
  let MkIORes st w1 = prim__arrayGet cell 0 w
  in prim__arraySet cell 0 (MkIntArenaState 0 st.iaCap st.iaDef st.iaBuf) w1

export
newIntArena : HasIO io => (initCap : Int) -> (defVal : a) -> io (IntArena a)
newIntArena initCap defVal = MkIntArena <$> primIO (newIntArenaPrim initCap defVal)

export
lenIntArena : HasIO io => IntArena a -> io Int
lenIntArena (MkIntArena cell) = iaLen <$> primIO (prim__arrayGet cell 0)

export
pushIntArena : HasIO io => IntArena a -> a -> io Int
pushIntArena (MkIntArena cell) x = primIO (pushIntArenaPrim cell x)

export
popIntArena : HasIO io => IntArena a -> io (Maybe a)
popIntArena (MkIntArena cell) = primIO (popIntArenaPrim cell)

export
readIntArena : HasIO io => IntArena a -> Int -> io a
readIntArena (MkIntArena cell) idx = primIO (readIntArenaPrim cell idx)

export
writeIntArena : HasIO io => IntArena a -> Int -> a -> io ()
writeIntArena (MkIntArena cell) idx x = primIO (writeIntArenaPrim cell idx x)

export
clearIntArena : HasIO io => IntArena a -> io ()
clearIntArena (MkIntArena cell) = primIO (clearIntArenaPrim cell)

------------------------------------------------------------------------------
-- Shared SourceBuf Copy & Growable HDT1 Binary Event Buffer Writer
------------------------------------------------------------------------------

||| Clamp machine `Int` `x` into `[lo, hi]`.
export
clampInt : (lo, hi, x : Int) -> Int
clampInt lo hi x = if x < lo then lo else if x > hi then hi else x

||| Compute clamped byte span `(startByte, endByte)` in `[0, sourceLen tape.src]`
||| for token interval `[leftPos, rightPos)` of `tape`.
export
spanBytesOf : HasIO io => TokenTape -> (leftPos : Int) -> (rightPos : Int) -> io (Bits32, Bits32)
spanBytesOf tape leftPos rightPos = do
  let maxLen = sourceLen tape.src
  if leftPos < rightPos && leftPos >= 0 && rightPos <= tape.count
    then do
      s <- tapeOff tape leftPos
      e <- tapeEndOff tape (rightPos - 1)
      let s1 = clampInt 0 maxLen s
      let e1 = clampInt s1 maxLen e
      pure (cast s1, cast e1)
    else do
      rawOff <- if leftPos >= 0 && leftPos < tape.count
                  then tapeOff tape leftPos
                  else pure maxLen
      let o1 = clampInt 0 maxLen rawOff
      pure (cast o1, cast o1)

||| Copy `len` bytes from `src[srcOff .. srcOff + len)` to `dst[dstOff .. dstOff + len)`
||| using 8-byte `getBits64`/`setBits64` chunks plus a `< 8`-byte tail (consistent
||| with all scalar `getBitsN`/`setBitsN`/`getIntN`/`setIntN` accesses across both
||| stock Idris 2 and `idris-llvm`).
export
copyBufBytes : HasIO io => Buffer -> (srcOff, len : Int) -> Buffer -> (dstOff : Int) -> io ()
copyBufBytes src srcOff len dst dstOff =
  when (len > 0) $ do
    let fullWords = prim__shr_Int len 3
    let wordBytes = prim__shl_Int fullWords 3
    _ <- forIntRange 0 fullWords () $ \wi, () => do
      let off = prim__shl_Int wi 3
      w <- getBits64 src (srcOff + off)
      setBits64 dst (dstOff + off) w
      pure (Right {a = ()} ())
    _ <- forIntRange wordBytes len () $ \bi, () => do
      b <- getBits8 src (srcOff + bi)
      setBits8 dst (dstOff + bi) b
      pure (Right {a = ()} ())
    pure ()

||| Copy all bytes `[0, sourceLen src)` from a `SourceBuf` into `dst` at `dstOff`
||| using 8-byte `u64At` loads plus a `< 8`-byte tail (zero `String` allocation,
||| 100% bounds-safe on both stock Idris 2 and `idris-llvm`).
export
copySourceBytesToBuf : HasIO io => SourceBuf -> Buffer -> (dstOff : Int) -> io ()
copySourceBytesToBuf src dst dstOff = do
  let totalLen = sourceLen src
  when (totalLen > 0) $ do
    let fullWords = prim__shr_Int totalLen 3
    let wordBytes = prim__shl_Int fullWords 3
    _ <- forIntRange 0 fullWords () $ \wi, () => do
      let off = prim__shl_Int wi 3
      w <- u64At src off
      setBits64 dst (dstOff + off) w
      pure (Right {a = ()} ())
    _ <- forIntRange wordBytes totalLen () $ \bi, () => do
      b <- byteAt src bi
      setBits8 dst (dstOff + bi) b
      pure (Right {a = ()} ())
    pure ()

||| Growable flat `Buffer` accumulating 16-byte `"HDT1"` post-order events
||| starting at byte offset `48` (`hdt1HeaderBytes`).
export
record Hdt1EventWriter where
  constructor MkHdt1EventWriter
  ewCount : Int
  ewCap   : Int
  ewBuf   : Buffer

export
newHdt1EventWriter : HasIO io => (initEvents : Int) -> io (Maybe Hdt1EventWriter)
newHdt1EventWriter initEvents = do
  let cap = if initEvents < 32 then 32 else initEvents
  let bytes = hdt1HeaderBytes + prim__shl_Int cap 4
  Just buf <- newBuffer bytes
    | Nothing => pure Nothing
  pure (Just (MkHdt1EventWriter 0 cap buf))

growHdt1EventWriter : HasIO io => Hdt1EventWriter -> io (Maybe Hdt1EventWriter)
growHdt1EventWriter w = do
  let newCap = if w.ewCap < 32 then 32 else w.ewCap + w.ewCap
  let newBytes = hdt1HeaderBytes + prim__shl_Int newCap 4
  Just newBuf <- newBuffer newBytes
    | Nothing => pure Nothing
  let usedBytes = hdt1HeaderBytes + prim__shl_Int w.ewCount 4
  when (usedBytes > 0) (copyBufBytes w.ewBuf 0 usedBytes newBuf 0)
  pure (Just (MkHdt1EventWriter w.ewCount newCap newBuf))

writeHdt1EventRaw : HasIO io => Buffer -> Int -> TapeEvent -> io ()
writeHdt1EventRaw buf off (TapeTok tid aux s e) = do
  setBits32 buf off       (tid .&. hdt1IdMask)
  setBits32 buf (off + 4) aux
  setBits32 buf (off + 8) s
  setBits32 buf (off + 12) e
writeHdt1EventRaw buf off (TapeReduce rid bidx s e) = do
  setBits32 buf off       (hdt1TagMask .|. (rid .&. hdt1IdMask))
  setBits32 buf (off + 4) bidx
  setBits32 buf (off + 8) s
  setBits32 buf (off + 12) e

||| Append one `TapeEvent` directly into the growable `"HDT1"` writer buffer.
export
pushHdt1Event : HasIO io => Hdt1EventWriter -> TapeEvent -> io (Either TapeError Hdt1EventWriter)
pushHdt1Event w0 ev = do
  w <- if w0.ewCount >= w0.ewCap
         then do
           Just wg <- growHdt1EventWriter w0
             | Nothing => pure w0
           pure wg
         else pure w0
  if w.ewCount >= w.ewCap
    then pure (Left (ErrBufferAllocFailed (hdt1HeaderBytes + prim__shl_Int (w.ewCap + w.ewCap) 4)))
    else do
      let off = hdt1HeaderBytes + prim__shl_Int w.ewCount 4
      writeHdt1EventRaw w.ewBuf off ev
      pure (Right (MkHdt1EventWriter (w.ewCount + 1) w.ewCap w.ewBuf))

||| Finalize an `Hdt1EventWriter` into a self-contained, exact-size `"HDT1"`
||| binary `Buffer` (48-byte header + post-order events + embedded UTF-8 source).
export
finalizeHdt1Writer : HasIO io =>
                     Sha256Digest ->
                     SourceBuf ->
                     Hdt1EventWriter ->
                     io (Either TapeError (Buffer, Int))
finalizeHdt1Writer sha src w = do
  let textLen = sourceLen src
  let safeTextLen = if textLen < 0 then 0 else textLen
  let eventsBytes = prim__shl_Int w.ewCount 4
  let eventsEnd = hdt1HeaderBytes + eventsBytes
  let totalBytes = eventsEnd + safeTextLen
  Just outBuf <- newBuffer totalBytes
    | Nothing => pure (Left (ErrBufferAllocFailed totalBytes))
  setBits32 outBuf 0  hdt1Magic
  setBits32 outBuf 4  hdt1FlagUnambiguous
  setBits64 outBuf 8  sha.w0
  setBits64 outBuf 16 sha.w1
  setBits64 outBuf 24 sha.w2
  setBits64 outBuf 32 sha.w3
  setBits32 outBuf 40 (cast w.ewCount)
  setBits32 outBuf 44 (cast safeTextLen)
  when (eventsBytes > 0) (copyBufBytes w.ewBuf hdt1HeaderBytes eventsBytes outBuf hdt1HeaderBytes)
  copySourceBytesToBuf src outBuf eventsEnd
  pure (Right (outBuf, totalBytes))

------------------------------------------------------------------------------
-- Dense-Indexed SPPF Types (Closed Sums, Zero Cyclic Pointers)
------------------------------------------------------------------------------

||| Dense `Int` index into an `SppfForest`'s node arena (`-1` = absent).
public export
SppfNodeId : Type
SppfNodeId = Int

||| Closed classification of every SPPF node.
public export
data SppfKind : Type where
  SppfLeaf    : (tokId : Int) -> (tokPos : Int) -> (startByte : Int) -> (endByte : Int) -> SppfKind
  SppfEps     : (tokPos : Int) -> (byteOff : Int) -> SppfKind
  SppfNonterm : (stateId : Int) -> (origRule : Int) -> (leftPos : Int) -> (rightPos : Int) -> SppfKind
  SppfInter   : (stateId : Int) -> (branchIdx : Int) -> (dotPos : Int) -> (leftPos : Int) -> (rightPos : Int) -> SppfKind

public export
Eq SppfKind where
  SppfLeaf t1 p1 s1 e1 == other = case other of
    SppfLeaf t2 p2 s2 e2    => t1 == t2 && p1 == p2 && s1 == s2 && e1 == e2
    SppfEps _ _             => False
    SppfNonterm _ _ _ _     => False
    SppfInter _ _ _ _ _     => False
  SppfEps p1 b1 == other = case other of
    SppfEps p2 b2           => p1 == p2 && b1 == b2
    SppfLeaf _ _ _ _        => False
    SppfNonterm _ _ _ _     => False
    SppfInter _ _ _ _ _     => False
  SppfNonterm st1 r1 l1 ri1 == other = case other of
    SppfNonterm st2 r2 l2 ri2 => st1 == st2 && r1 == r2 && l1 == l2 && ri1 == ri2
    SppfLeaf _ _ _ _          => False
    SppfEps _ _               => False
    SppfInter _ _ _ _ _       => False
  SppfInter st1 br1 d1 l1 r1 == other = case other of
    SppfInter st2 br2 d2 l2 r2 => st1 == st2 && br1 == br2 && d1 == d2 && l1 == l2 && r1 == r2
    SppfLeaf _ _ _ _           => False
    SppfEps _ _                => False
    SppfNonterm _ _ _ _        => False

public export
Show SppfKind where
  show (SppfLeaf t p s e) =
    "SppfLeaf(tok=" ++ show t ++ ", pos=" ++ show p ++ ", span=" ++ show s ++ ".." ++ show e ++ ")"
  show (SppfEps p b) =
    "SppfEps(pos=" ++ show p ++ ", byte=" ++ show b ++ ")"
  show (SppfNonterm st r l ri) =
    "SppfNonterm(st=" ++ show st ++ ", rule=" ++ show r ++ ", " ++ show l ++ ".." ++ show ri ++ ")"
  show (SppfInter st br d l r) =
    "SppfInter(st=" ++ show st ++ ", br=" ++ show br ++ ", dot=" ++ show d ++ ", " ++ show l ++ ".." ++ show r ++ ")"

||| One binarized packed derivation alternative inside a `SppfNonterm` or `SppfInter`.
||| `leftChild = -1` / `rightChild = -1` denote absent children.
public export
record PackedFamily where
  constructor MkPackedFamily
  origRule   : Int
  origBranch : Int
  leftChild  : SppfNodeId
  rightChild : SppfNodeId

public export
Eq PackedFamily where
  a == b =
    a.origRule == b.origRule &&
    a.origBranch == b.origBranch &&
    a.leftChild == b.leftChild &&
    a.rightChild == b.rightChild

public export
Show PackedFamily where
  show f =
    "PackedFamily(rule=" ++ show f.origRule
      ++ ", br=" ++ show f.origBranch
      ++ ", l=" ++ show f.leftChild
      ++ ", r=" ++ show f.rightChild ++ ")"

||| One compressed right-recursive step in a Leo chain (`parentStep = -1` = outermost).
public export
record LeoStep where
  constructor MkLeoStep
  origRule   : Int
  origBranch : Int
  leftPos    : Int
  leftChild  : SppfNodeId
  parentStep : Int

public export
Eq LeoStep where
  a == b =
    a.origRule == b.origRule &&
    a.origBranch == b.origBranch &&
    a.leftPos == b.leftPos &&
    a.leftChild == b.leftChild &&
    a.parentStep == b.parentStep

public export
Show LeoStep where
  show s =
    "LeoStep(rule=" ++ show s.origRule
      ++ ", br=" ++ show s.origBranch
      ++ ", leftPos=" ++ show s.leftPos
      ++ ", left=" ++ show s.leftChild
      ++ ", parent=" ++ show s.parentStep ++ ")"

||| Packed Leo alternative attached to a `SppfNonterm`: unrolls `innerStepId`
||| outermost-first onto the unified walker's stack with `tailNodeId` at the leaf.
public export
record LeoFamily where
  constructor MkLeoFamily
  innerStepId : Int
  tailNodeId  : SppfNodeId

public export
Eq LeoFamily where
  a == b = a.innerStepId == b.innerStepId && a.tailNodeId == b.tailNodeId

public export
Show LeoFamily where
  show lf = "LeoFamily(step=" ++ show lf.innerStepId ++ ", tail=" ++ show lf.tailNodeId ++ ")"

||| One dense node in the SPPF node arena.
public export
record SppfNode where
  constructor MkSppfNode
  nodeId      : SppfNodeId
  kind        : SppfKind
  families    : List PackedFamily
  leoFamilies : List LeoFamily

public export
dummySppfNode : SppfNode
dummySppfNode = MkSppfNode (-1) (SppfEps 0 0) [] []

public export
dummyLeoStep : LeoStep
dummyLeoStep = MkLeoStep 0 0 0 (-1) (-1)

||| Closed typed ambiguity witness reported when any reachable SPPF node has
||| >= 2 distinct derivation alternatives.
public export
record AmbiguityWitness where
  constructor MkAmbiguityWitness
  origRule : Int
  leftPos  : Int
  rightPos : Int
  branchA  : Int
  branchB  : Int

public export
Eq AmbiguityWitness where
  a == b =
    a.origRule == b.origRule &&
    a.leftPos == b.leftPos &&
    a.rightPos == b.rightPos &&
    a.branchA == b.branchA &&
    a.branchB == b.branchB

public export
Show AmbiguityWitness where
  show w =
    "AmbiguityWitness(rule=" ++ show w.origRule
      ++ ", span=" ++ show w.leftPos ++ ".." ++ show w.rightPos
      ++ ", branches=" ++ show w.branchA ++ "|" ++ show w.branchB ++ ")"

||| Result of strict unambiguous SPPF extraction.
public export
data SppfOutcome : Type where
  Unambiguous : (events : List TapeEvent) -> SppfOutcome
  Ambiguous   : (witness : AmbiguityWitness) -> SppfOutcome

public export
Eq SppfOutcome where
  Unambiguous a == other = case other of
    Unambiguous b => a == b
    Ambiguous _   => False
  Ambiguous a == other = case other of
    Ambiguous b   => a == b
    Unambiguous _ => False

public export
Show SppfOutcome where
  show (Unambiguous evs) = "Unambiguous(" ++ show (length evs) ++ " events)"
  show (Ambiguous w)     = "Ambiguous(" ++ show w ++ ")"

||| Frozen dense-indexed SPPF forest paired with its root node ID and `TokenTape`.
public export
record SppfForest where
  constructor MkSppfForest
  nodes        : IntArena SppfNode
  nodeCount    : Int
  leoSteps     : IntArena LeoStep
  leoStepCount : Int
  rootId       : SppfNodeId
  tape         : TokenTape

export
sppfNodeCount : SppfForest -> Int
sppfNodeCount f = f.nodeCount

export
sppfRootId : SppfForest -> SppfNodeId
sppfRootId f = f.rootId

export
sppfTape : SppfForest -> TokenTape
sppfTape f = f.tape

export
sppfReadNode : HasIO io => SppfForest -> SppfNodeId -> io SppfNode
sppfReadNode f nid = readIntArena f.nodes nid

------------------------------------------------------------------------------
-- ONE Unified Iterative SPPF Walker (`walkSppf`)
-- Zero recursion on Idris call stack; zero `ApplyLeo` / `BuildLeo` frames!
------------------------------------------------------------------------------

data WalkTask : Type where
  TaskVisit  : (nodeId : SppfNodeId) -> WalkTask
  TaskReduce : (origRule : Int) -> (origBranch : Int) -> (startByte : Bits32) -> (endByte : Bits32) -> WalkTask

dummyWalkTask : WalkTask
dummyWalkTask = TaskVisit (-1)

unwindLeoOuterFirst : HasIO io =>
                      IntArena LeoStep ->
                      Int ->
                      io (List LeoStep)
unwindLeoOuterFirst stepsArena startStepId = do
  res <- whileBinary 26 (startStepId, the (List LeoStep) []) $ \(curId, acc) =>
    if curId < 0
      then pure (Left acc)
      else do
        st <- readIntArena stepsArena curId
        pure (Right (st.parentStep, st :: acc))
  case res of
    Left out     => pure out
    Right (_, a) => pure a

outermostLeoBranch : HasIO io => IntArena LeoStep -> Int -> io Int
outermostLeoBranch stepsArena stepId = do
  chain <- unwindLeoOuterFirst stepsArena stepId
  case chain of
    []       => pure 0
    (s :: _) => pure s.origBranch

pushLeoReduces : HasIO io =>
                 TokenTape ->
                 Int ->
                 IntArena WalkTask ->
                 List LeoStep ->
                 io ()
pushLeoReduces tape rightPos stack steps = do
  _ <- whileBinary 26 steps $ \cur =>
    case cur of
      [] => pure (Left ())
      (s :: rest) => do
        (sb, eb) <- spanBytesOf tape s.leftPos rightPos
        _ <- pushIntArena stack (TaskReduce s.origRule s.origBranch sb eb)
        pure (Right rest)
  pure ()

pushLeoLeftsInnerFirst : HasIO io => IntArena WalkTask -> List LeoStep -> io ()
pushLeoLeftsInnerFirst stack steps = do
  _ <- whileBinary 26 steps $ \cur =>
    case cur of
      [] => pure (Left ())
      (s :: rest) => do
        when (s.leftChild >= 0) $ do
          _ <- pushIntArena stack (TaskVisit s.leftChild)
          pure ()
        pure (Right rest)
  pure ()

reverseListGo : List a -> List a -> List a
reverseListGo [] acc = acc
reverseListGo (x :: xs) acc = reverseListGo xs (x :: acc)

reverseList : List a -> List a
reverseList xs = reverseListGo xs []

checkNontermAmbig : HasIO io =>
                    SppfForest ->
                    (origRule, leftPos, rightPos : Int) ->
                    List PackedFamily ->
                    List LeoFamily ->
                    io (Maybe AmbiguityWitness)
checkNontermAmbig forest origRule leftPos rightPos fams leos =
  case fams of
    (f1 :: f2 :: _) =>
      pure (Just (MkAmbiguityWitness origRule leftPos rightPos f1.origBranch f2.origBranch))
    [f1] => case leos of
      []        => pure Nothing
      (l1 :: _) => do
        brB <- outermostLeoBranch forest.leoSteps l1.innerStepId
        pure (Just (MkAmbiguityWitness origRule leftPos rightPos f1.origBranch brB))
    [] => case leos of
      (l1 :: l2 :: _) => do
        brA <- outermostLeoBranch forest.leoSteps l1.innerStepId
        brB <- outermostLeoBranch forest.leoSteps l2.innerStepId
        pure (Just (MkAmbiguityWitness origRule leftPos rightPos brA brB))
      []   => pure Nothing
      [_]  => pure Nothing

||| ONE unified iterative SPPF walker driving unambiguity checking, post-order
||| `TapeEvent` folding, first-branch extraction, and direct `"HDT1"` encoding.
|||
||| Unrolls Leo chains directly into outermost-first `TaskReduce` frames on the
||| single flat `IntArena WalkTask` stack — zero call-stack recursion!
export
walkSppf : HasIO io =>
           (failOnAmbig : Bool) ->
           SppfForest ->
           (init : acc) ->
           (step : acc -> TapeEvent -> io (Either err acc)) ->
           io (Either (Either AmbiguityWitness err) acc)
walkSppf failOnAmbig forest init step = do
  if forest.rootId < 0 || forest.rootId >= forest.nodeCount
    then pure (Right init)
    else do
      stack <- newIntArena 64 dummyWalkTask
      _ <- pushIntArena stack (TaskVisit forest.rootId)
      let maxLen = sourceLen forest.tape.src
      res <- whileBinary 28 init $ \acc => do
        mTask <- popIntArena stack
        case mTask of
          Nothing => pure (Left (Right acc))
          Just (TaskReduce origRule origBranch sb eb) => do
            r <- step acc (TapeReduce (cast origRule) (cast origBranch) sb eb)
            case r of
              Left e     => pure (Left (Left (Right e)))
              Right acc1 => pure (Right acc1)
          Just (TaskVisit nid) => do
            if nid < 0 || nid >= forest.nodeCount
              then pure (Right acc)
              else do
                node <- readIntArena forest.nodes nid
                case node.kind of
                  SppfLeaf tokId tokPos startByte endByte => do
                    aux <- if tokPos >= 0 && tokPos < forest.tape.count
                             then tapeAux forest.tape tokPos
                             else pure 0
                    let s1 = clampInt 0 maxLen startByte
                    let e1 = clampInt s1 maxLen endByte
                    r <- step acc (TapeTok (cast tokId) aux (cast s1) (cast e1))
                    case r of
                      Left e     => pure (Left (Left (Right e)))
                      Right acc1 => pure (Right acc1)
                  SppfEps _ _ =>
                    pure (Right acc)
                  SppfInter _ _ _ leftPos rightPos =>
                    case node.families of
                      [] => pure (Right acc)
                      (f1 :: f2 :: _) =>
                        if failOnAmbig
                          then pure (Left (Left (Left (MkAmbiguityWitness f1.origRule leftPos rightPos f1.origBranch f2.origBranch))))
                          else do
                            when (f1.rightChild >= 0) $ do
                              _ <- pushIntArena stack (TaskVisit f1.rightChild)
                              pure ()
                            when (f1.leftChild >= 0) $ do
                              _ <- pushIntArena stack (TaskVisit f1.leftChild)
                              pure ()
                            pure (Right acc)
                      [f1] => do
                        when (f1.rightChild >= 0) $ do
                          _ <- pushIntArena stack (TaskVisit f1.rightChild)
                          pure ()
                        when (f1.leftChild >= 0) $ do
                          _ <- pushIntArena stack (TaskVisit f1.leftChild)
                          pure ()
                        pure (Right acc)
                  SppfNonterm _ origRule leftPos rightPos => do
                    mAmb <- if failOnAmbig
                              then checkNontermAmbig forest origRule leftPos rightPos node.families node.leoFamilies
                              else pure Nothing
                    case mAmb of
                      Just witness => pure (Left (Left (Left witness)))
                      Nothing =>
                        case node.families of
                          (f1 :: _) => do
                            (sb, eb) <- spanBytesOf forest.tape leftPos rightPos
                            _ <- pushIntArena stack (TaskReduce f1.origRule f1.origBranch sb eb)
                            when (f1.rightChild >= 0) $ do
                              _ <- pushIntArena stack (TaskVisit f1.rightChild)
                              pure ()
                            when (f1.leftChild >= 0) $ do
                              _ <- pushIntArena stack (TaskVisit f1.leftChild)
                              pure ()
                            pure (Right acc)
                          [] =>
                            case node.leoFamilies of
                              [] => pure (Right acc)
                              (lf :: _) => do
                                outerFirst <- unwindLeoOuterFirst forest.leoSteps lf.innerStepId
                                -- Push TaskReduce outermost-first so innermost reduces first on LIFO stack.
                                pushLeoReduces forest.tape rightPos stack outerFirst
                                when (lf.tailNodeId >= 0) $ do
                                  _ <- pushIntArena stack (TaskVisit lf.tailNodeId)
                                  pure ()
                                -- Push leftChild innermost-first so outermost leftChild visits first on LIFO stack.
                                pushLeoLeftsInnerFirst stack (reverseList outerFirst)
                                pure (Right acc)
      case res of
        Left done      => pure done
        Right finalAcc => pure (Right finalAcc)

------------------------------------------------------------------------------
-- Public Extraction & Direct HDT1 Binary Encoding Entry Points
------------------------------------------------------------------------------

||| Check unambiguity and extract all post-order `TapeEvent`s in ONE iterative walk.
export
extractEvents : HasIO io => SppfForest -> io SppfOutcome
extractEvents forest = do
  res <- walkSppf True forest (the (SnocList TapeEvent) [<]) $ \snoc, ev =>
    pure (Right {a = ()} (snoc :< ev))
  case res of
    Left (Left witness) => pure (Ambiguous witness)
    Left (Right ())     => pure (Unambiguous [])
    Right snoc          => pure (Unambiguous (snoc <>> []))

||| Deterministic canonical first-branch extraction of post-order `TapeEvent`s
||| (never rejects on ambiguity; always follows the first derivation branch).
export
extractFirstEvents : HasIO io => SppfForest -> io (List TapeEvent)
extractFirstEvents forest = do
  res <- walkSppf False forest (the (SnocList TapeEvent) [<]) $ \snoc, ev =>
    pure (Right {a = ()} (snoc :< ev))
  case res of
    Left _     => pure []
    Right snoc => pure (snoc <>> [])

||| Emit a bit-exact, self-contained `"HDT1"` binary tape directly from an
||| unambiguous `SppfForest` in ONE iterative walk (no intermediate event list).
export
encodeSppfHdt1 : HasIO io => Sha256Digest -> SppfForest -> io (Either AmbiguityWitness (Buffer, Int))
encodeSppfHdt1 sha forest = do
  let initCap = max 32 (forest.tape.count + forest.tape.count)
  Just w0 <- newHdt1EventWriter initCap
    | Nothing => do
        b <- emptyBuffer
        pure (Right (b, 0))
  res <- walkSppf True forest w0 $ \w, ev => pushHdt1Event w ev
  case res of
    Left (Left witness) => pure (Left witness)
    Left (Right _) => do
      b <- emptyBuffer
      pure (Right (b, 0))
    Right finalW => do
      enc <- finalizeHdt1Writer sha forest.tape.src finalW
      case enc of
        Left _ => do
          b <- emptyBuffer
          pure (Right (b, 0))
        Right pair => pure (Right pair)
