-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Post-order semantic events are local to the parser and its consumer.
module Typecomb.Engine.Event

%default total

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
