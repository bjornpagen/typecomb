-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact intersection of a flattened token CFG with the global longest-match
||| scanner, projected to a CFG over bytes. TCB1 carries no semantic actions.
module Typecomb.Compile.ByteGrammar

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.SnocList
import Data.SortedMap as SM
import Data.Vect
import Typecomb.Core.BitMask
import Typecomb.Core.Finite
import Typecomb.Compile.Analyze
import Typecomb.Compile.Ir
import Typecomb.Lex.Dfa
import Typecomb.Lex.Rx

%default total

-- Negative scanner coordinates designate grammar rules. A scanner call
-- requesting -1 consumes zero or more skip tokens.
Node : Type
Node = (Int, Int)

-- A boundary leaves the old combined scanner alive. If any such scanner
-- accepts after another byte, the proposed shorter match cannot be maximal.
-- The second component records pending token lookahead, with -1 denoting EOF.
Context : Type
Context = (List Int, Maybe (List Int))

Start : Type
Start = (Node, Context)

SpanKey : Type
SpanKey = (Start, Context)

Symbol : Type
Symbol = Either ByteSet SpanKey

data Step = Call Node | Require (List Int)

record Row where
  constructor MkRow
  winner : Maybe Int
  arcs : List (Int, ByteSet, Int)

record Plan where
  constructor MkPlan
  rules : SortedMap Int (List (List Step))
  states : SortedMap Int Row
  reach : SortedMap Int (List Int)

-- Total worklist traversal. Every iteration either discovers a new fact,
-- advances a finite production or resumes one waiting continuation.
iterateBits : Nat -> (a -> Either b a) -> a -> Either b a
iterateBits Z step a = step a
iterateBits (S n) step a = case iterateBits n step a of
  Left b => Left b
  Right next => iterateBits n step next

numbers : List a -> List (Int, a)
numbers xs = go 0 xs
  where
    go : Int -> List a -> List (Int, a)
    go i [] = []
    go i (x :: xs) = (i,x) :: go (i+1) xs

flatten : {nTok : Nat} -> FlatSym nTok nSt -> List Step
flatten (SymCall target) = [Call (intOf target, -1)]
flatten (SymTok tok) = [Call (intOf tok, 0), Call (-1, 0)]
flatten (SymGuard positive mask) =
  let allowed = map (cast . finToNat) (filter (\t => member t mask == positive) (allFinsList nTok))
  in [Require (if positive then allowed else -1 :: allowed)]
flatten (SymControl _) = []

scanRows : CompiledDfa nTok -> List (Int, Row)
scanRows d =
  let classes = numbers (toList d.classSets)
      states = zip (toList d.acceptKind) (toList d.acceptIsSkip)
  in go 0 classes states (toList d.trans)
  where
    go : Int -> List (Int, ByteSet) -> List (Int16, Bool) -> List Int16 -> List (Int, Row)
    go i cls [] ts = []
    go i cls ((k, skip) :: ks) ts =
      let w : Maybe Int = if k < 0 then Nothing else Just (if skip then -1 else cast k)
          (targets, rest) = splitAt d.nClasses ts
          arcs = mapMaybe (\((c, bs), t) => if t < 0 then Nothing else Just (c, bs, cast t)) (zip cls targets)
      in (i, MkRow w arcs) :: go (i+1) cls ks rest

-- Filter impossible calls before exploring products with older scanners.
reachable : Nat -> List (Int, Row) -> SortedMap Int (List Int)
reachable fuel rows = go fuel SM.empty
  where
    go : Nat -> SortedMap Int (List Int) -> SortedMap Int (List Int)
    go Z acc = acc
    go (S left) acc =
      let step = \(i, r) =>
            let old = fromMaybe [] (SM.lookup i acc)
                more = concatMap (\(_,_,t) => fromMaybe [] (SM.lookup t acc)) r.arcs
            in (i, nub (maybe [] (\x => [x]) r.winner ++ old ++ more))
          next = SM.fromList (map step rows)
      in if SM.toList next == SM.toList acc then acc else go left next

-- Each intermediate scanner boundary has several possible exits. Sharing
-- adjacent pairs keeps unrelated exit choices out of the same production.
-- Real rule numbers are nonnegative and -1 belongs to the synthetic root.
record Rules where
  constructor MkRules
  fresh : Int
  defs : SortedMap Int (List (List Step))

pairGroups : Rules -> List (List Step) -> List (List Step) -> (Rules, List (List Step))
pairGroups rules rev (a :: b :: more) =
  let key = rules.fresh
      next = MkRules (key - 1) (SM.insert key [a ++ b] rules.defs)
  in pairGroups next ([Call (key, -1)] :: rev) more
pairGroups rules rev last = (rules, reverse rev ++ last)

-- Up to two interior joins need no additional layer. Keep the original
-- sequence flat when no scanner or lookahead state can cross boundaries.
factor : Nat -> Rules -> List (List Step) -> (Rules, List Step)
factor (S fuel) rules groups@(_ :: _ :: _ :: _ :: _) =
  let (next, paired) = pairGroups rules [] groups
  in factor fuel next paired
factor _ rules groups = (rules, concat groups)

planRules : {nTok : Nat} -> FlatGrammar nTok -> List (Int, Row) -> Rules
planRules g rows =
  let extended = any (\(_,r) => isJust r.winner && not (isNil r.arcs)) rows
      guarded = any (\s => any (\b => any guard b.rhs) s.branches) (toList g.states)
  in foldl (addState (extended || guarded)) (MkRules (-2) SM.empty) (toList g.states)
  where
    guard : FlatSym nTok nSt -> Bool
    guard (SymGuard _ _) = True
    guard _ = False

    addBranch : Bool -> (Rules, List (List Step)) -> FlatBranch nTok nSt -> (Rules, List (List Step))
    addBranch split (rules, alts) b =
      let (out, body) = if split then factor (length b.rhs) rules (map flatten b.rhs)
                        else (rules, concatMap flatten b.rhs)
      in (out, body :: alts)

    addState : Bool -> Rules -> FlatRuleState nTok nSt -> Rules
    addState split rules s =
      let (out, alts) = foldl (addBranch split) (rules, []) s.branches
      in { defs := SM.insert (intOf s.stateId) (reverse alts) out.defs } out

makePlan : {nTok : Nat} -> FlatGrammar nTok -> CompiledDfa nTok -> Plan
makePlan g d =
  let rows = scanRows d
  in MkPlan (planRules g rows).defs (SM.fromList rows) (reachable d.nStates rows)

rowOf : Plan -> Int -> Row
rowOf p s = fromMaybe (MkRow Nothing []) (SM.lookup s p.states)

advanceOlder : Plan -> Int -> List Int -> Maybe (List Int)
advanceOlder p c older = do
  let succ = mapMaybe (\s => lookup c (map (\(k,_,t) => (k,t)) (rowOf p s).arcs)) older
  if any (\s => isJust (rowOf p s).winner) succ
    then Nothing
    else Just (sort (nub succ))

record Task where
  constructor MkTask
  origin : Start
  emitted : List Symbol
  cursor : Context
  tail : List Step

record Wait where
  constructor MkWait
  origin : Start
  emitted : List Symbol
  tail : List Step

record Memo where
  constructor MkMemo
  waiters : List Wait
  exits : List Context

record Build where
  constructor MkBuild
  todo : List Task
  calls : SortedMap Start Memo
  bodies : SortedMap SpanKey (List (List Symbol))
  count : Int

-- DFA classes are global. At a particular product state, classes with
-- the same target and the same surviving scanners share one terminal.
mergeArc : (Int, List Int, ByteSet) -> List (Int, List Int, ByteSet) -> List (Int, List Int, ByteSet)
mergeArc arc [] = [arc]
mergeArc arc@(t, older, bs) (hd@(dest, alive, mask) :: rest) =
  if t == dest && older == alive then (dest, alive, unionBS bs mask) :: rest
  else hd :: mergeArc arc rest

beginCall : Plan -> Start -> List Task
beginCall p key@((want, state), ctx@(older, guard)) =
  if state < 0
    then map (MkTask key [] ctx) (fromMaybe [] (SM.lookup want p.rules))
    else if want >= 0 && not (maybe True (elem want) guard)
      then []
      else
        let row = rowOf p state
            nextOlder = if isNil row.arcs then older else sort (nub (state :: older))
            close = if state == 0 && want < 0 then [MkTask key [] ctx []]
                    else if row.winner /= Just want then []
                    else if want < 0 then [MkTask key [] (nextOlder, guard) [Call (-1, 0)]]
                    else [MkTask key [] (nextOlder, Nothing) []]
            shift = \(c, bs, t) =>
              if not (elem want (fromMaybe [] (SM.lookup t p.reach))) then Nothing
              else case advanceOlder p c older of
                Nothing => Nothing
                Just alive => Just (t, alive, bs)
            transitions = foldl (flip mergeArc) [] (mapMaybe shift row.arcs)
            task = \(t,alive,bs) => MkTask key [Left bs] (alive,guard) [Call (want,t)]
        in close ++ map task transitions

resume : Start -> Wait -> Context -> Task
resume key w dest = MkTask w.origin (Right (key,dest) :: w.emitted) dest w.tail

advance : Plan -> Task -> Build -> Build
advance p (MkTask src rev ctx (Require allowed :: rest)) b =
  let accepted = maybe allowed (\prev => filter (\k => elem k prev) allowed) (snd ctx)
  in if isNil accepted then b else
       { todo := MkTask src rev (fst ctx, Just accepted) rest :: b.todo } b
advance p (MkTask src rev ctx (Call target :: rest)) b =
  let key = (target, ctx)
      waiter = MkWait src rev rest
      existing = SM.lookup key b.calls
      memo = fromMaybe (MkMemo [] []) existing
      pending = case existing of
        Nothing => beginCall p key
        Just m => map (resume key waiter) m.exits
      updated = MkMemo (waiter :: memo.waiters) memo.exits
  in { calls := SM.insert key updated b.calls, todo := pending ++ b.todo } b
advance p (MkTask src rev ctx []) b =
  let key = (src, ctx)
      rhs = reverse rev
      existing = SM.lookup key b.bodies
      old = fromMaybe [] existing
      bodies = SM.insert key (rhs :: old) b.bodies
      done = { bodies := bodies, count := b.count + 1 } b
  in case existing of
       Just alts => if elem rhs alts then b else done
       Nothing =>
         let memo = fromMaybe (MkMemo [] []) (SM.lookup src b.calls)
             pending = map (\w => resume src w ctx) memo.waiters
             updated = MkMemo memo.waiters (ctx :: memo.exits)
         in { calls := SM.insert src updated b.calls, todo := pending ++ b.todo } done

root : Start
root = ((-1,-1), ([], Nothing))

derive : Plan -> Int -> Either String Build
derive plan entry =
  let initial = MkTask root [] (snd root) [Call (-1,0), Call (entry,-1)]
      state = MkBuild [initial] (SM.insert root (MkMemo [] []) SM.empty) SM.empty 0
  in case iterateBits 24 process state of
       Left result => result
       Right _ => Left "TCB1 product exceeds work budget"
  where
    process : Build -> Either (Either String Build) Build
    process b = case b.todo of
      [] => Left (Right b)
      t :: rest => if b.count >= 100000
        then Left (Left "TCB1 product exceeds production budget")
        else Right (advance plan t ({ todo := rest } b))

record PackedGrammar where
  constructor MkPackedGrammar
  frontier : List SpanKey
  ids : SortedMap SpanKey Bits32
  sets : SortedMap ByteSet Bits32
  bytes : SnocList ByteSet
  symbols : SnocList Bits32
  productions : SnocList Bits32
  rules : SnocList Bits32
  ns : Bits32
  np : Bits32
  nr : Bits32
  nb : Bits32

intern : PackedGrammar -> Symbol -> PackedGrammar
intern g (Left bs) =
  let existing = SM.lookup bs g.sets
      word = 0x80000000 .|. fromMaybe g.nb existing
      out = { symbols := g.symbols :< word, ns := g.ns+1 } g
  in case existing of
       Just _ => out
       Nothing => { sets := SM.insert bs g.nb g.sets, bytes := g.bytes :< bs, nb := g.nb+1 } out
intern g (Right key) =
  let existing = SM.lookup key g.ids
      word = fromMaybe g.nr existing
      out = { symbols := g.symbols :< word, ns := g.ns+1 } g
  in case existing of
       Just _ => out
       Nothing => { ids := SM.insert key g.nr g.ids, frontier := g.frontier ++ [key], nr := g.nr+1 } out

addRhs : PackedGrammar -> List Symbol -> PackedGrammar
addRhs g rhs =
  let out = foldl intern g rhs
  in { np := out.np+1, productions := out.productions :< out.ns } out

addRule : PackedGrammar -> List (List Symbol) -> PackedGrammar
addRule g rhss =
  let out = foldl addRhs g rhss
  in { rules := out.rules :< out.np } out

-- Traversal from completed roots drops productive subparses which were
-- predicted but belong to no complete derivation.
compact : Build -> Either String PackedGrammar
compact b =
  let exits = maybe [] exits (SM.lookup root b.calls)
      ends = filter (\(_,guard) => maybe True (elem (-1)) guard) exits
      rhss = nub (concatMap (\dest => fromMaybe [] (SM.lookup (root,dest) b.bodies)) ends)
      initial = MkPackedGrammar [] SM.empty SM.empty [<] [<] [<] [<] 0 0 1 0
  in if isNil rhss then Left "TCB1 language is empty"
     else case iterateBits 17 step (addRule initial rhss) of
       Left result => result
       Right _ => Left "TCB1 grammar exceeds rule budget"
  where
    step : PackedGrammar -> Either (Either String PackedGrammar) PackedGrammar
    step g =
      if g.np > 100000 || g.nr > 100000 then Left (Left "TCB1 grammar exceeds production budget")
      else if g.ns > 400000 || g.ns + g.np > 400000 then Left (Left "TCB1 grammar exceeds symbol budget")
      else if g.nb > 20000 then Left (Left "TCB1 grammar exceeds byte-set budget")
      else case g.frontier of
        [] => Left (Right g)
        key :: more =>
          case SM.lookup key b.bodies of
            Nothing => Left (Left "TCB1 missing completed rule")
            Just alts => Right (addRule ({ frontier := more } g) (reverse alts))

u32 : Bits32 -> List Bits8
u32 x = [cast x, cast (prim__shr_Bits32 x 8), cast (prim__shr_Bits32 x 16), cast (prim__shr_Bits32 x 24)]

u64 : Bits64 -> List Bits8
u64 x = u32 (cast x) ++ u32 (cast (prim__shr_Bits64 x 32))

byteSet : ByteSet -> List Bits8
byteSet bs = u64 bs.w0 ++ u64 bs.w1 ++ u64 bs.w2 ++ u64 bs.w3

serialize : PackedGrammar -> List Bits8
serialize g =
  [0x54, 0x43, 0x42, 0x31] ++ concatMap u32 (the (List Bits32) [g.nr, g.np, g.ns, g.nb]) ++
  concatMap u32 (g.rules <>> []) ++ concatMap u32 (g.productions <>> []) ++
  concatMap u32 (g.symbols <>> []) ++ concatMap byteSet (g.bytes <>> [])

export
emitByteGrammar : {nTok : Nat} -> VerifiedGrammar nTok -> CompiledDfa nTok -> Either String (List Bits8)
emitByteGrammar vg d =
  let g = verifiedFlat vg
  in if g.usesLayout then Left "TCB1 cannot project layout operators"
     else if g.usesSelect then Left "TCB1 cannot project Select"
     else if any (\m => length (toFins m) > 1) d.overlapMask then Left "TCB1 cannot project overlapping tokens"
     else do
       b <- derive (makePlan g d) (intOf g.entryState)
       grammar <- compact b
       Right (serialize grammar)
