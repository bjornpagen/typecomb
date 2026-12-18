-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-Pass OpenAI / Hadal Lark Regex & Literal Serializer.
|||
||| Converts byte/ASCII/UTF-8 `Typecomb.Lex.Rx` expressions directly into
||| portable OpenAI-upstream / `hadal` Rust-`regex`-compatible Lark `/.../`
||| regex syntax and `"..."` quoted literals, refusing unserializable Boolean
||| `RxAnd`/`RxNot`, empty languages, or raw ill-formed UTF-8 bytes fail-closed
||| via the closed sum `RegexEmitErr`.
module Typecomb.Lark.RegexEmit

import Data.Bits
import Data.List
import Data.Nat
import Data.String
import Typecomb.Lex.Rx

%default total

--------------------------------------------------------------------------------
-- Closed Error & Precedence Sums
--------------------------------------------------------------------------------

public export
data RegexEmitErr
  = ErrEmptyLanguage
  | ErrBooleanAnd
  | ErrBooleanNot
  | ErrInvalidUtf8Bytes ByteSet

public export
Eq RegexEmitErr where
  ErrEmptyLanguage == ErrEmptyLanguage = True
  ErrEmptyLanguage == ErrBooleanAnd = False
  ErrEmptyLanguage == ErrBooleanNot = False
  ErrEmptyLanguage == ErrInvalidUtf8Bytes _ = False
  ErrBooleanAnd == ErrEmptyLanguage = False
  ErrBooleanAnd == ErrBooleanAnd = True
  ErrBooleanAnd == ErrBooleanNot = False
  ErrBooleanAnd == ErrInvalidUtf8Bytes _ = False
  ErrBooleanNot == ErrEmptyLanguage = False
  ErrBooleanNot == ErrBooleanAnd = False
  ErrBooleanNot == ErrBooleanNot = True
  ErrBooleanNot == ErrInvalidUtf8Bytes _ = False
  ErrInvalidUtf8Bytes _ == ErrEmptyLanguage = False
  ErrInvalidUtf8Bytes _ == ErrBooleanAnd = False
  ErrInvalidUtf8Bytes _ == ErrBooleanNot = False
  ErrInvalidUtf8Bytes a == ErrInvalidUtf8Bytes b = eqBS a b

public export
Show RegexEmitErr where
  show ErrEmptyLanguage = "ErrEmptyLanguage"
  show ErrBooleanAnd = "ErrBooleanAnd"
  show ErrBooleanNot = "ErrBooleanNot"
  show (ErrInvalidUtf8Bytes bs) = "ErrInvalidUtf8Bytes(" ++ show (byteRangesBS bs) ++ ")"

data RegexPrec = PrecAlt | PrecConcat | PrecRepeat | PrecAtom

record EmittedRx where
  constructor MkEmittedRx
  text : String
  prec : RegexPrec

wrapForConcat : EmittedRx -> String
wrapForConcat (MkEmittedRx t PrecAlt) = "(?:" ++ t ++ ")"
wrapForConcat (MkEmittedRx t PrecConcat) = t
wrapForConcat (MkEmittedRx t PrecRepeat) = t
wrapForConcat (MkEmittedRx t PrecAtom) = t

||| Quantifier of quantifier is forbidden in hadal/ECMA-262: require `PrecAtom`.
wrapForRepeat : EmittedRx -> String
wrapForRepeat (MkEmittedRx t PrecAlt) = "(?:" ++ t ++ ")"
wrapForRepeat (MkEmittedRx t PrecConcat) = "(?:" ++ t ++ ")"
wrapForRepeat (MkEmittedRx t PrecRepeat) = "(?:" ++ t ++ ")"
wrapForRepeat (MkEmittedRx t PrecAtom) = t

--------------------------------------------------------------------------------
-- OpenAI / Hadal Character & Literal Escaping
--------------------------------------------------------------------------------

hexNib : Bits32 -> Char
hexNib n =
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

hex2 : Nat -> String
hex2 cp =
  let v : Bits32 = cast cp in
  pack [hexNib (prim__shr_Bits32 v 4 .&. 0xf), hexNib (v .&. 0xf)]

hex4 : Nat -> String
hex4 cp =
  let v : Bits32 = cast cp in
  pack
    [ hexNib (prim__shr_Bits32 v 12 .&. 0xf)
    , hexNib (prim__shr_Bits32 v 8 .&. 0xf)
    , hexNib (prim__shr_Bits32 v 4 .&. 0xf)
    , hexNib (v .&. 0xf)
    ]

hexDigitsGo : Nat -> Bits32 -> List Char -> List Char
hexDigitsGo Z _ acc = acc
hexDigitsGo (S k) v acc =
  if v == 0 then acc
  else hexDigitsGo k (prim__shr_Bits32 v 4) (hexNib (v .&. 0xf) :: acc)

hexMin : Nat -> String
hexMin cp =
  let v : Bits32 = cast cp in
  if v == 0 then "0"
  else pack (hexDigitsGo 8 v [])

escapeLarkLitChar : Char -> String
escapeLarkLitChar c =
  let cp : Nat = cast (ord c) in
  if cp == 0x22 then "\\\""
  else if cp == 0x5c then "\\\\"
  else if cp == 0x0a then "\\n"
  else if cp == 0x0d then "\\r"
  else if cp == 0x09 then "\\t"
  else if cp < 0x20 || cp == 0x7f then "\\x" ++ hex2 cp
  else if (cp >= 0x80 && cp <= 0x9f) || cp == 0x2028 || cp == 0x2029 then "\\u" ++ hex4 cp
  else singleton c

||| Formats a constant UTF-8 string as an OpenAI / `hadal`-compatible Lark
||| quoted string literal `"..."`.
public export
emitLarkLiteral : String -> String
emitLarkLiteral s = "\"" ++ fastConcat (map escapeLarkLitChar (unpack s)) ++ "\""

||| Formats one Unicode scalar inside a regex character class `[...]`,
||| escaping all hadal/llguidance class metacharacters and `/`.
public export
formatClassChar : Nat -> String
formatClassChar cp =
  if cp == 0x09 then "\\t"
  else if cp == 0x0a then "\\n"
  else if cp == 0x0d then "\\r"
  else if cp < 0x20 || cp == 0x7f then "\\x" ++ hex2 cp
  else if cp == 0x5c then "\\\\"
  else if cp == 0x5d then "\\]"
  else if cp == 0x5b then "\\["
  else if cp == 0x2d then "\\-"
  else if cp == 0x5e then "\\^"
  else if cp == 0x26 then "\\&"
  else if cp == 0x7e then "\\~"
  else if cp == 0x2f then "\\/"
  else if cp >= 0x20 && cp <= 0x7e then singleton (chr (cast cp))
  else if cp <= 0xffff then "\\u" ++ hex4 cp
  else "\\u{" ++ hexMin cp ++ "}"

||| Formats one Unicode scalar outside `[...]` inside `/.../`, escaping all
||| regex syntax metacharacters and `/`.
public export
formatAtomChar : Nat -> String
formatAtomChar cp =
  if cp == 0x09 then "\\t"
  else if cp == 0x0a then "\\n"
  else if cp == 0x0d then "\\r"
  else if cp < 0x20 || cp == 0x7f then "\\x" ++ hex2 cp
  else if cp == 0x5c || cp == 0x2e || cp == 0x2b || cp == 0x2a || cp == 0x3f
       || cp == 0x28 || cp == 0x29 || cp == 0x7c || cp == 0x5b || cp == 0x5d
       || cp == 0x7b || cp == 0x7d || cp == 0x5e || cp == 0x24 || cp == 0x2f
    then "\\" ++ singleton (chr (cast cp))
  else if cp >= 0x20 && cp <= 0x7e then singleton (chr (cast cp))
  else if cp <= 0xffff then "\\u" ++ hex4 cp
  else "\\u{" ++ hexMin cp ++ "}"

--------------------------------------------------------------------------------
-- Unicode Scalar Range Normalization & Class Serialization
--------------------------------------------------------------------------------

maxScalar : Nat
maxScalar = 0x10ffff

surrogateLo : Nat
surrogateLo = 0xd800

surrogateHi : Nat
surrogateHi = 0xdfff

splitSurrogateRange : (Nat, Nat) -> List (Nat, Nat)
splitSurrogateRange (lo, hi) =
  let a = lo
      b = min hi maxScalar
  in if a > b then []
     else if a <= surrogateHi && b >= surrogateLo then
       let loPart = if a < surrogateLo then [(a, minus surrogateLo 1)] else []
           hiPart = if b > surrogateHi then [(S surrogateHi, b)] else []
       in loPart ++ hiPart
     else [(a, b)]

insertRangeSorted : (Nat, Nat) -> List (Nat, Nat) -> List (Nat, Nat)
insertRangeSorted r [] = [r]
insertRangeSorted r@(l1, h1) (x@(l2, h2) :: xs) =
  if l1 < l2 || (l1 == l2 && h1 <= h2) then r :: x :: xs
  else x :: insertRangeSorted r xs

mergeSortedGo : Nat -> Nat -> List (Nat, Nat) -> List (Nat, Nat)
mergeSortedGo l1 h1 [] = [(l1, h1)]
mergeSortedGo l1 h1 ((l2, h2) :: rest) =
  if l2 <= S h1 then mergeSortedGo l1 (max h1 h2) rest
  else (l1, h1) :: mergeSortedGo l2 h2 rest

mergeSortedRanges : List (Nat, Nat) -> List (Nat, Nat)
mergeSortedRanges [] = []
mergeSortedRanges ((l, h) :: rest) = mergeSortedGo l h rest

normalizeScalarRanges : List (Nat, Nat) -> List (Nat, Nat)
normalizeScalarRanges raw =
  let split = concatMap splitSurrogateRange raw
      sorted = foldl (\acc, r => insertRangeSorted r acc) [] split
  in mergeSortedRanges sorted

negateScalarRangesFrom : Nat -> List (Nat, Nat) -> List (Nat, Nat)
negateScalarRangesFrom cursor [] =
  if cursor <= maxScalar then splitSurrogateRange (cursor, maxScalar) else []
negateScalarRangesFrom cursor ((lo, hi) :: rest) =
  let gap = if cursor < lo then splitSurrogateRange (cursor, minus lo 1) else []
  in gap ++ negateScalarRangesFrom (S hi) rest

negateScalarRanges : List (Nat, Nat) -> List (Nat, Nat)
negateScalarRanges rs = negateScalarRangesFrom 0 rs

encodeScalarRange : (Nat, Nat) -> String
encodeScalarRange (lo, hi) =
  if lo == hi then formatClassChar lo
  else if hi == S lo then formatClassChar lo ++ formatClassChar hi
  else formatClassChar lo ++ "-" ++ formatClassChar hi

encodeScalarRanges : List (Nat, Nat) -> String
encodeScalarRanges rs = fastConcat (map encodeScalarRange rs)

serializeScalarClass : List (Nat, Nat) -> Either RegexEmitErr EmittedRx
serializeScalarClass raw =
  let eff = normalizeScalarRanges raw in
  case eff of
    [] => Left ErrEmptyLanguage
    [(lo, hi)] =>
      if lo == hi then Right (MkEmittedRx (formatAtomChar lo) PrecAtom)
      else
        let comp = negateScalarRanges eff in
        case comp of
          [] => Right (MkEmittedRx "(?s:.)" PrecAtom)
          _ =>
            let posText = "[" ++ encodeScalarRanges eff ++ "]"
                negText = "[^" ++ encodeScalarRanges comp ++ "]"
            in Right (MkEmittedRx (if length posText <= length negText then posText else negText) PrecAtom)
    _ =>
      let comp = negateScalarRanges eff in
      case comp of
        [] => Right (MkEmittedRx "(?s:.)" PrecAtom)
        _ =>
          let posText = "[" ++ encodeScalarRanges eff ++ "]"
              negText = "[^" ++ encodeScalarRanges comp ++ "]"
          in Right (MkEmittedRx (if length posText <= length negText then posText else negText) PrecAtom)

--------------------------------------------------------------------------------
-- Exact UTF-8 Byte-Range Sequence -> Unicode Scalar Class Decoder
--------------------------------------------------------------------------------

contBS : ByteSet
contBS = rangeBS 0x80 0xbf

lead2BS : ByteSet
lead2BS = rangeBS 0xc2 0xdf

lead3BS : ByteSet
lead3BS = rangeBS 0xe0 0xef

lead4BS : ByteSet
lead4BS = rangeBS 0xf0 0xf4

e0ContBS : ByteSet
e0ContBS = rangeBS 0xa0 0xbf

edContBS : ByteSet
edContBS = rangeBS 0x80 0x9f

f0ContBS : ByteSet
f0ContBS = rangeBS 0x90 0xbf

f4ContBS : ByteSet
f4ContBS = rangeBS 0x80 0x8f

isSubsetBS : ByteSet -> ByteSet -> Bool
isSubsetBS a b = isEmptyBS (diffBS a b)

decode2 : Bits8 -> Bits8 -> Nat
decode2 b0 b1 =
  let v0 : Bits32 = cast (b0 .&. 0x1f)
      v1 : Bits32 = cast (b1 .&. 0x3f)
  in cast (prim__shl_Bits32 v0 6 .|. v1)

decode3 : Bits8 -> Bits8 -> Bits8 -> Nat
decode3 b0 b1 b2 =
  let v0 : Bits32 = cast (b0 .&. 0x0f)
      v1 : Bits32 = cast (b1 .&. 0x3f)
      v2 : Bits32 = cast (b2 .&. 0x3f)
  in cast (prim__shl_Bits32 v0 12 .|. prim__shl_Bits32 v1 6 .|. v2)

decode4 : Bits8 -> Bits8 -> Bits8 -> Bits8 -> Nat
decode4 b0 b1 b2 b3 =
  let v0 : Bits32 = cast (b0 .&. 0x07)
      v1 : Bits32 = cast (b1 .&. 0x3f)
      v2 : Bits32 = cast (b2 .&. 0x3f)
      v3 : Bits32 = cast (b3 .&. 0x3f)
  in cast (prim__shl_Bits32 v0 18 .|. prim__shl_Bits32 v1 12 .|. prim__shl_Bits32 v2 6 .|. v3)

decodeUtf8Class2 : ByteSet -> ByteSet -> Maybe (List (Nat, Nat))
decodeUtf8Class2 b0 b1 =
  if isEmptyBS b0 || isEmptyBS b1 || not (isSubsetBS b0 lead2BS) || not (isSubsetBS b1 contBS)
    then Nothing
  else if eqBS b1 contBS then
    Just (map (\(l0, h0) => (decode2 l0 0x80, decode2 h0 0xbf)) (byteRangesBS b0))
  else
    let r1 = byteRangesBS b1 in
    Just (concatMap (\x0 => map (\(l1, h1) => (decode2 x0 l1, decode2 x0 h1)) r1) (byteListBS b0))

decodeUtf8Class3 : ByteSet -> ByteSet -> ByteSet -> Maybe (List (Nat, Nat))
decodeUtf8Class3 b0 b1 b2 =
  if isEmptyBS b0 || isEmptyBS b1 || isEmptyBS b2
     || not (isSubsetBS b0 lead3BS)
     || not (isSubsetBS b1 contBS)
     || not (isSubsetBS b2 contBS)
     || (memberBS 0xe0 b0 && not (isSubsetBS b1 e0ContBS))
     || (memberBS 0xed b0 && not (isSubsetBS b1 edContBS))
    then Nothing
  else if eqBS b1 contBS && eqBS b2 contBS then
    Just (map (\(l0, h0) => (decode3 l0 0x80 0x80, decode3 h0 0xbf 0xbf)) (byteRangesBS b0))
  else if eqBS b2 contBS then
    let r1 = byteRangesBS b1 in
    Just (concatMap (\x0 => map (\(l1, h1) => (decode3 x0 l1 0x80, decode3 x0 h1 0xbf)) r1) (byteListBS b0))
  else
    let r2 = byteRangesBS b2
        xs1 = byteListBS b1
    in Just (concatMap (\x0 => concatMap (\x1 => map (\(l2, h2) => (decode3 x0 x1 l2, decode3 x0 x1 h2)) r2) xs1) (byteListBS b0))

decodeUtf8Class4 : ByteSet -> ByteSet -> ByteSet -> ByteSet -> Maybe (List (Nat, Nat))
decodeUtf8Class4 b0 b1 b2 b3 =
  if isEmptyBS b0 || isEmptyBS b1 || isEmptyBS b2 || isEmptyBS b3
     || not (isSubsetBS b0 lead4BS)
     || not (isSubsetBS b1 contBS)
     || not (isSubsetBS b2 contBS)
     || not (isSubsetBS b3 contBS)
     || (memberBS 0xf0 b0 && not (isSubsetBS b1 f0ContBS))
     || (memberBS 0xf4 b0 && not (isSubsetBS b1 f4ContBS))
    then Nothing
  else if eqBS b1 contBS && eqBS b2 contBS && eqBS b3 contBS then
    Just (map (\(l0, h0) => (decode4 l0 0x80 0x80 0x80, decode4 h0 0xbf 0xbf 0xbf)) (byteRangesBS b0))
  else if eqBS b2 contBS && eqBS b3 contBS then
    let r1 = byteRangesBS b1 in
    Just (concatMap (\x0 => map (\(l1, h1) => (decode4 x0 l1 0x80 0x80, decode4 x0 h1 0xbf 0xbf)) r1) (byteListBS b0))
  else if eqBS b3 contBS then
    let r2 = byteRangesBS b2
        xs1 = byteListBS b1
    in Just (concatMap (\x0 => concatMap (\x1 => map (\(l2, h2) => (decode4 x0 x1 l2 0x80, decode4 x0 x1 h2 0xbf)) r2) xs1) (byteListBS b0))
  else
    let r3 = byteRangesBS b3
        xs2 = byteListBS b2
        xs1 = byteListBS b1
    in Just (concatMap (\x0 => concatMap (\x1 => concatMap (\x2 => map (\(l3, h3) => (decode4 x0 x1 x2 l3, decode4 x0 x1 x2 h3)) r3) xs2) xs1) (byteListBS b0))

||| Attempts to decode a single-scalar `Rx` (ASCII `RxBytes`, 2/3/4-byte UTF-8
||| sequence, or an `RxAlt` of single-scalar branches) into normalized Unicode
||| scalar ranges.
rxToScalarClass : Rx -> Maybe (List (Nat, Nat))
rxToScalarClass RxEmpty = Nothing
rxToScalarClass RxEps = Nothing
rxToScalarClass (RxBytes bs) =
  if isEmptyBS bs || not (isAsciiOnlyBS bs) then Nothing
  else Just (map (\(lo, hi) => (cast lo, cast hi)) (byteRangesBS bs))
rxToScalarClass (RxSeq (RxBytes b0) (RxBytes b1)) = decodeUtf8Class2 b0 b1
rxToScalarClass (RxSeq (RxBytes b0) (RxSeq (RxBytes b1) (RxBytes b2))) = decodeUtf8Class3 b0 b1 b2
rxToScalarClass (RxSeq (RxBytes b0) (RxSeq (RxBytes b1) (RxSeq (RxBytes b2) (RxBytes b3)))) =
  decodeUtf8Class4 b0 b1 b2 b3
rxToScalarClass (RxSeq _ _) = Nothing
rxToScalarClass (RxAlt a b) =
  case (rxToScalarClass a, rxToScalarClass b) of
    (Just ra, Just rb) => Just (normalizeScalarRanges (ra ++ rb))
    (Nothing, _) => Nothing
    (Just _, Nothing) => Nothing
rxToScalarClass (RxStar _) = Nothing
rxToScalarClass (RxAnd _ _) = Nothing
rxToScalarClass (RxNot _) = Nothing

isAllUtf8Scalars : Rx -> Bool
isAllUtf8Scalars r =
  case rxToScalarClass r of
    Nothing => False
    Just rs =>
      case negateScalarRanges (normalizeScalarRanges rs) of
        [] => True
        (_ :: _) => False

--------------------------------------------------------------------------------
-- Sequence Right-Association & Constant Literal Extraction
--------------------------------------------------------------------------------

appendSeqRaw : Rx -> Rx -> Rx
appendSeqRaw (RxSeq a b) c = appendSeqRaw a (appendSeqRaw b c)
appendSeqRaw a c = RxSeq a c

rightAssocSeq : Rx -> Rx
rightAssocSeq RxEmpty = RxEmpty
rightAssocSeq RxEps = RxEps
rightAssocSeq (RxBytes bs) = RxBytes bs
rightAssocSeq (RxSeq a b) = appendSeqRaw (rightAssocSeq a) (rightAssocSeq b)
rightAssocSeq (RxAlt a b) = RxAlt (rightAssocSeq a) (rightAssocSeq b)
rightAssocSeq (RxStar r) = RxStar (rightAssocSeq r)
rightAssocSeq (RxAnd a b) = RxAnd (rightAssocSeq a) (rightAssocSeq b)
rightAssocSeq (RxNot r) = RxNot (rightAssocSeq r)

extractBytes : Rx -> Maybe (List Bits8)
extractBytes RxEmpty = Nothing
extractBytes RxEps = Just []
extractBytes (RxBytes bs) = map (\b => [b]) (singletonByteBS bs)
extractBytes (RxSeq a b) =
  case (extractBytes a, extractBytes b) of
    (Just xs, Just ys) => Just (xs ++ ys)
    (Nothing, _) => Nothing
    (Just _, Nothing) => Nothing
extractBytes (RxAlt _ _) = Nothing
extractBytes (RxStar _) = Nothing
extractBytes (RxAnd _ _) = Nothing
extractBytes (RxNot _) = Nothing

isContByte : Bits8 -> Bool
isContByte b = (b .&. 0xc0) == 0x80

decodeUtf8Bytes : List Bits8 -> Maybe (List Char)
decodeUtf8Bytes [] = Just []
decodeUtf8Bytes (b0 :: rest) =
  if b0 <= 0x7f then
    map (chr (cast b0) ::) (decodeUtf8Bytes rest)
  else if b0 >= 0xc2 && b0 <= 0xdf then
    case rest of
      (b1 :: tail1) =>
        if isContByte b1
          then map (chr (cast (decode2 b0 b1)) ::) (decodeUtf8Bytes tail1)
          else Nothing
      [] => Nothing
  else if b0 >= 0xe0 && b0 <= 0xef then
    case rest of
      (b1 :: b2 :: tail2) =>
        let validB1 =
              if b0 == 0xe0 then b1 >= 0xa0 && b1 <= 0xbf
              else if b0 == 0xed then b1 >= 0x80 && b1 <= 0x9f
              else isContByte b1
        in if validB1 && isContByte b2
             then map (chr (cast (decode3 b0 b1 b2)) ::) (decodeUtf8Bytes tail2)
             else Nothing
      _ => Nothing
  else if b0 >= 0xf0 && b0 <= 0xf4 then
    case rest of
      (b1 :: b2 :: b3 :: tail3) =>
        let validB1 =
              if b0 == 0xf0 then b1 >= 0x90 && b1 <= 0xbf
              else if b0 == 0xf4 then b1 >= 0x80 && b1 <= 0x8f
              else isContByte b1
        in if validB1 && isContByte b2 && isContByte b3
             then map (chr (cast (decode4 b0 b1 b2 b3)) ::) (decodeUtf8Bytes tail3)
             else Nothing
      _ => Nothing
  else Nothing

||| Returns `Just str` iff `r` matches strictly the single constant valid UTF-8
||| string `str` (suitable for emitting via `emitLarkLiteral`).
public export
extractLiteral : Rx -> Maybe String
extractLiteral r =
  case extractBytes r of
    Nothing => Nothing
    Just bs => map pack (decodeUtf8Bytes bs)

--------------------------------------------------------------------------------
-- Single-Pass Lark Regex Emitter
--------------------------------------------------------------------------------

joinConcat : EmittedRx -> EmittedRx -> EmittedRx
joinConcat a b = MkEmittedRx (wrapForConcat a ++ wrapForConcat b) PrecConcat

emitConcatPair : Either RegexEmitErr EmittedRx -> Either RegexEmitErr EmittedRx -> Either RegexEmitErr EmittedRx
emitConcatPair (Left e) _ = Left e
emitConcatPair (Right _) (Left e) = Left e
emitConcatPair (Right a) (Right b) = Right (joinConcat a b)

emitAltPair : Either RegexEmitErr EmittedRx -> Either RegexEmitErr EmittedRx -> Either RegexEmitErr EmittedRx
emitAltPair (Left e) _ = Left e
emitAltPair (Right _) (Left e) = Left e
emitAltPair (Right ea) (Right eb) = Right (MkEmittedRx (ea.text ++ "|" ++ eb.text) PrecAlt)

emitOptOf : Either RegexEmitErr EmittedRx -> Either RegexEmitErr EmittedRx
emitOptOf (Left e) = Left e
emitOptOf (Right em) = Right (MkEmittedRx (wrapForRepeat em ++ "?") PrecRepeat)

emitPlusOf : Either RegexEmitErr EmittedRx -> Either RegexEmitErr EmittedRx
emitPlusOf (Left e) = Left e
emitPlusOf (Right em) = Right (MkEmittedRx (wrapForRepeat em ++ "+") PrecRepeat)

emitNormRx : Rx -> Either RegexEmitErr EmittedRx
emitNormRx RxEmpty = Left ErrEmptyLanguage
emitNormRx RxEps = Right (MkEmittedRx "(?:)" PrecAtom)
emitNormRx (RxBytes bs) =
  if isEmptyBS bs then Left ErrEmptyLanguage
  else if isFullBS bs then Right (MkEmittedRx "(?s:.)" PrecAtom)
  else if isAsciiOnlyBS bs then
    serializeScalarClass (map (\(lo, hi) => (cast lo, cast hi)) (byteRangesBS bs))
  else Left (ErrInvalidUtf8Bytes bs)
emitNormRx (RxAnd _ _) = Left ErrBooleanAnd
emitNormRx (RxNot _) = Left ErrBooleanNot
emitNormRx (RxStar inner) =
  if isAnyStar (RxStar inner) || isAllUtf8Scalars inner then
    Right (MkEmittedRx "(?s:.*)" PrecAtom)
  else
    case emitNormRx inner of
      Left e => Left e
      Right em => Right (MkEmittedRx (wrapForRepeat em ++ "*") PrecRepeat)
emitNormRx r@(RxAlt a b) =
  case rxToScalarClass r of
    Just ranges => serializeScalarClass ranges
    Nothing =>
      case a of
        RxEps =>
          case b of
            RxEps => Right (MkEmittedRx "(?:)" PrecAtom)
            RxEmpty => Right (MkEmittedRx "(?:)" PrecAtom)
            RxBytes _ => emitOptOf (emitNormRx b)
            RxSeq _ _ => emitOptOf (emitNormRx b)
            RxAlt _ _ => emitOptOf (emitNormRx b)
            RxStar _ => emitOptOf (emitNormRx b)
            RxAnd _ _ => Left ErrBooleanAnd
            RxNot _ => Left ErrBooleanNot
        RxEmpty => emitNormRx b
        RxBytes _ =>
          case b of
            RxEps => emitOptOf (emitNormRx a)
            RxEmpty => emitNormRx a
            RxBytes _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxSeq _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAlt _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxStar _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAnd _ _ => Left ErrBooleanAnd
            RxNot _ => Left ErrBooleanNot
        RxSeq _ _ =>
          case b of
            RxEps => emitOptOf (emitNormRx a)
            RxEmpty => emitNormRx a
            RxBytes _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxSeq _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAlt _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxStar _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAnd _ _ => Left ErrBooleanAnd
            RxNot _ => Left ErrBooleanNot
        RxAlt _ _ =>
          case b of
            RxEps => emitOptOf (emitNormRx a)
            RxEmpty => emitNormRx a
            RxBytes _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxSeq _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAlt _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxStar _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAnd _ _ => Left ErrBooleanAnd
            RxNot _ => Left ErrBooleanNot
        RxStar _ =>
          case b of
            RxEps => emitOptOf (emitNormRx a)
            RxEmpty => emitNormRx a
            RxBytes _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxSeq _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAlt _ _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxStar _ => emitAltPair (emitNormRx a) (emitNormRx b)
            RxAnd _ _ => Left ErrBooleanAnd
            RxNot _ => Left ErrBooleanNot
        RxAnd _ _ => Left ErrBooleanAnd
        RxNot _ => Left ErrBooleanNot
emitNormRx (RxSeq RxEmpty _) = Left ErrEmptyLanguage
emitNormRx (RxSeq RxEps b) = emitNormRx b
emitNormRx (RxSeq (RxAnd _ _) _) = Left ErrBooleanAnd
emitNormRx (RxSeq (RxNot _) _) = Left ErrBooleanNot
emitNormRx (RxSeq a@(RxBytes b0) b) =
  if isAsciiOnlyBS b0 || isFullBS b0 then
    case b of
      RxEps => emitNormRx a
      RxEmpty => Left ErrEmptyLanguage
      RxAnd _ _ => Left ErrBooleanAnd
      RxNot _ => Left ErrBooleanNot
      RxBytes _ => emitConcatPair (emitNormRx a) (emitNormRx b)
      RxAlt _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)
      RxStar r' =>
        if a == r' then emitPlusOf (emitNormRx a)
        else emitConcatPair (emitNormRx a) (emitNormRx b)
      RxSeq (RxStar r') rest =>
        if a == r' then emitConcatPair (emitPlusOf (emitNormRx a)) (emitNormRx rest)
        else emitConcatPair (emitNormRx a) (emitNormRx b)
      RxSeq _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)
  else
    -- Attempt exact 2-, 3-, or 4-byte UTF-8 scalar class prefix match.
    case b of
      RxEmpty => Left ErrEmptyLanguage
      RxEps => Left (ErrInvalidUtf8Bytes b0)
      RxAnd _ _ => Left ErrBooleanAnd
      RxNot _ => Left ErrBooleanNot
      RxAlt _ _ => Left (ErrInvalidUtf8Bytes b0)
      RxStar _ => Left (ErrInvalidUtf8Bytes b0)
      RxBytes b1 =>
        case decodeUtf8Class2 b0 b1 of
          Just ranges => serializeScalarClass ranges
          Nothing => Left (ErrInvalidUtf8Bytes b0)
      RxSeq (RxBytes b1) rest1 =>
        case decodeUtf8Class2 b0 b1 of
          Just ranges => emitConcatPair (serializeScalarClass ranges) (emitNormRx rest1)
          Nothing =>
            case rest1 of
              RxEmpty => Left ErrEmptyLanguage
              RxEps => Left (ErrInvalidUtf8Bytes b0)
              RxAnd _ _ => Left ErrBooleanAnd
              RxNot _ => Left ErrBooleanNot
              RxAlt _ _ => Left (ErrInvalidUtf8Bytes b0)
              RxStar _ => Left (ErrInvalidUtf8Bytes b0)
              RxBytes b2 =>
                case decodeUtf8Class3 b0 b1 b2 of
                  Just ranges => serializeScalarClass ranges
                  Nothing => Left (ErrInvalidUtf8Bytes b0)
              RxSeq (RxBytes b2) rest2 =>
                case decodeUtf8Class3 b0 b1 b2 of
                  Just ranges => emitConcatPair (serializeScalarClass ranges) (emitNormRx rest2)
                  Nothing =>
                    case rest2 of
                      RxEmpty => Left ErrEmptyLanguage
                      RxEps => Left (ErrInvalidUtf8Bytes b0)
                      RxAnd _ _ => Left ErrBooleanAnd
                      RxNot _ => Left ErrBooleanNot
                      RxAlt _ _ => Left (ErrInvalidUtf8Bytes b0)
                      RxStar _ => Left (ErrInvalidUtf8Bytes b0)
                      RxBytes b3 =>
                        case decodeUtf8Class4 b0 b1 b2 b3 of
                          Just ranges => serializeScalarClass ranges
                          Nothing => Left (ErrInvalidUtf8Bytes b0)
                      RxSeq (RxBytes b3) rest3 =>
                        case decodeUtf8Class4 b0 b1 b2 b3 of
                          Just ranges => emitConcatPair (serializeScalarClass ranges) (emitNormRx rest3)
                          Nothing => Left (ErrInvalidUtf8Bytes b0)
                      RxSeq _ _ => Left (ErrInvalidUtf8Bytes b0)
              RxSeq _ _ => Left (ErrInvalidUtf8Bytes b0)
      RxSeq _ _ => Left (ErrInvalidUtf8Bytes b0)
emitNormRx (RxSeq a@(RxSeq _ _) b) =
  case b of
    RxEps => emitNormRx a
    RxEmpty => Left ErrEmptyLanguage
    RxAnd _ _ => Left ErrBooleanAnd
    RxNot _ => Left ErrBooleanNot
    RxBytes _ => emitConcatPair (emitNormRx a) (emitNormRx b)
    RxAlt _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)
    RxStar r' =>
      if a == r' then emitPlusOf (emitNormRx a)
      else emitConcatPair (emitNormRx a) (emitNormRx b)
    RxSeq (RxStar r') rest =>
      if a == r' then emitConcatPair (emitPlusOf (emitNormRx a)) (emitNormRx rest)
      else emitConcatPair (emitNormRx a) (emitNormRx b)
    RxSeq _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)
emitNormRx (RxSeq a@(RxAlt _ _) b) =
  case b of
    RxEps => emitNormRx a
    RxEmpty => Left ErrEmptyLanguage
    RxAnd _ _ => Left ErrBooleanAnd
    RxNot _ => Left ErrBooleanNot
    RxBytes _ => emitConcatPair (emitNormRx a) (emitNormRx b)
    RxAlt _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)
    RxStar r' =>
      if a == r' then emitPlusOf (emitNormRx a)
      else emitConcatPair (emitNormRx a) (emitNormRx b)
    RxSeq (RxStar r') rest =>
      if a == r' then emitConcatPair (emitPlusOf (emitNormRx a)) (emitNormRx rest)
      else emitConcatPair (emitNormRx a) (emitNormRx b)
    RxSeq _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)
emitNormRx (RxSeq a@(RxStar _) b) =
  case b of
    RxEps => emitNormRx a
    RxEmpty => Left ErrEmptyLanguage
    RxAnd _ _ => Left ErrBooleanAnd
    RxNot _ => Left ErrBooleanNot
    RxBytes _ => emitConcatPair (emitNormRx a) (emitNormRx b)
    RxAlt _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)
    RxStar r' =>
      if a == r' then emitPlusOf (emitNormRx a)
      else emitConcatPair (emitNormRx a) (emitNormRx b)
    RxSeq (RxStar r') rest =>
      if a == r' then emitConcatPair (emitPlusOf (emitNormRx a)) (emitNormRx rest)
      else emitConcatPair (emitNormRx a) (emitNormRx b)
    RxSeq _ _ => emitConcatPair (emitNormRx a) (emitNormRx b)

||| Single-pass serializer emitting the inner regex body (without surrounding `/.../`).
public export
emitLarkRegexBody : Rx -> Either RegexEmitErr String
emitLarkRegexBody r =
  case emitNormRx (rightAssocSeq r) of
    Left e => Left e
    Right em => Right em.text

||| Single-pass OpenAI / Hadal Lark `/.../` regex serializer.
||| Refuses unserializable Boolean `RxAnd`/`RxNot`, empty languages, or
||| ill-formed raw high bytes cleanly via `RegexEmitErr`.
public export
emitLarkRegex : Rx -> Either RegexEmitErr String
emitLarkRegex r =
  case emitLarkRegexBody r of
    Left e => Left e
    Right body => Right ("/" ++ body ++ "/")

||| Emits an `Rx` as a quoted Lark literal `"..."` when it matches a single
||| constant valid UTF-8 string, otherwise as a Lark `/.../` regex.
public export
emitLarkToken : Rx -> Either RegexEmitErr String
emitLarkToken r =
  case extractLiteral r of
    Just s => Right (emitLarkLiteral s)
    Nothing => emitLarkRegex r
