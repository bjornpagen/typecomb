-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Typecomb.Core.Digest

import Data.Bits
import Data.List
import Data.String
import Typecomb.Lex.Rx

%default total

public export
record Sha256Digest where
  constructor MkSha256
  w0 : Bits64
  w1 : Bits64
  w2 : Bits64
  w3 : Bits64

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

record ShaState where
  constructor MkShaState
  h0 : Bits32
  h1 : Bits32
  h2 : Bits32
  h3 : Bits32
  h4 : Bits32
  h5 : Bits32
  h6 : Bits32
  h7 : Bits32

record ShaWindow where
  constructor MkShaWindow
  w00 : Bits32
  w01 : Bits32
  w02 : Bits32
  w03 : Bits32
  w04 : Bits32
  w05 : Bits32
  w06 : Bits32
  w07 : Bits32
  w08 : Bits32
  w09 : Bits32
  w10 : Bits32
  w11 : Bits32
  w12 : Bits32
  w13 : Bits32
  w14 : Bits32
  w15 : Bits32

rotr32 : Bits32 -> Bits32 -> Bits32
rotr32 x n = prim__or_Bits32 (prim__shr_Bits32 x n) (prim__shl_Bits32 x (32 - n))

not32 : Bits32 -> Bits32
not32 x = prim__xor_Bits32 x 0xffffffff

sig0 : Bits32 -> Bits32
sig0 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 7) (rotr32 x 18)) (prim__shr_Bits32 x 3)

sig1 : Bits32 -> Bits32
sig1 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 17) (rotr32 x 19)) (prim__shr_Bits32 x 10)

capSig0 : Bits32 -> Bits32
capSig0 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 2) (rotr32 x 13)) (rotr32 x 22)

capSig1 : Bits32 -> Bits32
capSig1 x = prim__xor_Bits32 (prim__xor_Bits32 (rotr32 x 6) (rotr32 x 11)) (rotr32 x 25)

shaCh : Bits32 -> Bits32 -> Bits32 -> Bits32
shaCh x y z = prim__xor_Bits32 (prim__and_Bits32 x y) (prim__and_Bits32 (not32 x) z)

shaMaj : Bits32 -> Bits32 -> Bits32 -> Bits32
shaMaj x y z =
  prim__xor_Bits32
    (prim__xor_Bits32 (prim__and_Bits32 x y) (prim__and_Bits32 x z))
    (prim__and_Bits32 y z)

-- Compute exact fractional 32-bit root constants mathematically via integer
-- binary search directly from the first 64 primes.
fracSqrt32 : Integer -> Bits32
fracSqrt32 p =
  -- floor(sqrt(p) * 2^32) mod 2^32 = floor(sqrt(p * 2^64)) mod 2^32
  let scaled : Integer = p * 18446744073709551616
      root = isqrtInt 40 scaled 0 34359738368
  in cast (root `mod` 4294967296)
  where
    isqrtInt : Nat -> Integer -> Integer -> Integer -> Integer
    isqrtInt Z _ lo _ = lo
    isqrtInt (S k) target lo hi =
      if lo >= hi then lo
      else
        let mid = (lo + hi + 1) `div` 2
        in if mid * mid <= target
             then isqrtInt k target mid hi
             else isqrtInt k target lo (mid - 1)

fracCbrt32 : Integer -> Bits32
fracCbrt32 p =
  -- floor(cbrt(p) * 2^32) mod 2^32 = floor(cbrt(p * 2^96)) mod 2^32
  let scaled : Integer = p * 79228162514264337593543950336
      root = icbrtInt 40 scaled 0 34359738368
  in cast (root `mod` 4294967296)
  where
    icbrtInt : Nat -> Integer -> Integer -> Integer -> Integer
    icbrtInt Z _ lo _ = lo
    icbrtInt (S k) target lo hi =
      if lo >= hi then lo
      else
        let mid = (lo + hi + 1) `div` 2
        in if mid * mid * mid <= target
             then icbrtInt k target mid hi
             else icbrtInt k target lo (mid - 1)

first64Primes : List Integer
first64Primes =
  [   2,   3,   5,   7,  11,  13,  17,  19
  ,  23,  29,  31,  37,  41,  43,  47,  53
  ,  59,  61,  67,  71,  73,  79,  83,  89
  ,  97, 101, 103, 107, 109, 113, 127, 131
  , 137, 139, 149, 151, 157, 163, 167, 173
  , 179, 181, 191, 193, 197, 199, 211, 223
  , 227, 229, 233, 239, 241, 251, 257, 263
  , 269, 271, 277, 281, 283, 293, 307, 311
  ]

sha256Init : ShaState
sha256Init =
  MkShaState
    (fracSqrt32 2) (fracSqrt32 3) (fracSqrt32 5) (fracSqrt32 7)
    (fracSqrt32 11) (fracSqrt32 13) (fracSqrt32 17) (fracSqrt32 19)

sha256RoundConsts : List Bits32
sha256RoundConsts = map fracCbrt32 first64Primes

sha256Rounds : List Bits32 -> ShaWindow -> ShaState -> ShaState
sha256Rounds [] _ st = st
sha256Rounds (k :: ks) win st =
  let w = win.w00
      t1 = st.h7 + capSig1 st.h4 + shaCh st.h4 st.h5 st.h6 + k + w
      t2 = capSig0 st.h0 + shaMaj st.h0 st.h1 st.h2
      st' = MkShaState (t1 + t2) st.h0 st.h1 st.h2 (st.h3 + t1) st.h4 st.h5 st.h6
      wNext = sig1 win.w14 + win.w09 + sig0 win.w01 + win.w00
      win' = MkShaWindow
               win.w01 win.w02 win.w03 win.w04
               win.w05 win.w06 win.w07 win.w08
               win.w09 win.w10 win.w11 win.w12
               win.w13 win.w14 win.w15 wNext
  in sha256Rounds ks win' st'

compressBlock : List Bits32 -> ShaState -> ShaWindow -> ShaState
compressBlock ks st win =
  let res = sha256Rounds ks win st
  in MkShaState
       (st.h0 + res.h0) (st.h1 + res.h1) (st.h2 + res.h2) (st.h3 + res.h3)
       (st.h4 + res.h4) (st.h5 + res.h5) (st.h6 + res.h6) (st.h7 + res.h7)

packBe32 : Bits8 -> Bits8 -> Bits8 -> Bits8 -> Bits32
packBe32 b0 b1 b2 b3 =
  prim__shl_Bits32 (cast b0) 24
  .|. prim__shl_Bits32 (cast b1) 16
  .|. prim__shl_Bits32 (cast b2) 8
  .|. cast b3

peelWord32 : List Bits8 -> (Bits32, List Bits8)
peelWord32 (b0 :: b1 :: b2 :: b3 :: rest) = (packBe32 b0 b1 b2 b3, rest)
peelWord32 (b0 :: b1 :: b2 :: [])         = (packBe32 b0 b1 b2 0, [])
peelWord32 (b0 :: b1 :: [])               = (packBe32 b0 b1 0 0, [])
peelWord32 (b0 :: [])                     = (packBe32 b0 0 0 0, [])
peelWord32 []                             = (0, [])

compressBlocksGo : List Bits32 -> Nat -> ShaState -> List Bits8 -> ShaState
compressBlocksGo _ Z st _ = st
compressBlocksGo _ _ st [] = st
compressBlocksGo ks (S fuel) st bs =
  let (w00, r01) = peelWord32 bs
      (w01, r02) = peelWord32 r01
      (w02, r03) = peelWord32 r02
      (w03, r04) = peelWord32 r03
      (w04, r05) = peelWord32 r04
      (w05, r06) = peelWord32 r05
      (w06, r07) = peelWord32 r06
      (w07, r08) = peelWord32 r07
      (w08, r09) = peelWord32 r08
      (w09, r10) = peelWord32 r09
      (w10, r11) = peelWord32 r10
      (w11, r12) = peelWord32 r11
      (w12, r13) = peelWord32 r12
      (w13, r14) = peelWord32 r13
      (w14, r15) = peelWord32 r14
      (w15, rem) = peelWord32 r15
      win = MkShaWindow w00 w01 w02 w03 w04 w05 w06 w07
                        w08 w09 w10 w11 w12 w13 w14 w15
  in compressBlocksGo ks fuel (compressBlock ks st win) rem

padSha256Bytes : List Bits8 -> (Nat, List Bits8)
padSha256Bytes raw =
  let byteLen = length raw
      bitLen : Bits64 = cast byteLen * 8
      rem = modNatNZ (S byteLen) 64 ItIsSucc
      zeroCount = if rem <= 56 then minus 56 rem else minus 120 rem
      lenBytes : List Bits8 =
        [ cast (prim__shr_Bits64 bitLen 56 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 48 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 40 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 32 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 24 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 16 .&. 0xff)
        , cast (prim__shr_Bits64 bitLen 8  .&. 0xff)
        , cast (bitLen .&. 0xff)
        ]
      padded = raw ++ (0x80 :: Data.List.replicate zeroCount (the Bits8 0)) ++ lenBytes
      nBlocks = S (divNatNZ (S (byteLen + zeroCount + 8)) 64 ItIsSucc)
  in (nBlocks, padded)

packBePairToLe64 : Bits32 -> Bits32 -> Bits64
packBePairToLe64 hi lo =
  let b0 : Bits64 = cast (prim__shr_Bits32 hi 24 .&. 0xff)
      b1 : Bits64 = cast (prim__shr_Bits32 hi 16 .&. 0xff)
      b2 : Bits64 = cast (prim__shr_Bits32 hi 8  .&. 0xff)
      b3 : Bits64 = cast (hi .&. 0xff)
      b4 : Bits64 = cast (prim__shr_Bits32 lo 24 .&. 0xff)
      b5 : Bits64 = cast (prim__shr_Bits32 lo 16 .&. 0xff)
      b6 : Bits64 = cast (prim__shr_Bits32 lo 8  .&. 0xff)
      b7 : Bits64 = cast (lo .&. 0xff)
  in b0
     .|. prim__shl_Bits64 b1 8
     .|. prim__shl_Bits64 b2 16
     .|. prim__shl_Bits64 b3 24
     .|. prim__shl_Bits64 b4 32
     .|. prim__shl_Bits64 b5 40
     .|. prim__shl_Bits64 b6 48
     .|. prim__shl_Bits64 b7 56

||| Pure total FIPS 180-4 SHA-256 over raw bytes, returning `Sha256Digest` in
||| four-word representation (four little-endian `Bits64` words).
public export
sha256Bytes : List Bits8 -> Sha256Digest
sha256Bytes raw =
  let (nBlocks, padded) = padSha256Bytes raw
      finalSt = compressBlocksGo sha256RoundConsts nBlocks sha256Init padded
  in MkSha256
       (packBePairToLe64 finalSt.h0 finalSt.h1)
       (packBePairToLe64 finalSt.h2 finalSt.h3)
       (packBePairToLe64 finalSt.h4 finalSt.h5)
       (packBePairToLe64 finalSt.h6 finalSt.h7)

||| Pure total FIPS 180-4 SHA-256 over the exact UTF-8 byte sequence of `s`.
public export
sha256String : String -> Sha256Digest
sha256String s = sha256Bytes (encodeStringUtf8 s)
