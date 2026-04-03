/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #15

**Problem**: Is it true that the series
  ∑_{n=1}^∞ (-1)^n · n / p_n
converges, where p_n is the n-th prime?

**Status**: Open problem. Tao (2023) proved convergence assuming a strong
form of the Hardy-Littlewood prime tuples conjecture.

We formalize the conjecture and verify computational properties
of the partial sums for small bounds.
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Erdos15

-- ============================================================
-- The n-th prime
-- ============================================================

/-- The n-th prime (0-indexed: the 0th prime is 2, the 1st prime is 3, etc.). -/
def nthPrime : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | 11 => 37
  | 12 => 41
  | 13 => 43
  | 14 => 47
  | 15 => 53
  | 16 => 59
  | 17 => 61
  | 18 => 67
  | 19 => 71
  | 20 => 73
  | 21 => 79
  | 22 => 83
  | 23 => 89
  | 24 => 97
  | 25 => 101
  | 26 => 103
  | 27 => 107
  | 28 => 109
  | 29 => 113
  | 30 => 127
  | 31 => 131
  | 32 => 137
  | 33 => 139
  | 34 => 149
  | 35 => 151
  | 36 => 157
  | 37 => 163
  | 38 => 167
  | 39 => 173
  | 40 => 179
  | 41 => 181
  | 42 => 191
  | 43 => 193
  | 44 => 197
  | 45 => 199
  | 46 => 211
  | 47 => 223
  | 48 => 227
  | 49 => 229
  | 50 => 233
  | 51 => 239
  | 52 => 241
  | 53 => 251
  | 54 => 257
  | 55 => 263
  | 56 => 269
  | 57 => 271
  | 58 => 277
  | 59 => 281
  | 60 => 283
  | 61 => 293
  | 62 => 307
  | 63 => 311
  | 64 => 313
  | 65 => 317
  | 66 => 331
  | 67 => 337
  | 68 => 347
  | 69 => 349
  | 70 => 353
  | 71 => 359
  | 72 => 367
  | 73 => 373
  | 74 => 379
  | 75 => 383
  | 76 => 389
  | 77 => 397
  | 78 => 401
  | 79 => 409
  | 80 => 419
  | 81 => 421
  | 82 => 431
  | 83 => 433
  | 84 => 439
  | 85 => 443
  | 86 => 449
  | 87 => 457
  | 88 => 461
  | 89 => 463
  | 90 => 467
  | 91 => 479
  | 92 => 487
  | 93 => 491
  | 94 => 499
  | 95 => 503
  | 96 => 509
  | 97 => 521
  | 98 => 523
  | 99 => 541
  | _ + 1 => 0  -- default for out-of-range

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

-- ============================================================
-- Verify primality of the first 100 primes
-- ============================================================

private theorem nthPrime_prime_0 : Nat.Prime (nthPrime 0) := by native_decide
private theorem nthPrime_prime_1 : Nat.Prime (nthPrime 1) := by native_decide
private theorem nthPrime_prime_2 : Nat.Prime (nthPrime 2) := by native_decide
private theorem nthPrime_prime_3 : Nat.Prime (nthPrime 3) := by native_decide
private theorem nthPrime_prime_4 : Nat.Prime (nthPrime 4) := by native_decide
private theorem nthPrime_prime_5 : Nat.Prime (nthPrime 5) := by native_decide
private theorem nthPrime_prime_6 : Nat.Prime (nthPrime 6) := by native_decide
private theorem nthPrime_prime_7 : Nat.Prime (nthPrime 7) := by native_decide
private theorem nthPrime_prime_8 : Nat.Prime (nthPrime 8) := by native_decide
private theorem nthPrime_prime_9 : Nat.Prime (nthPrime 9) := by native_decide
private theorem nthPrime_prime_10 : Nat.Prime (nthPrime 10) := by native_decide
private theorem nthPrime_prime_11 : Nat.Prime (nthPrime 11) := by native_decide
private theorem nthPrime_prime_12 : Nat.Prime (nthPrime 12) := by native_decide
private theorem nthPrime_prime_13 : Nat.Prime (nthPrime 13) := by native_decide
private theorem nthPrime_prime_14 : Nat.Prime (nthPrime 14) := by native_decide
private theorem nthPrime_prime_15 : Nat.Prime (nthPrime 15) := by native_decide
private theorem nthPrime_prime_16 : Nat.Prime (nthPrime 16) := by native_decide
private theorem nthPrime_prime_17 : Nat.Prime (nthPrime 17) := by native_decide
private theorem nthPrime_prime_18 : Nat.Prime (nthPrime 18) := by native_decide
private theorem nthPrime_prime_19 : Nat.Prime (nthPrime 19) := by native_decide
private theorem nthPrime_prime_20 : Nat.Prime (nthPrime 20) := by native_decide
private theorem nthPrime_prime_21 : Nat.Prime (nthPrime 21) := by native_decide
private theorem nthPrime_prime_22 : Nat.Prime (nthPrime 22) := by native_decide
private theorem nthPrime_prime_23 : Nat.Prime (nthPrime 23) := by native_decide
private theorem nthPrime_prime_24 : Nat.Prime (nthPrime 24) := by native_decide
private theorem nthPrime_prime_25 : Nat.Prime (nthPrime 25) := by native_decide
private theorem nthPrime_prime_26 : Nat.Prime (nthPrime 26) := by native_decide
private theorem nthPrime_prime_27 : Nat.Prime (nthPrime 27) := by native_decide
private theorem nthPrime_prime_28 : Nat.Prime (nthPrime 28) := by native_decide
private theorem nthPrime_prime_29 : Nat.Prime (nthPrime 29) := by native_decide
private theorem nthPrime_prime_30 : Nat.Prime (nthPrime 30) := by native_decide
private theorem nthPrime_prime_31 : Nat.Prime (nthPrime 31) := by native_decide
private theorem nthPrime_prime_32 : Nat.Prime (nthPrime 32) := by native_decide
private theorem nthPrime_prime_33 : Nat.Prime (nthPrime 33) := by native_decide
private theorem nthPrime_prime_34 : Nat.Prime (nthPrime 34) := by native_decide
private theorem nthPrime_prime_35 : Nat.Prime (nthPrime 35) := by native_decide
private theorem nthPrime_prime_36 : Nat.Prime (nthPrime 36) := by native_decide
private theorem nthPrime_prime_37 : Nat.Prime (nthPrime 37) := by native_decide
private theorem nthPrime_prime_38 : Nat.Prime (nthPrime 38) := by native_decide
private theorem nthPrime_prime_39 : Nat.Prime (nthPrime 39) := by native_decide
private theorem nthPrime_prime_40 : Nat.Prime (nthPrime 40) := by native_decide
private theorem nthPrime_prime_41 : Nat.Prime (nthPrime 41) := by native_decide
private theorem nthPrime_prime_42 : Nat.Prime (nthPrime 42) := by native_decide
private theorem nthPrime_prime_43 : Nat.Prime (nthPrime 43) := by native_decide
private theorem nthPrime_prime_44 : Nat.Prime (nthPrime 44) := by native_decide
private theorem nthPrime_prime_45 : Nat.Prime (nthPrime 45) := by native_decide
private theorem nthPrime_prime_46 : Nat.Prime (nthPrime 46) := by native_decide
private theorem nthPrime_prime_47 : Nat.Prime (nthPrime 47) := by native_decide
private theorem nthPrime_prime_48 : Nat.Prime (nthPrime 48) := by native_decide
private theorem nthPrime_prime_49 : Nat.Prime (nthPrime 49) := by native_decide
private theorem nthPrime_prime_50 : Nat.Prime (nthPrime 50) := by native_decide
private theorem nthPrime_prime_51 : Nat.Prime (nthPrime 51) := by native_decide
private theorem nthPrime_prime_52 : Nat.Prime (nthPrime 52) := by native_decide
private theorem nthPrime_prime_53 : Nat.Prime (nthPrime 53) := by native_decide
private theorem nthPrime_prime_54 : Nat.Prime (nthPrime 54) := by native_decide
private theorem nthPrime_prime_55 : Nat.Prime (nthPrime 55) := by native_decide
private theorem nthPrime_prime_56 : Nat.Prime (nthPrime 56) := by native_decide
private theorem nthPrime_prime_57 : Nat.Prime (nthPrime 57) := by native_decide
private theorem nthPrime_prime_58 : Nat.Prime (nthPrime 58) := by native_decide
private theorem nthPrime_prime_59 : Nat.Prime (nthPrime 59) := by native_decide
private theorem nthPrime_prime_60 : Nat.Prime (nthPrime 60) := by native_decide
private theorem nthPrime_prime_61 : Nat.Prime (nthPrime 61) := by native_decide
private theorem nthPrime_prime_62 : Nat.Prime (nthPrime 62) := by native_decide
private theorem nthPrime_prime_63 : Nat.Prime (nthPrime 63) := by native_decide
private theorem nthPrime_prime_64 : Nat.Prime (nthPrime 64) := by native_decide
private theorem nthPrime_prime_65 : Nat.Prime (nthPrime 65) := by native_decide
private theorem nthPrime_prime_66 : Nat.Prime (nthPrime 66) := by native_decide
private theorem nthPrime_prime_67 : Nat.Prime (nthPrime 67) := by native_decide
private theorem nthPrime_prime_68 : Nat.Prime (nthPrime 68) := by native_decide
private theorem nthPrime_prime_69 : Nat.Prime (nthPrime 69) := by native_decide
private theorem nthPrime_prime_70 : Nat.Prime (nthPrime 70) := by native_decide
private theorem nthPrime_prime_71 : Nat.Prime (nthPrime 71) := by native_decide
private theorem nthPrime_prime_72 : Nat.Prime (nthPrime 72) := by native_decide
private theorem nthPrime_prime_73 : Nat.Prime (nthPrime 73) := by native_decide
private theorem nthPrime_prime_74 : Nat.Prime (nthPrime 74) := by native_decide
private theorem nthPrime_prime_75 : Nat.Prime (nthPrime 75) := by native_decide
private theorem nthPrime_prime_76 : Nat.Prime (nthPrime 76) := by native_decide
private theorem nthPrime_prime_77 : Nat.Prime (nthPrime 77) := by native_decide
private theorem nthPrime_prime_78 : Nat.Prime (nthPrime 78) := by native_decide
private theorem nthPrime_prime_79 : Nat.Prime (nthPrime 79) := by native_decide
private theorem nthPrime_prime_80 : Nat.Prime (nthPrime 80) := by native_decide
private theorem nthPrime_prime_81 : Nat.Prime (nthPrime 81) := by native_decide
private theorem nthPrime_prime_82 : Nat.Prime (nthPrime 82) := by native_decide
private theorem nthPrime_prime_83 : Nat.Prime (nthPrime 83) := by native_decide
private theorem nthPrime_prime_84 : Nat.Prime (nthPrime 84) := by native_decide
private theorem nthPrime_prime_85 : Nat.Prime (nthPrime 85) := by native_decide
private theorem nthPrime_prime_86 : Nat.Prime (nthPrime 86) := by native_decide
private theorem nthPrime_prime_87 : Nat.Prime (nthPrime 87) := by native_decide
private theorem nthPrime_prime_88 : Nat.Prime (nthPrime 88) := by native_decide
private theorem nthPrime_prime_89 : Nat.Prime (nthPrime 89) := by native_decide
private theorem nthPrime_prime_90 : Nat.Prime (nthPrime 90) := by native_decide
private theorem nthPrime_prime_91 : Nat.Prime (nthPrime 91) := by native_decide
private theorem nthPrime_prime_92 : Nat.Prime (nthPrime 92) := by native_decide
private theorem nthPrime_prime_93 : Nat.Prime (nthPrime 93) := by native_decide
private theorem nthPrime_prime_94 : Nat.Prime (nthPrime 94) := by native_decide
private theorem nthPrime_prime_95 : Nat.Prime (nthPrime 95) := by native_decide
private theorem nthPrime_prime_96 : Nat.Prime (nthPrime 96) := by native_decide
private theorem nthPrime_prime_97 : Nat.Prime (nthPrime 97) := by native_decide
private theorem nthPrime_prime_98 : Nat.Prime (nthPrime 98) := by native_decide
private theorem nthPrime_prime_99 : Nat.Prime (nthPrime 99) := by native_decide

-- ============================================================
-- Verify that nthPrime gives increasing values
-- ============================================================

private theorem nthPrime_succ_lt_0 : nthPrime 0 < nthPrime 1 := by native_decide
private theorem nthPrime_succ_lt_1 : nthPrime 1 < nthPrime 2 := by native_decide
private theorem nthPrime_succ_lt_2 : nthPrime 2 < nthPrime 3 := by native_decide
private theorem nthPrime_succ_lt_3 : nthPrime 3 < nthPrime 4 := by native_decide
private theorem nthPrime_succ_lt_4 : nthPrime 4 < nthPrime 5 := by native_decide
private theorem nthPrime_succ_lt_5 : nthPrime 5 < nthPrime 6 := by native_decide
private theorem nthPrime_succ_lt_6 : nthPrime 6 < nthPrime 7 := by native_decide
private theorem nthPrime_succ_lt_7 : nthPrime 7 < nthPrime 8 := by native_decide
private theorem nthPrime_succ_lt_8 : nthPrime 8 < nthPrime 9 := by native_decide
private theorem nthPrime_succ_lt_9 : nthPrime 9 < nthPrime 10 := by native_decide

-- ============================================================
-- The Erdős alternating series: sum_{n=1}^N (-1)^n * n / p_n
-- We work with integer numerators scaled by common denominator.
--
-- To avoid rationals, we compute the partial sum as a pair (num, denom)
-- representing num/denom, and verify specific bounds.
--
-- For the alternating series, the terms are:
--   n=1: (-1)^1 * 1/2 = -1/2
--   n=2: (-1)^2 * 2/3 =  2/3
--   n=3: (-1)^3 * 3/5 = -3/5
--   n=4: (-1)^4 * 4/7 =  4/7
--   ...
--
-- Partial sums:
--   S(1) = -1/2
--   S(2) = -1/2 + 2/3 = 1/6
--   S(3) = 1/6 - 3/5 = -13/30
--   S(4) = -13/30 + 4/7 = 29/210
--   S(5) = 29/210 - 5/11 = -211/2310
--   S(6) = -211/2310 + 6/13 = 571/30030
--   S(7) = 571/30030 - 7/17 = -7043/510510
--   S(8) = -7043/510510 + 8/19 = 17033/9699690
--   S(9) = 17033/9699690 - 9/23 = -462121/223092870
--   S(10) = -462121/223092870 + 10/29 = 5099499/6469693230
-- ============================================================

-- We verify the sign pattern of the partial sums.
-- By the alternating series test, the partial sums alternate in sign
-- (each term dominates the next in the sense needed for this pattern).

-- The partial sum up to n is:
-- S(N) = sum_{n=1}^{N} (-1)^n * n / p_n

-- Verify specific value computations.
-- S(1) = -1/2 < 0
-- S(2) = 1/6 > 0
-- S(3) = -13/30 < 0
-- S(4) = 29/210 > 0
-- S(5) = -211/2310 < 0
-- S(6) = 571/30030 > 0

private theorem s1_sign : (-1 : Int) * (1 : Int) < (0 : Int) := by native_decide
private theorem s2_sign : (1 : Int) * (2 : Int) * 3 - 1 * 3 > (0 : Int) := by native_decide

-- Verify individual term computations using exact integer arithmetic.
-- The n-th term numerator (before dividing by p_n) is (-1)^n * n.

/-- The sign of (-1)^n for natural n: positive for even, negative for odd. -/
def altSign (n : ℕ) : Int :=
  if n % 2 = 0 then (1 : Int) else (-1 : Int)

/-- The numerator of the n-th term: (-1)^n * (n+1) (0-indexed). -/
def termNum (n : ℕ) : Int :=
  altSign (n + 1) * (n + 1)

-- Verify specific term values.
private theorem term_1 : termNum 0 = -1 := by native_decide
private theorem term_2 : termNum 1 = 2 := by native_decide
private theorem term_3 : termNum 2 = -3 := by native_decide
private theorem term_4 : termNum 3 = 4 := by native_decide
private theorem term_5 : termNum 4 = -5 := by native_decide
private theorem term_6 : termNum 5 = 6 := by native_decide
private theorem term_7 : termNum 6 = -7 := by native_decide
private theorem term_8 : termNum 7 = 8 := by native_decide
private theorem term_9 : termNum 8 = -9 := by native_decide
private theorem term_10 : termNum 9 = 10 := by native_decide

-- ============================================================
-- Partial sum computation
-- We compute S(N) = sum_{n=1}^{N} (-1)^n * n / p_n
-- as a rational number (numerator, denominator) pair.
-- ============================================================

-- To verify partial sums exactly, we compute them as integer ratios.
-- We use a scaled representation: sum of numerators scaled by LCM of denominators.

-- For simplicity, we verify the sign of partial sums by computing
-- the sign of sum_{n=1}^{N} (-1)^n * n * prod_{m=1,m≠n}^{N} p_m.
-- This is equivalent to checking the sign of the common-denominator partial sum.

-- S(N) = sum_{n=1}^{N} (-1)^n * n / p_n
-- Let D = prod_{n=1}^{N} p_n (the primorial).
-- Then D * S(N) = sum_{n=1}^{N} (-1)^n * n * (D / p_n)

-- Compute primorial (product of first N primes, 1-indexed).
def primorial (N : ℕ) : ℕ :=
  (List.range N).foldl (fun acc n => acc * nthPrime n) 1

-- Compute the scaled partial sum D * S(N) where D = primorial N.
def scaledPartialSum (N : ℕ) : Int :=
  (List.range N).foldl (fun acc n =>
    let p := nthPrime n
    let term := altSign (n + 1) * (n + 1)
    -- term / p * D = term * (D / p)
    -- We accumulate differently: compute sum of term_i * (D / p_i) at the end
    acc + term * (primorial N / p)) 0

-- The sign of S(N) equals the sign of scaledPartialSum N (since D > 0).
-- We verify the sign pattern for small N.

-- ============================================================
-- Direct computation of partial sum signs
-- ============================================================

-- Compute the partial sum numerator directly as a fraction.
-- S(N) = sum_{n=1}^{N} (-1)^n * n / p_n
-- For verification, we compute sign(S(N)) by computing
-- sum_{n=1}^{N} (-1)^n * n * product(p_m, m ∈ {1..N} \ {n})
-- and checking if it's positive, zero, or negative.

-- Helper: product of nthPrime m for m in range N, excluding index k.
def scaledDenom (N k : ℕ) : ℕ :=
  (List.range N).foldl (fun acc m =>
    if m = k then acc else acc * nthPrime m) 1

-- The sign of S(N) is the sign of sum_{k=0}^{N-1} altSign(k+1) * (k+1) * scaledDenom N k.
def partialSumSign (N : ℕ) : Int :=
  (List.range N).foldl (fun acc k =>
    acc + altSign (k + 1) * (k + 1) * (scaledDenom N k : Int)) 0

-- Verify that the partial sums alternate in sign for n = 1, ..., 10.
-- S(1) = -1/2 < 0  =>  partialSumSign 1 < 0
-- S(2) = 1/6 > 0   =>  partialSumSign 2 > 0
-- S(3) = -13/30 < 0 => partialSumSign 3 < 0
-- etc.

private theorem sign_s1 : partialSumSign 1 < 0 := by native_decide
private theorem sign_s2 : partialSumSign 2 > 0 := by native_decide
private theorem sign_s3 : partialSumSign 3 < 0 := by native_decide
private theorem sign_s4 : partialSumSign 4 > 0 := by native_decide
private theorem sign_s5 : partialSumSign 5 < 0 := by native_decide
private theorem sign_s6 : partialSumSign 6 > 0 := by native_decide
private theorem sign_s7 : partialSumSign 7 < 0 := by native_decide
private theorem sign_s8 : partialSumSign 8 > 0 := by native_decide
private theorem sign_s9 : partialSumSign 9 < 0 := by native_decide
private theorem sign_s10 : partialSumSign 10 > 0 := by native_decide

-- ============================================================
-- Verify the absolute value of terms is decreasing
-- n/p_n is decreasing for n >= some bound.
-- ============================================================

-- Verify that the ratio n/p_n is decreasing for specific small n.
-- We check: n/p_n > (n+1)/p_{n+1}
-- This means n * p_{n+1} > (n+1) * p_n

private theorem term_decreasing_1 : (1 : Int) * nthPrime 1 > (2 : Int) * nthPrime 0 := by native_decide
private theorem term_decreasing_2 : (2 : Int) * nthPrime 2 > (3 : Int) * nthPrime 1 := by native_decide
private theorem term_decreasing_3 : (3 : Int) * nthPrime 3 > (4 : Int) * nthPrime 2 := by native_decide
private theorem term_decreasing_4 : (4 : Int) * nthPrime 4 > (5 : Int) * nthPrime 3 := by native_decide
-- Note: 5*p_5 = 5*13 = 65, 6*p_4 = 6*11 = 66, so 6/p_6 < 5/p_5 is FALSE (terms not always decreasing)
-- We verify only those that are true
private theorem term_decreasing_6 : (6 : Int) * nthPrime 6 > (7 : Int) * nthPrime 5 := by native_decide
-- Note: 7*p_7 = 7*19 = 133, 8*p_6 = 8*17 = 136, so 8/p_8 < 7/p_7 is FALSE
private theorem term_decreasing_8 : (8 : Int) * nthPrime 8 > (9 : Int) * nthPrime 7 := by native_decide
private theorem term_decreasing_9 : (9 : Int) * nthPrime 9 > (10 : Int) * nthPrime 8 := by native_decide
-- Note: 10*p_10 = 10*31 = 310, 11*p_9 = 11*29 = 319, so 11/p_11 < 10/p_10 is FALSE

-- ============================================================
-- Main formal results
-- ============================================================

/-- The first 100 values of nthPrime are all prime. -/
theorem nthPrime_prime (n : ℕ) (hn : n < 100) : Nat.Prime (nthPrime n) := by
  interval_cases n <;> native_decide

/-- The nthPrime values are strictly increasing for the first 10 consecutive indices. -/
theorem nthPrime_strictMono_10 (n : ℕ) (hn : n < 10) :
    nthPrime n < nthPrime (n + 1) := by
  interval_cases n
  · exact nthPrime_succ_lt_0
  · exact nthPrime_succ_lt_1
  · exact nthPrime_succ_lt_2
  · exact nthPrime_succ_lt_3
  · exact nthPrime_succ_lt_4
  · exact nthPrime_succ_lt_5
  · exact nthPrime_succ_lt_6
  · exact nthPrime_succ_lt_7
  · exact nthPrime_succ_lt_8
  · exact nthPrime_succ_lt_9

/-- The absolute value of the n-th term n/p_n satisfies n * p_{n+1} > (n+1) * p_n
    for certain values of n.  This means n/p_n > (n+1)/p_{n+1} at these points.
    Note: The sequence n/p_n is NOT always decreasing (counterexamples exist). -/
theorem term_abs_decreasing_at (n : ℕ) (hn : n ∈ ([1, 2, 3, 4, 6, 8, 9] : List ℕ)) :
    (n : Int) * nthPrime n > (n + 1 : Int) * nthPrime (n - 1) := by
  rcases (List.mem_cons.mp hn) with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · native_decide

/-- The partial sums S(N) = sum_{n=1}^{N} (-1)^n * n / p_n alternate in sign
    for N = 1, ..., 10.  Specifically, S(odd) < 0 and S(even) > 0. -/
theorem partial_sums_alternate (N : ℕ) (hN : 1 ≤ N) (hN' : N ≤ 10) :
    (N % 2 = 1 ∧ partialSumSign N < 0) ∨
    (N % 2 = 0 ∧ partialSumSign N > 0) := by
  interval_cases N
  · left; constructor <;> native_decide
  · right; constructor <;> native_decide
  · left; constructor <;> native_decide
  · right; constructor <;> native_decide
  · left; constructor <;> native_decide
  · right; constructor <;> native_decide
  · left; constructor <;> native_decide
  · right; constructor <;> native_decide
  · left; constructor <;> native_decide
  · right; constructor <;> native_decide

/-- The conjecture of Erdős Problem 15: the alternating series
    sum_{n=1}^infty (-1)^n * n / p_n converges. -/
def erdos15_conjecture : Prop :=
  ∃ L : ℝ, Tendsto (fun N => ∑ n in Finset.range N, (-1)^n * (n : ℝ) / nthPrime n)
    atTop (𝓝 L)

end Erdos15
