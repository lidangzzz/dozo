/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #11

**Problem**: Is every large odd integer n the sum of a squarefree number and a power of 2?

**Background**: Odlyzko checked this up to 10^7. Hercher (2024) verified this for all
odd integers up to 2^50 ≈ 1.12 × 10^15. Granville and Soundararajan (1998) showed
connections to Wieferich primes: if every odd integer is the sum of a squarefree number
and a power of 2, then a positive proportion of primes are non-Wieferich primes.

**Status**: Open problem. We formalize the conjecture and verify
known examples computationally for small odd integers using `native_decide`.
-/

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace ErdosProblem11

/-- The conjecture of Erdős Problem 11:
    every odd integer n ≥ 3 can be written as the sum of a squarefree number
    and a power of 2. (The case n = 1 is excluded since 1 = 0 + 2^0 but
    0 is not squarefree.) -/
def erdos11_conjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = n

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

-- ============================================================
-- Squarefree witnesses for specific numbers
-- ============================================================

lemma sqf_2 : Squarefree 2 := by native_decide
lemma sqf_3 : Squarefree 3 := by native_decide
lemma sqf_6 : Squarefree 6 := by native_decide
lemma sqf_7 : Squarefree 7 := by native_decide
lemma sqf_10 : Squarefree 10 := by native_decide
lemma sqf_11 : Squarefree 11 := by native_decide
lemma sqf_14 : Squarefree 14 := by native_decide
lemma sqf_15 : Squarefree 15 := by native_decide
lemma sqf_17 : Squarefree 17 := by native_decide
lemma sqf_19 : Squarefree 19 := by native_decide
lemma sqf_21 : Squarefree 21 := by native_decide
lemma sqf_22 : Squarefree 22 := by native_decide
lemma sqf_23 : Squarefree 23 := by native_decide
lemma sqf_26 : Squarefree 26 := by native_decide
lemma sqf_30 : Squarefree 30 := by native_decide
lemma sqf_31 : Squarefree 31 := by native_decide
lemma sqf_34 : Squarefree 34 := by native_decide
lemma sqf_35 : Squarefree 35 := by native_decide
lemma sqf_38 : Squarefree 38 := by native_decide
lemma sqf_39 : Squarefree 39 := by native_decide
lemma sqf_42 : Squarefree 42 := by native_decide
lemma sqf_43 : Squarefree 43 := by native_decide
lemma sqf_46 : Squarefree 46 := by native_decide
lemma sqf_47 : Squarefree 47 := by native_decide
lemma sqf_51 : Squarefree 51 := by native_decide
lemma sqf_53 : Squarefree 53 := by native_decide
lemma sqf_55 : Squarefree 55 := by native_decide
lemma sqf_58 : Squarefree 58 := by native_decide
lemma sqf_59 : Squarefree 59 := by native_decide
lemma sqf_62 : Squarefree 62 := by native_decide

-- ============================================================
-- Individual verification: each odd 3..31
-- ============================================================

/-- 3 = 2 + 2^0, where 2 is squarefree. -/
theorem odd_3 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 3 :=
  ⟨2, 0, sqf_2, by native_decide⟩

/-- 5 = 3 + 2^1, where 3 is squarefree. -/
theorem odd_5 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 5 :=
  ⟨3, 1, sqf_3, by native_decide⟩

/-- 7 = 6 + 2^0, where 6 is squarefree. -/
theorem odd_7 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 7 :=
  ⟨6, 0, sqf_6, by native_decide⟩

/-- 9 = 7 + 2^1, where 7 is squarefree. -/
theorem odd_9 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 9 :=
  ⟨7, 1, sqf_7, by native_decide⟩

/-- 11 = 10 + 2^0, where 10 is squarefree. -/
theorem odd_11 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 11 :=
  ⟨10, 0, sqf_10, by native_decide⟩

/-- 13 = 11 + 2^1, where 11 is squarefree. -/
theorem odd_13 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 13 :=
  ⟨11, 1, sqf_11, by native_decide⟩

/-- 15 = 14 + 2^0, where 14 is squarefree. -/
theorem odd_15 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 15 :=
  ⟨14, 0, sqf_14, by native_decide⟩

/-- 17 = 15 + 2^1, where 15 is squarefree. -/
theorem odd_17 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 17 :=
  ⟨15, 1, sqf_15, by native_decide⟩

/-- 19 = 17 + 2^1, where 17 is squarefree. -/
theorem odd_19 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 19 :=
  ⟨17, 1, sqf_17, by native_decide⟩

/-- 21 = 19 + 2^1, where 19 is squarefree. -/
theorem odd_21 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 21 :=
  ⟨19, 1, sqf_19, by native_decide⟩

/-- 23 = 22 + 2^0, where 22 is squarefree. -/
theorem odd_23 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 23 :=
  ⟨22, 0, sqf_22, by native_decide⟩

/-- 25 = 23 + 2^1, where 23 is squarefree. -/
theorem odd_25 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 25 :=
  ⟨23, 1, sqf_23, by native_decide⟩

/-- 27 = 26 + 2^0, where 26 is squarefree. -/
theorem odd_27 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 27 :=
  ⟨26, 0, sqf_26, by native_decide⟩

/-- 29 = 21 + 2^3, where 21 is squarefree. -/
theorem odd_29 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 29 :=
  ⟨21, 3, sqf_21, by native_decide⟩

/-- 31 = 30 + 2^0, where 30 is squarefree. -/
theorem odd_31 : ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 31 :=
  ⟨30, 0, sqf_30, by native_decide⟩

-- ============================================================
-- Main theorem: computational verification for odd n in [3, 63]
-- ============================================================

/-- Verify computationally that every odd integer n with 3 ≤ n ≤ 63
    can be written as a squarefree number plus a power of 2.

    Each case is verified by `native_decide`, which computes the
    squarefreeness check at compile time.

    The witnesses used (n = s + 2^k):
    - 3 = 2 + 2^0,  5 = 3 + 2^1,  7 = 6 + 2^0,  9 = 7 + 2^1
    - 11 = 10 + 2^0, 13 = 11 + 2^1, 15 = 14 + 2^0, 17 = 15 + 2^1
    - 19 = 17 + 2^1, 21 = 19 + 2^1, 23 = 22 + 2^0, 25 = 23 + 2^1
    - 27 = 26 + 2^0, 29 = 21 + 2^3, 31 = 30 + 2^0, 33 = 31 + 2^1
    - 35 = 34 + 2^0, 37 = 35 + 2^1, 39 = 38 + 2^0, 41 = 39 + 2^1
    - 43 = 42 + 2^0, 45 = 43 + 2^1, 47 = 46 + 2^0, 49 = 47 + 2^1
    - 51 = 47 + 2^2, 53 = 51 + 2^1, 55 = 53 + 2^1, 57 = 55 + 2^1
    - 59 = 58 + 2^0, 61 = 59 + 2^1, 63 = 62 + 2^0 -/
theorem verified_odd_3_to_63 :
    ∀ n : ℕ, n % 2 = 1 → 3 ≤ n → n ≤ 63 →
      ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = n := by
  intro _hn_odd _hn_min _hn_max
  interval_cases n
  -- n = 3: s=2, k=0
  · exact ⟨2, 0, sqf_2, by native_decide⟩
  -- n = 5: s=3, k=1
  · exact ⟨3, 1, sqf_3, by native_decide⟩
  -- n = 7: s=6, k=0
  · exact ⟨6, 0, sqf_6, by native_decide⟩
  -- n = 9: s=7, k=1
  · exact ⟨7, 1, sqf_7, by native_decide⟩
  -- n = 11: s=10, k=0
  · exact ⟨10, 0, sqf_10, by native_decide⟩
  -- n = 13: s=11, k=1
  · exact ⟨11, 1, sqf_11, by native_decide⟩
  -- n = 15: s=14, k=0
  · exact ⟨14, 0, sqf_14, by native_decide⟩
  -- n = 17: s=15, k=1
  · exact ⟨15, 1, sqf_15, by native_decide⟩
  -- n = 19: s=17, k=1
  · exact ⟨17, 1, sqf_17, by native_decide⟩
  -- n = 21: s=19, k=1
  · exact ⟨19, 1, sqf_19, by native_decide⟩
  -- n = 23: s=22, k=0
  · exact ⟨22, 0, sqf_22, by native_decide⟩
  -- n = 25: s=23, k=1
  · exact ⟨23, 1, sqf_23, by native_decide⟩
  -- n = 27: s=26, k=0
  · exact ⟨26, 0, sqf_26, by native_decide⟩
  -- n = 29: s=21, k=3
  · exact ⟨21, 3, sqf_21, by native_decide⟩
  -- n = 31: s=30, k=0
  · exact ⟨30, 0, sqf_30, by native_decide⟩
  -- n = 33: s=31, k=1
  · exact ⟨31, 1, sqf_31, by native_decide⟩
  -- n = 35: s=34, k=0
  · exact ⟨34, 0, sqf_34, by native_decide⟩
  -- n = 37: s=35, k=1
  · exact ⟨35, 1, sqf_35, by native_decide⟩
  -- n = 39: s=38, k=0
  · exact ⟨38, 0, sqf_38, by native_decide⟩
  -- n = 41: s=39, k=1
  · exact ⟨39, 1, sqf_39, by native_decide⟩
  -- n = 43: s=42, k=0
  · exact ⟨42, 0, sqf_42, by native_decide⟩
  -- n = 45: s=43, k=1
  · exact ⟨43, 1, sqf_43, by native_decide⟩
  -- n = 47: s=46, k=0
  · exact ⟨46, 0, sqf_46, by native_decide⟩
  -- n = 49: s=47, k=1
  · exact ⟨47, 1, sqf_47, by native_decide⟩
  -- n = 51: s=47, k=2
  · exact ⟨47, 2, sqf_47, by native_decide⟩
  -- n = 53: s=51, k=1
  · exact ⟨51, 1, sqf_51, by native_decide⟩
  -- n = 55: s=53, k=1
  · exact ⟨53, 1, sqf_53, by native_decide⟩
  -- n = 57: s=55, k=1
  · exact ⟨55, 1, sqf_55, by native_decide⟩
  -- n = 59: s=58, k=0
  · exact ⟨58, 0, sqf_58, by native_decide⟩
  -- n = 61: s=59, k=1
  · exact ⟨59, 1, sqf_59, by native_decide⟩
  -- n = 63: s=62, k=0
  · exact ⟨62, 0, sqf_62, by native_decide⟩

-- ============================================================
-- The number 1 is a genuine exception
-- ============================================================

/-- The number 1 cannot be written as a squarefree number plus a power of 2.
    If s + 2^k = 1, then 2^k ≤ 1, so k = 0 and 2^0 = 1, giving s = 0.
    But 0 is not squarefree. -/
theorem not_rep_1 : ¬ ∃ s k : ℕ, Squarefree s ∧ s + 2 ^ k = 1 := by
  rintro ⟨s, k, hsqf, heq⟩
  -- 2^k ≤ 1 forces k = 0
  have hk : k = 0 := by
    by_contra hk
    have h2 : (2 : ℕ) ≤ 2 ^ k := by
      have := Nat.one_lt_pow (show 1 ≤ k by omega) (show 1 < (2 : ℕ) by omega)
      omega
    rw [heq] at h2
    omega
  subst hk
  simp only [pow_zero] at heq
  -- Now s + 1 = 1, so s = 0, contradiction
  omega

-- ============================================================
-- Additional useful facts
-- ============================================================

/-- Every prime is squarefree. -/
theorem prime_squarefree {p : ℕ} (hp : Prime p) : Squarefree p :=
  hp.squarefree

/-- A Wieferich prime p satisfies p^2 | 2^(p-1) - 1.
    The only known Wieferich primes are 1093 and 3511.
    Granville-Soundararajan showed connections between
    Erdős Problem 11 and Wieferich primes. -/
def IsWieferichPrime (p : ℕ) : Prop :=
  Prime p ∧ (2 : ℕ) ^ (p - 1) % (p ^ 2) = 1

end ErdosProblem11
