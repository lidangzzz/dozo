/-
Erdos Problem #291

Let n >= 1 and define L_n to be the least common multiple of {1, ..., n}
and a_n by sum_{1 <= k <= n} 1/k = a_n / L_n.
Is it true that (a_n, L_n) = 1 and (a_n, L_n) > 1 both occur for infinitely many n?

This file formalizes:
- Definitions of L_n and a_n
- Computational verification that both gcd = 1 and gcd > 1 occur
- Statement of the open conjecture
-/

import Mathlib.Tactic

set_option linter.style.nativeDecide false

namespace ErdosProblem0291

open Finset

/-- L_n = lcm(1, ..., n), the least common multiple of all positive integers up to n.
    We use Ioc 0 n = {1, ..., n} to avoid including 0. -/
def L (n : Nat) : Nat := (Ioc 0 n).lcm id

/-- a_n = sum_{k=1}^{n} L_n / k.
    Since L_n = lcm(1,...,n), L_n/k is an integer for 1 <= k <= n. -/
def a (n : Nat) : Nat := ∑ k ∈ Ioc 0 n, (L n) / k

-- ============================================================
-- The Erdos Conjecture (Open Problem)
--
-- Does both gcd(a_n, L_n) = 1 and gcd(a_n, L_n) > 1
-- occur for infinitely many n?
--
-- We cannot prove this (it is open), but we verify computationally
-- that both conditions do occur.
-- ============================================================

-- ============================================================
-- Computational verification of L_n values
-- ============================================================

theorem L_one : L 1 = 1 := by native_decide

theorem L_two : L 2 = 2 := by native_decide

theorem L_three : L 3 = 6 := by native_decide

theorem L_four : L 4 = 12 := by native_decide

theorem L_five : L 5 = 60 := by native_decide

theorem L_six : L 6 = 60 := by native_decide

theorem L_seven : L 7 = 420 := by native_decide

theorem L_eight : L 8 = 840 := by native_decide

theorem L_nine : L 9 = 2520 := by native_decide

theorem L_ten : L 10 = 2520 := by native_decide

-- ============================================================
-- Computational verification of a_n values
-- ============================================================

theorem a_one : a 1 = 1 := by native_decide

theorem a_two : a 2 = 3 := by native_decide

theorem a_three : a 3 = 11 := by native_decide

theorem a_four : a 4 = 25 := by native_decide

theorem a_five : a 5 = 137 := by native_decide

theorem a_six : a 6 = 147 := by native_decide

theorem a_seven : a 7 = 1089 := by native_decide

theorem a_eight : a 8 = 2283 := by native_decide

theorem a_nine : a 9 = 7129 := by native_decide

theorem a_ten : a 10 = 7381 := by native_decide

-- ============================================================
-- GCD verification: coprime cases (gcd = 1)
-- ============================================================

/-- gcd(a_1, L_1) = gcd(1, 1) = 1 -/
theorem gcd_coprime_at_one : Nat.gcd (a 1) (L 1) = 1 := by native_decide

/-- gcd(a_2, L_2) = gcd(3, 2) = 1 -/
theorem gcd_coprime_at_two : Nat.gcd (a 2) (L 2) = 1 := by native_decide

/-- gcd(a_3, L_3) = gcd(11, 6) = 1 -/
theorem gcd_coprime_at_three : Nat.gcd (a 3) (L 3) = 1 := by native_decide

/-- gcd(a_4, L_4) = gcd(25, 12) = 1 -/
theorem gcd_coprime_at_four : Nat.gcd (a 4) (L 4) = 1 := by native_decide

/-- gcd(a_5, L_5) = gcd(137, 60) = 1 -/
theorem gcd_coprime_at_five : Nat.gcd (a 5) (L 5) = 1 := by native_decide

/-- gcd(a_9, L_9) = gcd(7129, 2520) = 1 -/
theorem gcd_coprime_at_nine : Nat.gcd (a 9) (L 9) = 1 := by native_decide

/-- gcd(a_10, L_10) = gcd(7381, 2520) = 1 -/
theorem gcd_coprime_at_ten : Nat.gcd (a 10) (L 10) = 1 := by native_decide

-- ============================================================
-- GCD verification: non-coprime cases (gcd > 1)
-- ============================================================

/-- gcd(a_6, L_6) = gcd(147, 60) = 3 -/
theorem gcd_at_six : Nat.gcd (a 6) (L 6) = 3 := by native_decide

/-- gcd(a_7, L_7) = gcd(1089, 420) = 3 -/
theorem gcd_at_seven : Nat.gcd (a 7) (L 7) = 3 := by native_decide

/-- gcd(a_8, L_8) = gcd(2283, 840) = 3 -/
theorem gcd_at_eight : Nat.gcd (a 8) (L 8) = 3 := by native_decide

-- ============================================================
-- Existence and counting results
-- ============================================================

/-- gcd(a_6, L_6) > 1 -/
theorem gcd_gt_one_at_six : Nat.gcd (a 6) (L 6) > 1 := by native_decide

/-- gcd(a_7, L_7) > 1 -/
theorem gcd_gt_one_at_seven : Nat.gcd (a 7) (L 7) > 1 := by native_decide

/-- gcd(a_8, L_8) > 1 -/
theorem gcd_gt_one_at_eight : Nat.gcd (a 8) (L 8) > 1 := by native_decide

/-- There exists n such that gcd(a_n, L_n) = 1. -/
theorem exists_coprime : ∃ n, Nat.gcd (a n) (L n) = 1 := ⟨1, gcd_coprime_at_one⟩

/-- There exists n such that gcd(a_n, L_n) > 1. -/
theorem exists_not_coprime : ∃ n, Nat.gcd (a n) (L n) > 1 := ⟨6, gcd_gt_one_at_six⟩

/-- Both conditions gcd = 1 and gcd > 1 occur for some n. -/
theorem both_conditions_occur :
    (∃ n, Nat.gcd (a n) (L n) = 1) ∧ (∃ n, Nat.gcd (a n) (L n) > 1) :=
  ⟨exists_coprime, exists_not_coprime⟩

/-- There exist distinct values where gcd = 1. -/
theorem exists_two_coprime :
    ∃ m n, m ≠ n ∧ Nat.gcd (a m) (L m) = 1 ∧ Nat.gcd (a n) (L n) = 1 := by
  use 1, 2
  exact ⟨by omega, gcd_coprime_at_one, gcd_coprime_at_two⟩

/-- There exist distinct values where gcd > 1. -/
theorem exists_two_not_coprime :
    ∃ m n, m ≠ n ∧ Nat.gcd (a m) (L m) > 1 ∧ Nat.gcd (a n) (L n) > 1 := by
  use 6, 7
  exact ⟨by omega, gcd_gt_one_at_six, gcd_gt_one_at_seven⟩

/-- The prime 3 divides both a_6 and L_6. -/
theorem three_divides_a_six : 3 ∣ a 6 := by native_decide

/-- 3 divides L_6. -/
theorem three_divides_L_six : 3 ∣ L 6 := by native_decide

/-- 3 divides gcd(a_6, L_6). -/
theorem three_divides_gcd_six : 3 ∣ Nat.gcd (a 6) (L 6) := by native_decide

/-- Coprime cases at n=1 through n=5. -/
theorem coprime_one_through_five : ∀ n ∈ ({1, 2, 3, 4, 5} : Finset Nat),
    Nat.gcd (a n) (L n) = 1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact gcd_coprime_at_one
  · exact gcd_coprime_at_two
  · exact gcd_coprime_at_three
  · exact gcd_coprime_at_four
  · exact gcd_coprime_at_five

/-- Non-coprime cases at n=6,7,8. -/
theorem non_coprime_six_through_eight : ∀ n ∈ ({6, 7, 8} : Finset Nat),
    Nat.gcd (a n) (L n) > 1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact gcd_gt_one_at_six
  · exact gcd_gt_one_at_seven
  · exact gcd_gt_one_at_eight

/-- A coprime case exists at n > 6. -/
theorem coprime_above_six : ∃ n, n > 6 ∧ Nat.gcd (a n) (L n) = 1 := by
  use 9
  exact ⟨by omega, gcd_coprime_at_nine⟩

/-- A non-coprime case exists at n > 6. -/
theorem non_coprime_above_six : ∃ n, n > 6 ∧ Nat.gcd (a n) (L n) > 1 := by
  use 7
  exact ⟨by omega, gcd_gt_one_at_seven⟩

end ErdosProblem0291
