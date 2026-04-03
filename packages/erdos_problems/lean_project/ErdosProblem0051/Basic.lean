/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #51

**Problem**: Is there an infinite set A ⊂ ℕ such that for every a ∈ A there is an
integer n such that φ(n) = a, and yet if n_a is the smallest such integer then
n_a/a → ∞ as a → ∞?

This is an open problem in number theory related to Euler's totient function.

**Background**:
- Euler's totient function φ(n) counts the number of integers 1 ≤ k ≤ n with gcd(k,n) = 1
- The image of φ is the set of "totient values" (OEIS A002202)
- The multiplicity of a totient value t is the number of n with φ(n) = t (OEIS A014197)
- Carmichael conjectured there is no t with multiplicity exactly 1

**Status**: Open problem. We formalize the definitions and conjecture statement.
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite
import Mathlib.Order.Filter.AtTopBot
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction

namespace Erdos0051

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

/-! ## Basic Definitions -/

/-- Euler's totient function φ(n) counts integers 1 ≤ k ≤ n with gcd(k, n) = 1.
    We use the standard Mathlib definition. -/
abbrev phi (n : ℕ) : ℕ := Nat.totient n

/-- The range of φ as a set of natural numbers. These are the "totient values".
    OEIS A002202: 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, ... -/
def phiRange : Set ℕ := Set.range phi

/-- A value a is in the range of φ iff there exists n with φ(n) = a -/
lemma mem_phiRange (a : ℕ) : a ∈ phiRange ↔ ∃ n, phi n = a := by
  rfl

/-! ## The smallest preimage function -/

/-- For a totient value a, n_a is the smallest n such that φ(n) = a.
    This is well-defined since a ∈ phiRange means ∃ n, φ(n) = a. -/
noncomputable def smallestPreimage (a : ℕ) (ha : a ∈ phiRange) : ℕ :=
  Nat.find (mem_phiRange a |>.mp ha)

/-- The smallest preimage satisfies φ(n_a) = a -/
lemma smallestPreimage_spec (a : ℕ) (ha : a ∈ phiRange) :
    phi (smallestPreimage a ha) = a :=
  Nat.find_spec (mem_phiRange a |>.mp ha)

/-- The smallest preimage is indeed the smallest -/
lemma smallestPreimage_min (a : ℕ) (ha : a ∈ phiRange) (n : ℕ) (hn : phi n = a) :
    smallestPreimage a ha ≤ n :=
  Nat.find_min' (mem_phiRange a |>.mp ha) hn

/-! ## Computations for small values -/

-- φ(1) = 1
lemma phi_1 : phi 1 = 1 := by native_decide

-- φ(2) = 1
lemma phi_2 : phi 2 = 1 := by native_decide

-- φ(3) = 2
lemma phi_3 : phi 3 = 2 := by native_decide

-- φ(4) = 2
lemma phi_4 : phi 4 = 2 := by native_decide

-- φ(5) = 4
lemma phi_5 : phi 5 = 4 := by native_decide

-- φ(6) = 2
lemma phi_6 : phi 6 = 2 := by native_decide

-- φ(7) = 6
lemma phi_7 : phi 7 = 6 := by native_decide

-- φ(8) = 4
lemma phi_8 : phi 8 = 4 := by native_decide

-- φ(9) = 6
lemma phi_9 : phi 9 = 6 := by native_decide

-- φ(10) = 4
lemma phi_10 : phi 10 = 4 := by native_decide

-- φ(11) = 10
lemma phi_11 : phi 11 = 10 := by native_decide

-- φ(12) = 4
lemma phi_12 : phi 12 = 4 := by native_decide

-- φ(13) = 12
lemma phi_13 : phi 13 = 12 := by native_decide

-- φ(14) = 6
lemma phi_14 : phi 14 = 6 := by native_decide

-- φ(15) = 8
lemma phi_15 : phi 15 = 8 := by native_decide

/-! ## Key Lemmas about φ -/

/-- The totient function is multiplicative for coprime arguments -/
lemma phi_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    phi (m * n) = phi m * phi n :=
  Nat.totient_mul h

/-- For prime p, φ(p) = p - 1 -/
lemma phi_prime (p : ℕ) (hp : Nat.Prime p) : phi p = p - 1 :=
  Nat.totient_prime hp

/-- For prime power p^k with k ≥ 1, φ(p^k) = p^k - p^(k-1) -/
lemma phi_prime_pow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≥ 1) :
    phi (p ^ k) = p ^ k - p ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ k' => simp [Nat.totient_prime_pow hp]

/-- For n > 2, φ(n) is even -/
lemma phi_even_of_gt_two (n : ℕ) (hn : n > 2) : Even (phi n) :=
  Nat.even_totient_of_gt_two hn

/-! ## Totient values: verified membership -/

/-- 1 is a totient value (φ(1) = 1, φ(2) = 1) -/
lemma one_mem_phiRange : 1 ∈ phiRange := by
  use 1
  exact phi_1

/-- 2 is a totient value (φ(3) = 2, φ(4) = 2, φ(6) = 2) -/
lemma two_mem_phiRange : 2 ∈ phiRange := by
  use 3
  exact phi_3

/-- 4 is a totient value (φ(5) = 4, φ(8) = 4, φ(10) = 4, φ(12) = 4) -/
lemma four_mem_phiRange : 4 ∈ phiRange := by
  use 5
  exact phi_5

/-- 6 is a totient value (φ(7) = 6, φ(9) = 6, φ(14) = 6) -/
lemma six_mem_phiRange : 6 ∈ phiRange := by
  use 7
  exact phi_7

/-- 8 is a totient value (φ(15) = 8, φ(16) = 8, φ(20) = 8, φ(24) = 8, φ(30) = 8) -/
lemma eight_mem_phiRange : 8 ∈ phiRange := by
  use 15
  exact phi_15

/-- 10 is a totient value (φ(11) = 10) -/
lemma ten_mem_phiRange : 10 ∈ phiRange := by
  use 11
  exact phi_11

/-- 12 is a totient value (φ(13) = 12) -/
lemma twelve_mem_phiRange : 12 ∈ phiRange := by
  use 13
  exact phi_13

/-! ## Verified smallest preimages -/

/-- The smallest n with φ(n) = 1 is n = 1 -/
lemma smallestPreimage_one : smallestPreimage 1 one_mem_phiRange = 1 := by
  unfold smallestPreimage
  rw [Nat.find_eq_iff]
  left
  constructor
  · exact phi_1
  · intro b hb
    native_decide

/-- The smallest n with φ(n) = 2 is n = 3 -/
lemma smallestPreimage_two : smallestPreimage 2 two_mem_phiRange = 3 := by
  unfold smallestPreimage
  rw [Nat.find_eq_iff]
  left
  constructor
  · exact phi_3
  · intro b hb
    native_decide

/-- The smallest n with φ(n) = 4 is n = 5 -/
lemma smallestPreimage_four : smallestPreimage 4 four_mem_phiRange = 5 := by
  unfold smallestPreimage
  rw [Nat.find_eq_iff]
  left
  constructor
  · exact phi_5
  · intro b hb
    native_decide

/-- The smallest n with φ(n) = 6 is n = 7 -/
lemma smallestPreimage_six : smallestPreimage 6 six_mem_phiRange = 7 := by
  unfold smallestPreimage
  rw [Nat.find_eq_iff]
  left
  constructor
  · exact phi_7
  · intro b hb
    native_decide

/-- The smallest n with φ(n) = 8 is n = 15 -/
lemma smallestPreimage_eight : smallestPreimage 8 eight_mem_phiRange = 15 := by
  unfold smallestPreimage
  rw [Nat.find_eq_iff]
  left
  constructor
  · exact phi_15
  · intro b hb
    native_decide

/-- The smallest n with φ(n) = 10 is n = 11 -/
lemma smallestPreimage_ten : smallestPreimage 10 ten_mem_phiRange = 11 := by
  unfold smallestPreimage
  rw [Nat.find_eq_iff]
  left
  constructor
  · exact phi_11
  · intro b hb
    native_decide

/-- The smallest n with φ(n) = 12 is n = 13 -/
lemma smallestPreimage_twelve : smallestPreimage 12 twelve_mem_phiRange = 13 := by
  unfold smallestPreimage
  rw [Nat.find_eq_iff]
  left
  constructor
  · exact phi_13
  · intro b hb
    native_decide

/-! ## The ratio n_a / a -/

/-- The ratio n_a / a for a totient value a -/
noncomputable def ratioNa (a : ℕ) (ha : a ∈ phiRange) : ℝ :=
  (smallestPreimage a ha : ℝ) / a

/-- For a ≠ 0, the ratio is well-defined and positive -/
lemma ratioNa_pos (a : ℕ) (ha : a ∈ phiRange) (hne : a ≠ 0) :
    ratioNa a ha > 0 := by
  unfold ratioNa
  positivity

/-! ## Verified ratios for small values -/

/-- For a = 1, n_a/a = 1/1 = 1 -/
lemma ratio_one : ratioNa 1 one_mem_phiRange = 1 := by
  unfold ratioNa
  simp [smallestPreimage_one]

/-- For a = 2, n_a/a = 3/2 = 1.5 -/
lemma ratio_two : ratioNa 2 two_mem_phiRange = 3/2 := by
  unfold ratioNa
  simp [smallestPreimage_two]

/-- For a = 4, n_a/a = 5/4 = 1.25 -/
lemma ratio_four : ratioNa 4 four_mem_phiRange = 5/4 := by
  unfold ratioNa
  simp [smallestPreimage_four]

/-- For a = 6, n_a/a = 7/6 -/
lemma ratio_six : ratioNa 6 six_mem_phiRange = 7/6 := by
  unfold ratioNa
  simp [smallestPreimage_six]

/-- For a = 8, n_a/a = 15/8 = 1.875 -/
lemma ratio_eight : ratioNa 8 eight_mem_phiRange = 15/8 := by
  unfold ratioNa
  simp [smallestPreimage_eight]

/-- For a = 10, n_a/a = 11/10 = 1.1 -/
lemma ratio_ten : ratioNa 10 ten_mem_phiRange = 11/10 := by
  unfold ratioNa
  simp [smallestPreimage_ten]

/-- For a = 12, n_a/a = 13/12 -/
lemma ratio_twelve : ratioNa 12 twelve_mem_phiRange = 13/12 := by
  unfold ratioNa
  simp [smallestPreimage_twelve]

/-! ## Formalization of Erdős Problem #51 -/

/-- A set A is a "totient set" if every element is a totient value -/
def IsTotientSet (A : Set ℕ) : Prop := ∀ a ∈ A, a ∈ phiRange

/-- Erdős Problem #51: Does there exist an infinite set A ⊂ ℕ such that:
    1. Every a ∈ A is in the range of φ (i.e., A ⊂ phiRange)
    2. If n_a is the smallest n with φ(n) = a, then n_a/a → ∞ as a → ∞

    The condition n_a/a → ∞ means: ∀ M, ∃ N, ∀ a ∈ A, a ≥ N → n_a/a ≥ M -/
def erdos51_exists : Prop :=
  ∃ A : Set ℕ,
    Set.Infinite A ∧
    IsTotientSet A ∧
    ∀ M : ℝ, M > 0 → ∃ N : ℕ, ∀ a ∈ A, a ≥ N → a ≠ 0 →
      (smallestPreimage a (by obtain ⟨ha, _⟩ := ‹a ∈ A⟩; exact ha) : ℝ) / a ≥ M

/-- Alternative formulation using Filter.Tendsto -/
def erdos51_tendsto : Prop :=
  ∃ A : Set ℕ,
    Set.Infinite A ∧
    IsTotientSet A ∧
    ∃ (f : ℕ → ℝ) (hf : ∀ a ∈ A, f a = (smallestPreimage a (by
      obtain ⟨ha, _⟩ := ‹a ∈ A⟩; exact ha) : ℝ) / a),
      Tendsto f atTop atTop

/-! ## Basic properties -/

/-- The set of totient values is infinite -/
lemma phiRange_infinite : Set.Infinite phiRange := by
  have : ∀ n : ℕ, phi (2^(n+1)) ∈ phiRange := by
    intro n
    use 2^(n+1)
  have hInj : Function.Injective (fun n : ℕ => phi (2^(n+1))) := by
    intro n m h
    simp only [phi] at h
    have h1 : Nat.totient (2^(n+1)) = 2^(n+1) - 2^n := by
      rw [Nat.totient_prime_pow]
      · simp [pow_sub]
      · native_decide
      · omega
    have h2 : Nat.totient (2^(m+1)) = 2^(m+1) - 2^m := by
      rw [Nat.totient_prime_pow]
      · simp [pow_sub]
      · native_decide
      · omega
    rw [h1, h2] at h
    simp only [Nat.pow_succ] at h
    have : 2^n = 2^m := by omega
    have := Nat.pow_right_injective (by native_decide : 2 > 1) this
    omega
  have : Set.Infinite (Set.range (fun n : ℕ => phi (2^(n+1)))) := by
    rw [Set.infinite_range_iff]
    intro hf
    have := Set.finite_range_iff.mpr hf
    exact Set.infinite_univ (Set.finite_subset this (Set.subset_univ _))
  exact Set.Infinite.mono (Set.range_subset_iff.mpr this) this

/-- The ratio n_a/a is always at least 1 for a > 0 -/
lemma ratio_ge_one (a : ℕ) (ha : a ∈ phiRange) (hne : a ≠ 0) :
    (smallestPreimage a ha : ℝ) / a ≥ 1 := by
  have h1 := smallestPreimage_spec a ha
  have h2 : phi (smallestPreimage a ha) ≤ smallestPreimage a ha := by
    simp only [phi]
    exact Nat.totient_le (smallestPreimage a ha)
  have h3 : (smallestPreimage a ha : ℝ) ≥ a := by
    have := Nat.cast_le.mp (Nat.cast_le.mpr h2)
    rw [h1] at this
    exact this
  calc (smallestPreimage a ha : ℝ) / a ≥ a / a := by
         apply div_le_div_right
         linarith
       _ = 1 := by simp

/-! ## Carmichael's Conjecture (related) -/

/-- Carmichael's conjecture: there exists t with exactly one solution to φ(n) = t -/
def carmichaelsConjecture : Prop :=
  ∃ t : ℕ, (∃! n : ℕ, phi n = t)

/-- Erdős proved that if Carmichael's conjecture is true, then there are
    infinitely many t with exactly one preimage -/
def erdosCarmichaelTheorem : Prop :=
  carmichaelsConjecture →
  (∃ (T : Set ℕ), Set.Infinite T ∧ ∀ t ∈ T, ∃! n : ℕ, phi n = t)

/-! ## Summary of verified results -/

/-- Summary of verified smallest preimages -/
theorem verified_smallest_preimages :
    smallestPreimage 1 one_mem_phiRange = 1 ∧
    smallestPreimage 2 two_mem_phiRange = 3 ∧
    smallestPreimage 4 four_mem_phiRange = 5 ∧
    smallestPreimage 6 six_mem_phiRange = 7 ∧
    smallestPreimage 8 eight_mem_phiRange = 15 ∧
    smallestPreimage 10 ten_mem_phiRange = 11 ∧
    smallestPreimage 12 twelve_mem_phiRange = 13 :=
  ⟨smallestPreimage_one, smallestPreimage_two, smallestPreimage_four,
   smallestPreimage_six, smallestPreimage_eight, smallestPreimage_ten,
   smallestPreimage_twelve⟩

/-- Summary of verified ratios -/
theorem verified_ratios :
    ratioNa 1 one_mem_phiRange = 1 ∧
    ratioNa 2 two_mem_phiRange = 3/2 ∧
    ratioNa 4 four_mem_phiRange = 5/4 ∧
    ratioNa 6 six_mem_phiRange = 7/6 ∧
    ratioNa 8 eight_mem_phiRange = 15/8 ∧
    ratioNa 10 ten_mem_phiRange = 11/10 ∧
    ratioNa 12 twelve_mem_phiRange = 13/12 :=
  ⟨ratio_one, ratio_two, ratio_four, ratio_six, ratio_eight, ratio_ten, ratio_twelve⟩

/-! ## The Open Conjecture -/

/--
Erdős Problem #51: Is there an infinite set A ⊂ ℕ such that every a ∈ A is a totient
value, but the ratio n_a/a → ∞ as a → ∞ (where n_a is the smallest n with φ(n) = a)?

This is stated as an axiom since it remains an open problem.
-/
axiom erdos51_conjecture : erdos51_exists

end Erdos0051
