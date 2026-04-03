/-
Erdős Problem #40

For what functions g(N) → ∞ is it true that
  |A ∩ {1,...,N}| ≫ N^(1/2)/g(N)
implies
  limsup (1_A * 1_A)(n) = ∞?

This is a stronger form of the Erdős-Turán conjecture.
This remains an open problem with a $500 prize.

This file formalizes:
1. The additive convolution 1_A * 1_A
2. The density condition involving g(N)
3. The conjecture statement
4. Computational verifications for concrete examples
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

open Finset Nat

namespace ErdosProblem0040

/-! ## Basic Definitions -/

/-- The indicator function of a Finset A.
    Returns 1 if n ∈ A, 0 otherwise. -/
def indicator (A : Finset ℕ) (n : ℕ) : ℕ :=
  if n ∈ A then 1 else 0

/-- The additive convolution (1_A * 1_A)(n) counts the number of ways
    to write n as a sum of two elements from A (ordered pairs).
    This equals the number of representations n = a + b with a, b ∈ A. -/
def additiveConvolution (A : Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum fun a => indicator A a * indicator A (n - a)

/-- A function g : ℕ → ℝ tends to infinity as N → ∞ -/
def TendsToInfinity (g : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M ≤ g n

/-! ## Helper Lemmas about the Convolution -/

/-- The convolution counts ordered pairs (a, n-a) with a ∈ A and n-a ∈ A. -/
lemma convolution_eq_sum_indicator (A : Finset ℕ) (n : ℕ) :
    additiveConvolution A n =
    (Finset.range (n + 1)).sum fun a => indicator A a * indicator A (n - a) := rfl

/-- The indicator function is always 0 or 1. -/
lemma indicator_le_one (A : Finset ℕ) (n : ℕ) : indicator A n ≤ 1 := by
  unfold indicator
  split_ifs <;> simp

/-- For a ∈ A with a ≤ n, the term a contributes 1 if n - a ∈ A as well. -/
lemma indicator_mul_indicator (A : Finset ℕ) (a n : ℕ) :
    indicator A a * indicator A (n - a) =
    if a ∈ A ∧ n - a ∈ A then 1 else 0 := by
  unfold indicator
  by_cases ha : a ∈ A <;> by_cases hb : n - a ∈ A <;> simp [ha, hb]

/-- The convolution is always non-negative. -/
lemma convolution_nonneg (A : Finset ℕ) (n : ℕ) : 0 ≤ additiveConvolution A n := by
  unfold additiveConvolution
  apply Finset.sum_nonneg
  intro x _
  unfold indicator
  split_ifs <;> simp

/-- The convolution is at most n + 1 (trivial upper bound). -/
lemma convolution_le (A : Finset ℕ) (n : ℕ) : additiveConvolution A n ≤ n + 1 := by
  unfold additiveConvolution
  have h1 : ∀ a ∈ Finset.range (n + 1), indicator A a * indicator A (n - a) ≤ 1 := by
    intro a _
    unfold indicator
    split_ifs with h1 h2 <;> simp
  calc (Finset.range (n + 1)).sum (fun a => indicator A a * indicator A (n - a))
      ≤ (Finset.range (n + 1)).sum (fun _ => (1 : ℕ)) := by
        apply Finset.sum_le_sum
        intro x hx
        exact h1 x hx
    _ = (Finset.range (n + 1)).card := by simp
    _ = n + 1 := Finset.card_range _

/-! ## Density Condition (for Sets, as in the original problem) -/

/-- The density condition for a Set A: |A ∩ {1, ..., N}| ≥ c * N^(1/2) / g(N)
    for some positive constant c and all sufficiently large N. -/
def SatisfiesDensityCondition (A : Set ℕ) (g : ℕ → ℝ) (c : ℝ) : Prop :=
  c > 0 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ((A ∩ Set.Icc 1 N).toFinset.card : ℝ) ≥ c * N.sqrt / g N

/-- The limsup of the convolution tends to infinity. -/
def LimsupConvolutionInfinity (A : Finset ℕ) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M ≤ additiveConvolution A n ∧
    ∃ m > n, M ≤ additiveConvolution A m

/-! ## The Main Conjecture -/

/-- Erdős Problem 40: For what functions g → ∞ does the density condition
    imply limsup convolution = ∞? (Using Finset for computational verification) -/
def erdos_40_conjecture_for_finset (g : ℕ → ℝ) : Prop :=
  TendsToInfinity g →
  ∀ A : Finset ℕ, ∀ c : ℝ,
    c > 0 ∧ (∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((A ∩ Finset.Icc 1 N).card : ℝ) ≥ c * N.sqrt / g N) →
    LimsupConvolutionInfinity A

/-- The full conjecture: there exists some g → ∞ for which this holds. -/
def erdos_40_exists_function : Prop :=
  ∃ g : ℕ → ℝ, TendsToInfinity g ∧ erdos_40_conjecture_for_finset g

/-! ## Computational Verification for Small Examples -/

/-- A concrete finite set for testing: {1, 2, 3, 4} -/
def testSet1 : Finset ℕ := {1, 2, 3, 4}

/-- Convolution at 4 for testSet1: pairs (a,b) with a + b = 4, both in {1,2,3,4}.
    These are: (1,3), (2,2), (3,1) = 3 representations. -/
theorem convolution_testSet1_4 : additiveConvolution testSet1 4 = 3 := by
  native_decide

/-- Convolution at 5 for testSet1: pairs (a,b) with a + b = 5.
    These are: (1,4), (2,3), (3,2), (4,1) = 4 representations. -/
theorem convolution_testSet1_5 : additiveConvolution testSet1 5 = 4 := by
  native_decide

/-- Convolution at 2 for testSet1: pairs with a + b = 2.
    Only (1,1) = 1 representation. -/
theorem convolution_testSet1_2 : additiveConvolution testSet1 2 = 1 := by
  native_decide

/-- Convolution at 3 for testSet1: pairs with a + b = 3.
    (1,2), (2,1) = 2 representations. -/
theorem convolution_testSet1_3 : additiveConvolution testSet1 3 = 2 := by
  native_decide

/-- Convolution at 8 for testSet1: pairs with a + b = 8.
    (4,4) = 1 representation. -/
theorem convolution_testSet1_8 : additiveConvolution testSet1 8 = 1 := by
  native_decide

/-- Convolution at 9 for testSet1: no pairs sum to 9. -/
theorem convolution_testSet1_9 : additiveConvolution testSet1 9 = 0 := by
  native_decide

/-- The set {1, 2} -/
def testSet2 : Finset ℕ := {1, 2}

/-- Convolution at 2: (1,1) = 1 -/
theorem convolution_testSet2_2 : additiveConvolution testSet2 2 = 1 := by
  native_decide

/-- Convolution at 3: (1,2), (2,1) = 2 -/
theorem convolution_testSet2_3 : additiveConvolution testSet2 3 = 2 := by
  native_decide

/-- Convolution at 4: (2,2) = 1 -/
theorem convolution_testSet2_4 : additiveConvolution testSet2 4 = 1 := by
  native_decide

/-- Convolution at 5: 0 (no pairs sum to 5) -/
theorem convolution_testSet2_5 : additiveConvolution testSet2 5 = 0 := by
  native_decide

/-! ## More Test Sets -/

/-- The singleton set {1} -/
def testSet3 : Finset ℕ := {1}

/-- Convolution at 2: (1,1) = 1 -/
theorem convolution_testSet3_2 : additiveConvolution testSet3 2 = 1 := by
  native_decide

/-- Convolution at 3: no pairs sum to 3 -/
theorem convolution_testSet3_3 : additiveConvolution testSet3 3 = 0 := by
  native_decide

/-- The empty set -/
def testSet_empty : Finset ℕ := ∅

/-- Convolution at 0 is 0 for empty set -/
theorem convolution_empty_0 : additiveConvolution testSet_empty 0 = 0 := by
  native_decide

/-- Convolution at 1 is 0 for empty set -/
theorem convolution_empty_1 : additiveConvolution testSet_empty 1 = 0 := by
  native_decide

/-- Convolution at 5 is 0 for empty set -/
theorem convolution_empty_5 : additiveConvolution testSet_empty 5 = 0 := by
  native_decide

/-! ## Additional Computational Results for testSet1 -/

/-- For n = 0, convolution = 0 since 0 ∉ testSet1 -/
theorem convolution_testSet1_0 : additiveConvolution testSet1 0 = 0 := by
  native_decide

/-- For n = 1, convolution = 0 since we need a + b = 1 with a, b ∈ {1,2,3,4}. -/
theorem convolution_testSet1_1 : additiveConvolution testSet1 1 = 0 := by
  native_decide

/-- For n = 6, pairs with a + b = 6 from {1,2,3,4}: (2,4), (3,3), (4,2) = 3 -/
theorem convolution_testSet1_6 : additiveConvolution testSet1 6 = 3 := by
  native_decide

/-- For n = 7, pairs with a + b = 7 from {1,2,3,4}: (3,4), (4,3) = 2 -/
theorem convolution_testSet1_7 : additiveConvolution testSet1 7 = 2 := by
  native_decide

/-- Maximum convolution value for testSet1 is 4 (at n = 5) -/
theorem max_convolution_testSet1 :
    ∀ n ≤ 10, additiveConvolution testSet1 n ≤ 4 := by
  intro n hn
  interval_cases n <;> native_decide

/-! ## Growth Rate Lemmas -/

/-- The constant function does NOT tend to infinity. -/
theorem const_not_tends_to_infinity (c : ℝ) : ¬ TendsToInfinity (fun _ => c) := by
  intro h
  specialize h (c + 1)
  obtain ⟨N, hN⟩ := h
  specialize hN N (le_refl N)
  linarith

/-- The identity function (as real) tends to infinity. -/
theorem id_tends_to_infinity : TendsToInfinity (fun n => (n : ℝ)) := by
  intro M
  by_cases hM : M ≤ 0
  · use 0
    intro n _
    exact le_trans hM (Nat.cast_nonneg n)
  · use Nat.ceil (M + 1)
    intro n hn
    have h1 : M ≤ M + 1 := by linarith
    have h2 : (M + 1 : ℝ) ≤ Nat.ceil (M + 1) := Nat.le_ceil (M + 1)
    have h3 : (Nat.ceil (M + 1) : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith

/-- Convolution at 100 for testSet1 is 0 (100 > 8). -/
theorem convolution_testSet1_100 : additiveConvolution testSet1 100 = 0 := by
  native_decide

end ErdosProblem0040
