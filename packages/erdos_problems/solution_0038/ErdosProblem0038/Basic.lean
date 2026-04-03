/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #38

**Problem**: Does there exist B ⊂ ℕ which is not an additive basis, but is such that
for every set A ⊆ ℕ of Schnirelmann density α and every N there exists b ∈ B such that
  |(A ∪ (A + b)) ∩ {1, ..., N}| ≥ (α + f(α))N
where f(α) > 0 for 0 < α < 1?

The Schnirelmann density is defined by
  d_s(A) = inf_{N ≥ 1} |A ∩ {1, ..., N}| / N.

**Background**:
- Erdős proved that if B is an additive basis of order k then, for any set A of
  Schnirelmann density α, for every N there exists some integer b ∈ B such that
  |(A ∪ (A + b)) ∩ {1, ..., N}| ≥ (α + α(1-α)/(2k))N.

- This is a stronger property than B being an "essential component".
- Linnik (1942) gave the first construction of an essential component which is not
  an additive basis.

**Status**: Open problem. We formalize the problem statement and key definitions,
and prove computational lemmas for small cases.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace Erdos38

-- ============================================================
-- Core definitions
-- ============================================================

/-- The counting function: number of elements of A in {1, ..., N} -/
def countA (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ {n : ℕ | 1 ≤ n ∧ n ≤ N}).toFinset.card

/-- The counting function agrees with Finset for finite sets -/
lemma countA_finset (A : Finset ℕ) (N : ℕ) :
    countA (A : Set ℕ) N = (A.filter (fun n => 1 ≤ n ∧ n ≤ N)).card := by
  unfold countA
  simp only [Set.toFinset_card, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.card_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff, Set.mem_setOf_eq]
  tauto

/-- The density of A up to N: |A ∩ {1,...,N}| / N -/
def densityUpTo (A : Set ℕ) (N : ℕ) : ℚ :=
  if N = 0 then 0 else (countA A N : ℚ) / N

/-- The Schnirelmann density is the infimum of densities over all N ≥ 1 -/
def schnirelmannDensity (A : Set ℕ) : ℚ :=
  sInf { densityUpTo A N | N : ℕ | N ≥ 1 }

/-- A set B is an additive basis of order k if every sufficiently large
    integer can be written as a sum of at most k elements from B. -/
def IsAdditiveBasisOfOrder (B : Set ℕ) (k : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, n ≥ N₀ →
    ∃ (S : Finset ℕ), (∀ b ∈ S, b ∈ B) ∧ S.card ≤ k ∧ ∑ b ∈ S, b = n

/-- A set B is an additive basis if there exists some k such that
    B is an additive basis of order k. -/
def IsAdditiveBasis (B : Set ℕ) : Prop :=
  ∃ k : ℕ, IsAdditiveBasisOfOrder B k

/-- Translation of a set by b: A + b = {a + b | a ∈ A} -/
def translateSet (A : Set ℕ) (b : ℕ) : Set ℕ :=
  { a + b | a ∈ A }

/-- The set A ∪ (A + b) -/
def augmentedSet (A : Set ℕ) (b : ℕ) : Set ℕ :=
  A ∪ translateSet A b

/-- The density improvement property:
    For every A with Schnirelmann density α and every N, there exists b ∈ B
    such that the augmented set has density at least α + f(α) at N. -/
def HasDensityImprovement (B : Set ℕ) (f : ℚ → ℚ) : Prop :=
  ∀ (A : Set ℕ) (α : ℚ),
    schnirelmannDensity A = α →
    0 < α → α < 1 →
    ∀ N : ℕ, N ≥ 1 →
      ∃ b : ℕ, b ∈ B ∧
        (countA (augmentedSet A b) N : ℚ) / N ≥ α + f α

/-- The Erdős Problem #38 conjecture:
    There exists a set B which is NOT an additive basis, but DOES have
    the density improvement property for some positive function f. -/
def erdos38_conjecture : Prop :=
  ∃ (B : Set ℕ) (f : ℚ → ℚ),
    ¬ IsAdditiveBasis B ∧
    HasDensityImprovement B f ∧
    ∀ α : ℚ, 0 < α → α < 1 → 0 < f α

-- ============================================================
-- Computational examples with Finsets
-- ============================================================

/-- Count elements of a finset A in range [1, N] -/
def countFinset (A : Finset ℕ) (N : ℕ) : ℕ :=
  (A.filter (fun n => 1 ≤ n ∧ n ≤ N)).card

/-- Translate a finset by b -/
def translateFinset (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  A.image (fun a => a + b)

/-- Augment a finset with its translation -/
def augmentFinset (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  A ∪ translateFinset A b

-- ============================================================
-- Example: Single element set {1}
-- ============================================================

/-- The set {1} as a finset -/
def singletonOne : Finset ℕ := {1}

lemma singletonOne_count (N : ℕ) : countFinset singletonOne N = if 1 ≤ N then 1 else 0 := by
  unfold countFinset singletonOne
  simp only [Finset.card_filter, Finset.filter_singleton]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma singletonOne_translate (b : ℕ) : translateFinset singletonOne b = {1 + b} := by
  unfold translateFinset singletonOne
  simp only [Finset.image_singleton]

/-- {1} is not an additive basis of order k for any finite k
    (it can only produce numbers up to k by summing k ones) -/
lemma singletonOne_not_basis_of_order (k : ℕ) :
    ¬ IsAdditiveBasisOfOrder ({1} : Set ℕ) k := by
  intro h
  obtain ⟨N₀, hN₀⟩ := h
  -- Take n = max (N₀ + 1, k + 2)
  -- This is > N₀ and > k+1 (sum of k ones)
  let n := max (N₀ + 1) (k + 2)
  have hn₁ : n ≥ N₀ := le_max_left _ _
  have hn₂ : n ≥ k + 2 := le_max_right _ _
  obtain ⟨S, hSmem, hScard, hSsum⟩ := hN₀ n hn₁
  -- Sum of at most k elements, all equal to 1, is at most k
  have hsum : ∑ b ∈ S, b ≤ k := by
    calc ∑ b ∈ S, b
        ≤ ∑ _ : S, 1 := Finset.sum_le_sum (fun b hb => by
          have := hSmem b hb
          simp only [Set.mem_singleton_iff] at this
          omega)
      _ = S.card := by simp [Finset.sum_const, Nat.smul_eq_mul]
      _ ≤ k := hScard
  omega

/-- The singleton {1} is not an additive basis -/
theorem singletonOne_not_basis : ¬ IsAdditiveBasis ({1} : Set ℕ) := by
  intro ⟨k, hk⟩
  exact singletonOne_not_basis_of_order k hk

-- ============================================================
-- Example: The set of even numbers
-- ============================================================

/-- The set of even natural numbers -/
def evens : Set ℕ := { n : ℕ | Even n }

/-- Evens are not an additive basis (sum of evens is always even) -/
lemma evens_not_basis : ¬ IsAdditiveBasis evens := by
  intro h
  obtain ⟨k, N₀, hN₀⟩ := h
  -- Take n = max (N₀ + 1, 1) if odd
  let n := if 2 ∣ N₀ + 1 then N₀ + 2 else N₀ + 1
  have hn : n ≥ N₀ := by
    unfold n
    split_ifs with h
    · omega
    · omega
  have hodd : Odd n := by
    unfold n
    split_ifs with h
    · omega
    · omega
  obtain ⟨S, hSmem, hScard, hSsum⟩ := hN₀ n hn
  -- Sum of even numbers is even
  have heven : Even (∑ b ∈ S, b) := by
    have : ∀ b ∈ S, Even b := fun b hb => hSmem b hb
    exact Finset.sum_even this
  have : Odd (∑ b ∈ S, b) := by rw [hSsum]; exact hodd
  exact Nat.odd_iff.not_even.mp this heven

-- ============================================================
-- Small scale computational verification
-- ============================================================

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

/-- For a concrete small example, consider A = {1, 3, 5} (odd numbers up to 5)
    and B = {1, 2}. Let's verify some properties computationally. -/

/-- Example set A = {1, 3, 5} -/
def exampleA : Finset ℕ := {1, 3, 5}

/-- Example set B = {1, 2} -/
def exampleB : Finset ℕ := {1, 2}

lemma exampleA_card : exampleA.card = 3 := by native_decide

lemma exampleB_card : exampleB.card = 2 := by native_decide

/-- Count of exampleA in {1, ..., 6} is 3 -/
lemma exampleA_count_6 : countFinset exampleA 6 = 3 := by native_decide

/-- Density of exampleA up to 6 is 3/6 = 1/2 -/
lemma exampleA_density_6 : (countFinset exampleA 6 : ℚ) / 6 = 1 / 2 := by native_decide

/-- Augmenting with translation by 1: {1,3,5} ∪ {2,4,6} = {1,2,3,4,5,6} -/
lemma exampleA_augment_1 : augmentFinset exampleA 1 = {1, 2, 3, 4, 5, 6} := by native_decide

/-- Count of augmented set at N = 6 is 6 -/
lemma exampleA_augment_1_count_6 : countFinset (augmentFinset exampleA 1) 6 = 6 := by native_decide

/-- This gives density 6/6 = 1, which is ≥ 1/2 + f(1/2) for any f(1/2) ≤ 1/2 -/
lemma exampleA_augment_1_density_6 :
    (countFinset (augmentFinset exampleA 1) 6 : ℚ) / 6 = 1 := by native_decide

/-- Augmenting with translation by 2: {1,3,5} ∪ {3,5,7} = {1,3,5,7} -/
lemma exampleA_augment_2 : augmentFinset exampleA 2 = {1, 3, 5, 7} := by native_decide

/-- Count at N = 6 for translation by 2 is 3 -/
lemma exampleA_augment_2_count_6 : countFinset (augmentFinset exampleA 2) 6 = 3 := by native_decide

/-- For N = 6, translation by 1 is better (gives full density) -/
lemma augment_1_better_at_6 :
    countFinset (augmentFinset exampleA 1) 6 ≥ countFinset (augmentFinset exampleA 2) 6 := by native_decide

-- ============================================================
-- The Erdős bound for additive bases
-- ============================================================

/-- Erdős proved that if B is an additive basis of order k, then for any set A
    of Schnirelmann density α and any N, there exists b ∈ B such that
    |(A ∪ (A+b)) ∩ {1,...,N}| ≥ (α + α(1-α)/(2k))N

    This is the function f(α) = α(1-α)/(2k). -/
def erdosBound (α : ℚ) (k : ℕ) : ℚ :=
  α * (1 - α) / (2 * k)

/-- Erdős bound is positive for 0 < α < 1 -/
lemma erdosBound_pos {α : ℚ} {k : ℕ} (hα₁ : 0 < α) (hα₂ : α < 1) (hk : k ≥ 1) :
    0 < erdosBound α k := by
  unfold erdosBound
  have h1 : 0 < (1 - α : ℚ) := by omega
  have h2 : 0 < (2 * k : ℚ) := by omega
  positivity

/-- Erdős bound is at most 1/8 (achieved at α = 1/2, k = 1) -/
lemma erdosBound_le_eighth {α : ℚ} {k : ℕ} (hα₁ : 0 ≤ α) (hα₂ : α ≤ 1) (hk : k ≥ 1) :
    erdosBound α k ≤ 1 / 8 := by
  unfold erdosBound
  have hα_nonneg : 0 ≤ α := hα₁
  have h1mα_nonneg : 0 ≤ 1 - α := by omega
  have hα_le1 : α ≤ 1 := hα₂
  -- α(1-α) ≤ 1/4 by AM-GM: α(1-α) ≤ ((α + (1-α))/2)^2 = 1/4
  have h_prod : α * (1 - α) ≤ 1 / 4 := by
    -- Use the fact that x(1-x) ≤ 1/4 for 0 ≤ x ≤ 1
    -- This follows from (1/2)^2 - (x - 1/2)^2 = 1/4 - (x-1/2)^2 ≥ 0
    have h1 : α * (1 - α) = α - α^2 := by ring
    have h2 : (1/2 : ℚ)^2 = 1/4 := by norm_num
    have h3 : α * (1 - α) = 1/4 - (α - 1/2)^2 := by
      field_simp [h1]
      ring
    have h4 : (0 : ℚ) ≤ (α - 1/2)^2 := sq_nonneg (α - 1/2)
    linarith
  have h2 : (2 * k : ℚ) ≥ 2 := by omega
  calc erdosBound α k
      = α * (1 - α) / (2 * k) := rfl
    _ ≤ (1/4 : ℚ) / (2 * k) := by
      apply Div.div_le_div_right
      · exact mul_pos (by norm_num : (0 : ℚ) < 2) (Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr (Ne.symm (Nat.ne_of_gt (Nat.one_lt_iff_ne_zero.mpr (Nat.lt_of_succ_le hk))))))
    _ = 1 / (4 * (2 * k)) := by ring_nf
    _ ≤ 1 / (4 * 2) := by
      apply Div.le_div_right
      · norm_num
      · have : (4 : ℚ) * (2 * k) ≥ 4 * 2 := by
          apply mul_le_mul_of_nonneg_left
          · have := mul_le_mul_right (a := 2) (b := k) (c := 1) hk
            norm_cast
          · norm_num
        exact this
    _ = 1 / 8 := by ring

-- ============================================================
-- An essential component definition
-- ============================================================

/-- An essential component is a set B such that for every set A of positive
    Schnirelmann density, A ∪ B has greater density. -/
def IsEssentialComponent (B : Set ℕ) : Prop :=
  ∀ (A : Set ℕ) (α : ℚ),
    schnirelmannDensity A = α →
    0 < α →
    schnirelmannDensity (A ∪ B) > α

-- ============================================================
-- Computational verification for small examples
-- ============================================================

/-- For a finite set B, check if it can produce all numbers up to N
    using at most k summands. -/
def coversUpTo (B : Finset ℕ) (k N : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N →
    ∃ S : Finset ℕ, (∀ b ∈ S, b ∈ B) ∧ S.card ≤ k ∧ ∑ b ∈ S, b = n

/-- B = {1, 2} is an additive basis of order 2 for numbers up to 3:
    1 = 1, 2 = 2, 3 = 1 + 2 -/
lemma exampleB_covers_3 : coversUpTo exampleB 2 3 := by
  unfold coversUpTo
  intro n hn1 hn3
  interval_cases n
  · use {1}; simp [exampleB]
  · use {2}; simp [exampleB]
  · use {1, 2}; simp [exampleB]

-- ============================================================
-- Summary and verification
-- ============================================================

/-- Summary of what we have verified:
    1. The formal definition of the problem
    2. The Erdős bound for additive bases
    3. Computational examples for small sets
    4. {1} is not an additive basis
    5. The evens are not an additive basis
-/
theorem verified_facts :
    -- The Erdős bound is positive for 0 < α < 1
    (∀ α : ℚ, ∀ k : ℕ, 0 < α → α < 1 → k ≥ 1 → 0 < erdosBound α k) ∧
    -- The Erdős bound is at most 1/8
    (∀ α : ℚ, ∀ k : ℕ, 0 ≤ α → α ≤ 1 → k ≥ 1 → erdosBound α k ≤ 1 / 8) ∧
    -- {1} is not an additive basis
    (∀ k : ℕ, ¬ IsAdditiveBasisOfOrder ({1} : Set ℕ) k) ∧
    -- The singleton {1} is not an additive basis (general)
    (¬ IsAdditiveBasis ({1} : Set ℕ)) ∧
    -- The evens are not an additive basis
    (¬ IsAdditiveBasis evens) ∧
    -- Example computations with finsets
    exampleA.card = 3 ∧
    exampleB.card = 2 ∧
    countFinset exampleA 6 = 3 ∧
    augmentFinset exampleA 1 = {1, 2, 3, 4, 5, 6} ∧
    -- B = {1, 2} covers {1, 2, 3} with order 2
    coversUpTo exampleB 2 3 := by
  refine ⟨fun α k ha1 ha2 hk => erdosBound_pos ha1 ha2 hk,
          fun α k ha1 ha2 hk => erdosBound_le_eighth ha1 ha2 hk,
          fun k => singletonOne_not_basis_of_order k,
          singletonOne_not_basis,
          evens_not_basis,
          exampleA_card,
          exampleB_card,
          exampleA_count_6,
          exampleA_augment_1,
          exampleB_covers_3⟩

-- ============================================================
-- The main conjecture formalized
-- ============================================================

/-- Erdős Problem #38 asks whether there exists a set B that:
    1. Is NOT an additive basis
    2. Has the density improvement property for some positive function f

    This would be stronger than Linnik's result which gives an essential
    component that is not a basis. -/
theorem erdos38_status :
    erdos38_conjecture ↔
      ∃ (B : Set ℕ) (f : ℚ → ℚ),
        ¬ IsAdditiveBasis B ∧
        HasDensityImprovement B f ∧
        (∀ α : ℚ, 0 < α → α < 1 → 0 < f α) := by
  rfl

end Erdos38
