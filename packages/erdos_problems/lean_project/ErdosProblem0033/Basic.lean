/-
Erdős Problem 33: Additive Complements of Squares

Let A ⊂ N be such that every large integer can be written as n² + a for some a ∈ A and n ≥ 0.
What is the smallest possible value of limsup |A ∩ {1,...,N}| / N^{1/2}?
Is liminf |A ∩ {1,...,N}| / N^{1/2} > 1?

This is an OPEN PROBLEM in additive number theory.
The best-known lower bound for liminf is 4/π ≈ 1.273.
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-! ## Basic Definitions -/

/-- The set of perfect squares (including 0) -/
def squares : Set ℕ := {n | ∃ m, n = m^2}

/-- A set A is an additive complement of squares if every sufficiently large integer
    can be written as n² + a for some a ∈ A and n ≥ 0 -/
def IsAdditiveComplementOfSquares (A : Set ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ m, ∃ a ∈ A, n = m^2 + a

/-- The counting function: |A ∩ {1,...,N}| -/
def countUpTo (A : Set ℕ) (N : ℕ) : ℕ :=
  (Finset.filter (fun x => x ∈ A) (Finset.Icc 1 N)).card

/-- The upper density ratio |A ∩ {1,...,N}| / N^{1/2} -/
def densityRatio (A : Set ℕ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else (countUpTo A N : ℝ) / Real.sqrt N

/-! ## Basic Lemmas about Squares -/

@[simp]
lemma zero_in_squares : 0 ∈ squares := by
  simp only [squares]
  use 0
  ring

@[simp]
lemma one_in_squares : 1 ∈ squares := by
  simp only [squares]
  use 1
  ring

lemma squares_mem (n : ℕ) : n^2 ∈ squares := by
  simp only [squares]
  exact ⟨n, rfl⟩

/-! ## Computational Results for Small Cases -/

/-- Verify that a given set A covers all numbers from some N0 up to N_max -/
def coversUpTo (A : Finset ℕ) (N0 N_max : ℕ) : Prop :=
  ∀ n ∈ Finset.Icc N0 N_max, ∃ m a, m^2 ≤ N_max ∧ a ∈ A ∧ n = m^2 + a

/-- Example: A simple constructive complement for verification -/
def exampleComplement : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

/-- The trivial complement covers small numbers -/
lemma trivial_covers_up_to_20 : coversUpTo exampleComplement 0 20 := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have h : n ≤ 20 := hn.2
  -- Use m = 0, a = n (since a ≤ 10 when n ≤ 20, but we need a ∈ A)
  -- Actually for n ≤ 10, use m = 0, a = n
  -- For 11 ≤ n ≤ 20, we can use m = 1, a = n - 1 (if n - 1 ≤ 10)
  by_cases h10 : n ≤ 10
  . use 0, n
    constructor
    . native_decide
    constructor
    . simp only [exampleComplement, Finset.mem_insert, Finset.mem_Ico, Finset.mem_singleton]
      interval_cases n <;> simp
    . ring
  . use 1, n - 1
    constructor
    . native_decide
    constructor
    . have : n ≤ 20 := hn.2
      have : n - 1 ≤ 19 := by omega
      have : n - 1 ≤ 10 := by omega
      simp only [exampleComplement, Finset.mem_insert, Finset.mem_Ico, Finset.mem_singleton]
      interval_cases n <;> simp
    . have : n ≥ 11 := by omega
      omega

/-- Count elements of A up to N -/
def countElements (A : Finset ℕ) (N : ℕ) : ℕ :=
  (Finset.filter (fun x => x ≤ N) A).card

/-- The density ratio for a finite set A -/
def densityRatioFinset (A : Finset ℕ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else (countElements A N : ℝ) / Real.sqrt N

/-! ## Known Constants -/

/-- The golden ratio -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The constant 2 * φ^{5/2} ≈ 6.66 mentioned in van Doorn's construction -/
noncomputable def vanDoornConstant : ℝ := 2 * phi^(5/2 : ℝ)

/-- The constant 4/π ≈ 1.273, which is the best known lower bound for liminf -/
noncomputable def cillerueloConstant : ℝ := 4 / Real.pi

/-! ## Numerical Values -/

-- Verification of Cilleruelo constant bounds
lemma cillerueloConstant_gt_one : cillerueloConstant > 1 := by
  unfold cillerueloConstant
  have hpi : Real.pi < 3.2 := by norm_num
  have hpi' : Real.pi > 3 := Real.pi_gt_three
  field_simp
  linarith

lemma cillerueloConstant_lt_2 : cillerueloConstant < 2 := by
  unfold cillerueloConstant
  have hpi : Real.pi > 0 := Real.pi_pos
  field_simp
  linarith

/-! ## Statement of Main Open Problems -/

/-- The trivial set ℕ is always an additive complement of squares -/
lemma univ_is_complement : IsAdditiveComplementOfSquares Set.univ := by
  unfold IsAdditiveComplementOfSquares
  use 0
  intro n _
  use 0, n
  constructor
  . trivial
  . ring

/-- The empty set is NOT an additive complement -/
lemma empty_not_complement : ¬ IsAdditiveComplementOfSquares (∅ : Set ℕ) := by
  unfold IsAdditiveComplementOfSquares
  intro h
  obtain ⟨N, hN⟩ := h
  specialize hN (N + 1) (by omega)
  obtain ⟨m, a, ha, heq⟩ := hN
  simp only [Set.mem_empty_iff_false] at ha

/-- Basic property: if A is a complement, it must be nonempty -/
lemma complement_nonempty (A : Set ℕ) (h : IsAdditiveComplementOfSquares A) :
    A.Nonempty := by
  unfold IsAdditiveComplementOfSquares at h
  obtain ⟨N, hN⟩ := h
  specialize hN N (by omega)
  obtain ⟨m, a, ha, _⟩ := hN
  exact ⟨a, ha⟩

/-! ## Density Properties -/

/-- Density ratio is non-negative -/
lemma densityRatio_nonneg (A : Set ℕ) (N : ℕ) : densityRatio A N ≥ 0 := by
  unfold densityRatio
  split_ifs with h
  . norm_num
  . have : (countUpTo A N : ℝ) ≥ 0 := by
      unfold countUpTo
      simp only [Finset.card_nonneg, Nat.cast_nonneg]
    have hN : (N : ℝ) > 0 := by
      norm_cast
      omega
    positivity

/-- Density ratio of empty set is 0 -/
lemma densityRatio_empty (N : ℕ) : densityRatio ∅ N = 0 := by
  unfold densityRatio countUpTo
  simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
  split_ifs with h
  . rfl
  . field_simp

/-- Density ratio of univ is sqrt(N) for N > 0 -/
lemma densityRatio_univ (N : ℕ) (hN : N > 0) : densityRatio Set.univ N = Real.sqrt N := by
  unfold densityRatio countUpTo
  simp only [Finset.filter_true_of_mem, Finset.card_Icc, Nat.succ_sub_one, ne_eq,
    Finset.mem_univ, ite_false]
  have : N ≥ 1 := hN
  field_simp [Real.sqrt_mul_self]

/-! ## Summary of the Problem Status -/

/-- Summary theorem collecting basic facts -/
theorem erdos33_summary :
    -- The Cilleruelo constant is between 1 and 2
    (cillerueloConstant > 1 ∧ cillerueloConstant < 2) ∧
    -- The universe is a complement
    IsAdditiveComplementOfSquares Set.univ ∧
    -- The empty set is not a complement
    ¬ IsAdditiveComplementOfSquares (∅ : Set ℕ) ∧
    -- Density ratio is non-negative
    (∀ (A : Set ℕ) (N : ℕ), densityRatio A N ≥ 0) := by
  refine ⟨⟨cillerueloConstant_gt_one, cillerueloConstant_lt_2⟩, univ_is_complement,
          empty_not_complement, densityRatio_nonneg⟩

/--
Summary of Erdős Problem 33:

1. DEFINITION: A set A is an additive complement of squares if every sufficiently large
   integer can be written as n² + a for some n ≥ 0 and a ∈ A.

2. OPEN PROBLEM 1: What is the smallest possible value of limsup_{N→∞} |A ∩ [1,N]| / √N?

3. OPEN PROBLEM 2: Is liminf_{N→∞} |A ∩ [1,N]| / √N > 1?

4. KNOWN RESULTS:
   - liminf ≥ 4/π ≈ 1.273 (Cilleruelo 1993, Habsieger 1995, Balasubramanian-Ramana 2001)
   - There exists A with limsup < 2φ^(5/2) ≈ 6.66 (van Doorn)

5. The problem remains open with active research in additive number theory.
-/
