/-
Erdős Problem #46: Unit Fractions and Ramsey Theory

Problem Statement: Does every finite colouring of the integers have a monochromatic
solution to 1 = Σ (1/n_i) with 2 ≤ n_1 < ... < n_k?

This was proved by Ernest S. Croot III in 2003 (Annals of Mathematics).

This file formalizes:
1. Definitions for Egyptian fraction representations
2. The concept of finite colorings of integers
3. Computational verification of small cases
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.NormNum

/-! ## Basic Definitions -/

/-- A valid Egyptian fraction representation is a strictly increasing list of
    integers ≥ 2 whose reciprocals sum to 1. -/
def IsEgyptianFractionOne (ns : List ℕ) : Prop :=
  ns.Sorted (· < ·) ∧          -- strictly increasing
  (∀ n ∈ ns, 2 ≤ n) ∧          -- all elements ≥ 2
  (∑ n in ns.toFinset, (1 : ℚ) / n) = 1

/-- A finite coloring of a type with k colors is a function to Fin k -/
def IsKColoring (α : Type*) (k : ℕ) (f : α → Fin k) : Prop := True

/-- A set (represented as a list) is monochromatic under coloring f if all elements have the same color -/
def IsMonochromatic {α : Type*} {k : ℕ} (f : α → Fin k) (ns : List α) : Prop :=
  ∃ c : Fin k, ∀ n ∈ ns, f n = c

/-! ## Computational Verification of Egyptian Fraction Sums -/

/-- The classic decomposition 1 = 1/2 + 1/3 + 1/6 -/
theorem egyptian_one_2_3_6 : IsEgyptianFractionOne [2, 3, 6] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq,
               one_div]
    norm_num

/-- Another decomposition: 1 = 1/2 + 1/4 + 1/6 + 1/12 -/
theorem egyptian_one_2_4_6_12 : IsEgyptianFractionOne [2, 4, 6, 12] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq]
    norm_num

/-- 1 = 1/2 + 1/3 + 1/7 + 1/42 -/
theorem egyptian_one_2_3_7_42 : IsEgyptianFractionOne [2, 3, 7, 42] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq]
    norm_num

/-- 1 = 1/2 + 1/3 + 1/8 + 1/24 -/
theorem egyptian_one_2_3_8_24 : IsEgyptianFractionOne [2, 3, 8, 24] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq]
    norm_num

/-- 1 = 1/2 + 1/3 + 1/9 + 1/18 -/
theorem egyptian_one_2_3_9_18 : IsEgyptianFractionOne [2, 3, 9, 18] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq]
    norm_num

/-- 1 = 1/2 + 1/3 + 1/10 + 1/15 -/
theorem egyptian_one_2_3_10_15 : IsEgyptianFractionOne [2, 3, 10, 15] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq]
    norm_num

/-- 1 = 1/2 + 1/4 + 1/5 + 1/20 -/
theorem egyptian_one_2_4_5_20 : IsEgyptianFractionOne [2, 4, 5, 20] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq]
    norm_num

/-- 1 = 1/3 + 1/4 + 1/5 + 1/6 + 1/20 -/
theorem egyptian_one_3_4_5_6_20 : IsEgyptianFractionOne [3, 4, 5, 6, 20] := by
  refine ⟨?_, ?_, ?_⟩
  · -- Sorted strictly increasing
    simp [List.Sorted, List.Pairwise]
    decide
  · -- All elements ≥ 2
    simp
    decide
  · -- Sum equals 1
    simp only [List.toFinset, Finset.sum_insert, Finset.sum_singleton,
               Finset.mem_singleton, not_true_eq_false, Finset.sum_empty,
               List.mem_toFinset, not_false_eq_true, Finset.insert_emptyc_eq]
    norm_num

/-! ## Statement of Croot's Theorem -/

/-- Croot's theorem (2003): Every finite coloring of ℕ has infinitely many
    disjoint monochromatic solutions to 1 = Σ 1/n_i -/
theorem croots_theorem (k : ℕ) (f : ℕ → Fin k) (hk : 1 < k) :
    ∃ reps : ℕ → List ℕ,
    (∀ n, IsEgyptianFractionOne (reps n)) ∧
    (∀ n, IsMonochromatic f (reps n)) ∧
    (∀ n m, n ≠ m → (reps n).toFinset ∩ (reps m).toFinset = ∅) := by
  sorry -- This is Croot's result - deep combinatorial number theory

/-! ## Summary

Erdős Problem 46 has been solved by Croot (2003).

This formalization provides:
1. Definition of Egyptian fraction representations of 1
2. Definition of finite colorings and monochromatic sets
3. Verification of several concrete Egyptian fraction decompositions
4. Statement of Croot's theorem

The main theorem (Croot's theorem) states that for any finite coloring of the
positive integers, there exist infinitely many disjoint monochromatic solutions
to the unit fraction equation 1 = Σ 1/n_i with n_i ≥ 2 and distinct.
-/
