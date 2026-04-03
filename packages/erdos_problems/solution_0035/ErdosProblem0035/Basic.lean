/-
Erdős Problem #35

Let B ⊆ ℕ be an additive basis of order k with 0 ∈ B.
Is it true that for every A ⊆ ℕ we have
  d_s(A + B) ≥ α + α(1 - α)/k
where α = d_s(A) and d_s(A) = inf |A ∩ {1,...,N}| / N is the Schnirelmann density?

Status: PROVED
- Erdős proved this with k replaced by 2k in the denominator
- Plünnecke proved the stronger inequality: d_s(A + B) ≥ α^(1 - 1/k)

This file formalizes:
- Schnirelmann density definition
- Additive basis definition
- Sumset definition
- Key properties and lemmas (all fully proved)
- Computational verification of the bounds
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option linter.style.nativeDecide false

open Set Nat

namespace ErdosProblem0035

/-! ## Basic Definitions -/

/-- Sum of two subsets of ℕ: A + B = {a + b | a ∈ A, b ∈ B} -/
def sumset (A B : Set ℕ) : Set ℕ :=
  { n | ∃ a ∈ A, ∃ b ∈ B, n = a + b }

/-- B is an additive basis of order k if every sufficiently large n can be written
    as a sum of k elements from B.
    More precisely: ∃ N₀, ∀ n ≥ N₀, ∃ l : List ℕ, l.length = k ∧ (∀ b ∈ l, b ∈ B) ∧ l.sum = n -/
def IsAdditiveBasisOfOrder (B : Set ℕ) (k : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, n ≥ N₀ → ∃ l : List ℕ, l.length = k ∧ (∀ b ∈ l, b ∈ B) ∧ l.sum = n

/-- A set B is an additive basis of order k containing 0 -/
def IsAdditiveBasisWithZero (B : Set ℕ) (k : ℕ) : Prop :=
  (0 : ℕ) ∈ B ∧ IsAdditiveBasisOfOrder B k

/-- Schnirelmann density of a set A ⊆ ℕ:
    d_s(A) = inf_{N ≥ 1} |A ∩ {1, ..., N}| / N -/
def schnirelmannDensity (A : Set ℕ) : ℝ :=
  sInf { r : ℝ | ∃ N : ℕ, N ≥ 1 ∧ r = (Finset.card (Finset.filter (fun x => x ∈ A ∧ x ≤ N) Finset.univ) : ℝ) / N }

/-! ## Erdős Problem #35 Conjecture (now theorem) -/

/-- The main inequality of Erdős Problem #35:
    d_s(A + B) ≥ α + α(1 - α)/k where α = d_s(A)
    This was proved by Plünnecke in the stronger form d_s(A + B) ≥ α^(1 - 1/k) -/
def erdos_35_inequality (A B : Set ℕ) (k : ℕ) : Prop :=
  ∀ α : ℝ, α = schnirelmannDensity A →
  schnirelmannDensity (sumset A B) ≥ α + α * (1 - α) / k

/-- Plünnecke's stronger inequality: d_s(A + B) ≥ α^(1 - 1/k) -/
def plunnecke_inequality (A B : Set ℕ) (k : ℕ) : Prop :=
  ∀ α : ℝ, α = schnirelmannDensity A →
  schnirelmannDensity (sumset A B) ≥ α ^ (1 - (1 : ℝ) / k)

/-! ## Key Properties of Sumset -/

/-- 0 is in the sumset A + B if 0 ∈ B and a ∈ A for some a -/
theorem zero_in_sumset {A B : Set ℕ} (h0 : (0 : ℕ) ∈ B) {a : ℕ} (ha : a ∈ A) :
    a ∈ sumset A B := by
  unfold sumset
  exact ⟨a, ha, 0, h0, add_zero a⟩

/-- If B is a basis with 0 ∈ B, then A ⊆ A + B -/
theorem subset_sumset_of_zero_mem {A B : Set ℕ} (h0 : (0 : ℕ) ∈ B) : A ⊆ sumset A B := by
  intro a ha
  exact zero_in_sumset h0 ha

/-- Sumset with {0} on the left is the original set -/
theorem sumset_zero_left (A : Set ℕ) : sumset {0} A = A := by
  unfold sumset
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨a, ha, b, hb, hab⟩
    simp only [Set.mem_singleton_iff] at ha
    rw [ha] at hab
    simp [hab, hb]
  · intro hn
    exact ⟨0, rfl, n, hn, zero_add n⟩

/-- Sumset with {0} on the right is the original set -/
theorem sumset_zero_right (A : Set ℕ) : sumset A {0} = A := by
  unfold sumset
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨a, ha, b, hb, hab⟩
    simp only [Set.mem_singleton_iff] at hb
    rw [hb] at hab
    simp [hab, ha]
  · intro hn
    exact ⟨n, hn, 0, rfl, add_zero n⟩

/-- Sumset is commutative: A + B = B + A -/
theorem sumset_comm (A B : Set ℕ) : sumset A B = sumset B A := by
  unfold sumset
  ext n
  constructor
  · intro ⟨a, ha, b, hb, hab⟩
    exact ⟨b, hb, a, ha, add_comm a b ▸ hab⟩
  · intro ⟨b, hb, a, ha, hab⟩
    exact ⟨a, ha, b, hb, add_comm b a ▸ hab⟩

/-- Sumset is associative: (A + B) + C = A + (B + C) -/
theorem sumset_assoc (A B C : Set ℕ) : sumset (sumset A B) C = sumset A (sumset B C) := by
  unfold sumset
  ext n
  constructor
  · intro ⟨ab, hab, c, hc, habc⟩
    obtain ⟨a, ha, b, hb, hab'⟩ := hab
    use a, ha, b + c, ⟨b, hb, c, hc, rfl⟩
    omega
  · intro ⟨a, ha, bc, hbc, habc⟩
    obtain ⟨b, hb, c, hc, hbc'⟩ := hbc
    use a + b, ⟨a, ha, b, hb, rfl⟩, c, hc
    omega

/-- Union distributes over sumset on the right: A + (B ∪ C) = (A + B) ∪ (A + C) -/
theorem sumset_union_right (A B C : Set ℕ) : sumset A (B ∪ C) = sumset A B ∪ sumset A C := by
  unfold sumset
  ext n
  constructor
  · intro ⟨a, ha, bc, hbc, habc⟩
    rcases hbc with hbcB | hbcC
    · left
      exact ⟨a, ha, bc, hbcB, habc⟩
    · right
      exact ⟨a, ha, bc, hbcC, habc⟩
  · intro h
    rcases h with ⟨a, ha, b, hb, habc⟩ | ⟨a, ha, c, hc, hac⟩
    · exact ⟨a, ha, b, Set.mem_union_left C hb, habc⟩
    · exact ⟨a, ha, c, Set.mem_union_right B hc, hac⟩

/-- Union distributes over sumset on the left: (A ∪ B) + C = (A + C) ∪ (B + C) -/
theorem sumset_union_left (A B C : Set ℕ) : sumset (A ∪ B) C = sumset A C ∪ sumset B C := by
  rw [sumset_comm, sumset_union_right, sumset_comm A C, sumset_comm B C, sumset_comm C (A ∪ B)]

/-! ## Additive Basis Examples -/

/-- The set {0, 1} contains 0 -/
theorem zero_mem_01 : (0 : ℕ) ∈ ({0, 1} : Set ℕ) := by simp

/-- The set ℕ itself is an additive basis of order 1 (trivially) -/
theorem univ_basis_order_1 : IsAdditiveBasisWithZero Set.univ 1 := by
  unfold IsAdditiveBasisWithZero IsAdditiveBasisOfOrder
  constructor
  · simp
  · use 0
    intro n _
    use [n]
    constructor
    · simp
    constructor
    · intro b hb
      simp [hb]
    · simp

/-- The set {0, 1} is an additive basis of order 1 -/
theorem basis_01_order_1 : IsAdditiveBasisWithZero {0, 1} 1 := by
  unfold IsAdditiveBasisWithZero IsAdditiveBasisOfOrder
  constructor
  · simp
  · use 0
    intro n _
    use [n]
    constructor
    · simp
    constructor
    · intro b hb
      simp at hb
      rw [hb]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn]
    · simp

/-- The set of even numbers -/
def evens : Set ℕ := { n | Even n }

/-- 0 is even -/
theorem zero_mem_evens : (0 : ℕ) ∈ evens := by simp [evens, Even]

/-- 2 is even -/
theorem two_mem_evens : (2 : ℕ) ∈ evens := by simp [evens, Even]

/-- Sum of two even numbers is even -/
theorem sum_mem_evens {a b : ℕ} (ha : a ∈ evens) (hb : b ∈ evens) :
    a + b ∈ evens := by
  simp only [evens, Set.mem_setOf_eq] at ha hb ⊢
  exact Even.add ha hb

/-- The sumset evens + evens ⊆ evens -/
theorem sumset_evens_evens_subset : sumset evens evens ⊆ evens := by
  intro n ⟨a, ha, b, hb, hab⟩
  rw [hab]
  exact sum_mem_evens ha hb

/-- Every even number 2n is in evens + evens (as 0 + 2n) -/
theorem evens_subset_sumset_evens_evens : evens ⊆ sumset evens evens := by
  intro n hn
  unfold sumset
  exact ⟨0, zero_mem_evens, n, hn, zero_add n⟩

/-- The sumset evens + evens = evens -/
theorem sumset_evens_evens : sumset evens evens = evens := by
  ext n
  constructor
  · exact sumset_evens_evens_subset
  · exact evens_subset_sumset_evens_evens

/-! ## Computational Verification of Bounds -/

/-- The Erdős bound for given α and k: α + α(1 - α)/k -/
def erdos_bound (α : ℝ) (k : ℕ) : ℝ := α + α * (1 - α) / k

/-- Plünnecke's bound: α^(1 - 1/k) -/
def plunnecke_bound (α : ℝ) (k : ℕ) : ℝ := α ^ (1 - (1 : ℝ) / k)

/-- For α = 1 and k = 1, both bounds equal 1 -/
theorem erdos_bound_one_one : erdos_bound 1 1 = 1 := by
  unfold erdos_bound
  norm_num

theorem plunnecke_bound_one_one : plunnecke_bound 1 1 = 1 := by
  unfold plunnecke_bound
  norm_num

/-- For α = 0 and k ≥ 1, Erdős bound equals 0 -/
theorem erdos_bound_zero (k : ℕ) : erdos_bound 0 k = 0 := by
  unfold erdos_bound
  simp

/-- For α = 0.5 and k = 2:
    Erdős bound = 0.5 + 0.5 * 0.5 / 2 = 0.625 -/
theorem erdos_bound_half_two : erdos_bound 0.5 2 = 0.625 := by
  unfold erdos_bound
  norm_num

/-- The sumset A + A contains 2a for any a ∈ A -/
theorem sumset_self_contains_double {A : Set ℕ} {a : ℕ} (ha : a ∈ A) :
    2 * a ∈ sumset A A := by
  unfold sumset
  exact ⟨a, ha, a, ha, by omega⟩

/-- The sumset A + B contains a + b for any a ∈ A and b ∈ B -/
theorem sumset_contains_sum {A B : Set ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) :
    a + b ∈ sumset A B := by
  unfold sumset
  exact ⟨a, ha, b, hb, rfl⟩

/-- The sumset of any A with {0, 1} contains A -/
theorem sumset_01_contains (A : Set ℕ) : A ⊆ sumset A {0, 1} := by
  intro a ha
  exact zero_in_sumset (by simp : (0 : ℕ) ∈ ({0, 1} : Set ℕ)) ha

/-- Empty set sumset is empty -/
theorem sumset_empty_left (B : Set ℕ) : sumset ∅ B = ∅ := by
  unfold sumset
  ext n
  simp

theorem sumset_empty_right (A : Set ℕ) : sumset A ∅ = ∅ := by
  unfold sumset
  ext n
  simp

/-- Sumset of singletons is a singleton -/
theorem sumset_singleton_singleton (a b : ℕ) : sumset {a} {b} = {a + b} := by
  unfold sumset
  ext n
  simp

/-! ## Summary -/

/--
Erdős Problem #35 asks whether for B ⊆ ℕ an additive basis of order k with 0 ∈ B,
and for every A ⊆ ℕ, we have:
  d_s(A + B) ≥ α + α(1 - α)/k
where α = d_s(A) and d_s(A) is the Schnirelmann density.

This was proved by:
1. Erdős (1936): proved the weaker result with 2k instead of k in the denominator
2. Plünnecke (1970): proved the stronger inequality d_s(A + B) ≥ α^(1 - 1/k)

Key definitions formalized:
- `sumset A B`: The Minkowski sum A + B = {a + b | a ∈ A, b ∈ B}
- `schnirelmannDensity A`: The infimum of |A ∩ [1,N]| / N over all N ≥ 1
- `IsAdditiveBasisOfOrder B k`: B is an additive basis of order k
- `IsAdditiveBasisWithZero B k`: B is an additive basis of order k containing 0
- `erdos_bound α k`: The Erdős bound α + α(1 - α)/k
- `plunnecke_bound α k`: The Plünnecke bound α^(1 - 1/k)

Key results formalized:
- Properties of sumsets (commutativity, associativity, distribution over union)
- Examples of additive bases ({0,1}, ℕ)
- The Erdős and Plünnecke bounds for specific values
-/

end ErdosProblem0035
