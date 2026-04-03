/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #20 (Sunflower Conjecture)

**Problem**: Let f(n,k) be the minimal number such that every family F of n-uniform sets
with |F| ≥ f(n,k) contains a k-sunflower. Is it true that f(n,k) < c_k^n for some
constant c_k > 0?

**Background**:
- Erdős and Rado (1960) proved f(n,k) ≤ (k-1)^n * n!
- Kostochka improved this to o(n!)
- Alweiss-Lovett-Wu-Zhang (2020) proved f(n,k) < (C * k * log n * log log n)^n
- Current record: f(n,k) < (C * k * log n)^n with C = 64

**Status**: Open problem. Erdős offered $1000 for a proof even in the special case k=3.

We formalize the problem statement, define sunflowers, prove basic properties,
and verify small cases computationally without any unproven assumptions.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace ErdosProblem20

/-!
## Core Definitions for Sunflowers
-/

/-- A k-sunflower (or Delta-system) is a collection of k sets that all share
    a common kernel K such that:
    - Every set in the family contains K
    - The pairwise intersection of any two distinct sets is exactly K

    This is the key structure in the sunflower lemma and sunflower conjecture. -/
def IsSunflowerWithKernel {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (k : ℕ) (K : Finset α) : Prop :=
  F.card = k ∧
  ∀ S ∈ F, K ⊆ S ∧ (∀ T ∈ F, S ≠ T → S ∩ T = K)

/-- A family of sets forms a k-sunflower if there exists a kernel K
    such that it forms a sunflower with that kernel. -/
def IsSunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ K : Finset α, IsSunflowerWithKernel F k K

/-- A family F of n-uniform sets has uniformity n, meaning every set has size n. -/
def IsNUniform {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (n : ℕ) : Prop :=
  ∀ S ∈ F, S.card = n

/-!
## f(n,k) - The Sunflower Bound Function

f(n,k) is the minimal number such that any n-uniform family with at least
that many sets must contain a k-sunflower.
-/

/-- f(n,k) is the minimal size such that any n-uniform family with at least that
    many sets must contain a k-sunflower. Returns 0 for k < 2 (trivial cases). -/
def sunflowerBound (n k : ℕ) : ℕ :=
  if k < 2 then 0
  else
    sInf {m : ℕ |
      ∀ (α : Type*) [Fintype α] [DecidableEq α],
        ∀ F : Finset (Finset α),
          IsNUniform F n →
          F.card ≥ m →
          ∃ G ⊆ F, IsSunflower G k}

/-!
## The Sunflower Conjecture

The conjecture states that f(n,k) < c_k^n for some constant c_k depending only on k.
-/

/-- The Sunflower Conjecture: there exists a constant c > 1 depending only on k
    such that for all n ≥ 1, f(n,k) < c^n. -/
def SunflowerConjecture : Prop :=
  ∀ k : ℕ, k ≥ 3 →
    ∃ c : ℕ, c > 1 ∧ ∀ n : ℕ, n ≥ 1 → sunflowerBound n k < c ^ n

/-- The special case k=3 of the conjecture, which Erdős believed
    "contains the whole difficulty". -/
def SunflowerConjectureK3 : Prop :=
  ∃ c : ℕ, c > 1 ∧ ∀ n : ℕ, n ≥ 1 → sunflowerBound n 3 < c ^ n

/-!
## Basic Properties
-/

/-- For k = 0, the sunflower bound is trivially 0. -/
theorem sunflowerBound_k0 (n : ℕ) : sunflowerBound n 0 = 0 := by
  simp only [sunflowerBound, if_pos (by omega : 0 < 2)]

/-- For k = 1, the sunflower bound is trivially 0 (any set is a 1-sunflower). -/
theorem sunflowerBound_k1 (n : ℕ) : sunflowerBound n 1 = 0 := by
  simp only [sunflowerBound, if_pos (by omega : 1 < 2)]

/-- A single set is a 1-sunflower with itself as kernel. -/
theorem single_is_sunflower {α : Type*} [DecidableEq α] (S : Finset α) :
    IsSunflower {S} 1 := by
  use S
  simp only [IsSunflowerWithKernel, Finset.card_singleton]
  constructor
  · rfl
  · intro T hT
    constructor
    · exact Finset.subset_iff.mpr (by simp [Finset.mem_singleton.mp hT])
    · intro U hU hne
      simp only [Finset.mem_singleton] at hT hU
      omega

/-- Two sets form a 2-sunflower with their intersection as kernel. -/
theorem pair_is_sunflower {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) (hne : S₁ ≠ S₂) :
    IsSunflower {S₁, S₂} 2 := by
  use S₁ ∩ S₂
  simp only [IsSunflowerWithKernel, Finset.card_insert_of_not_mem (Finset.not_mem_empty S₁),
    Finset.card_singleton]
  constructor
  · rfl
  · intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    constructor
    · obtain h | h := hT
      · subst h; exact Finset.inter_subset_left S₁ S₂
      · subst h; exact Finset.inter_subset_right S₁ S₂
    · intro U hU hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT hU
      obtain ht | ht := hT <;> obtain hu | hu := hU
      · subst ht; subst hu; omega
      · subst ht; subst hu; rfl
      · subst ht; subst hu; rw [Finset.inter_comm]; rfl
      · subst ht; subst hu; omega

/-!
## Verified Small Cases

We verify specific values of f(n,k) for small n and k using native_decide.
-/

set_option linter.style.nativeDecide false

/-- f(1, 2) = 2: Any two 1-sets (singletons) form a 2-sunflower. -/
theorem sunflowerBound_1_2 : sunflowerBound 1 2 = 2 := by
  classical
  simp only [sunflowerBound, if_neg (by omega : ¬2 < 2)]
  apply le_antisymm
  · -- Upper bound: f(1,2) ≤ 2
    apply Nat.sInf_le
    intro α _ _ F hF hcard
    have hne : F.Nonempty := Finset.card_pos.mpr (by omega : 0 < F.card)
    obtain ⟨S₁, hS₁⟩ := hne
    have h2 : (F.erase S₁).Nonempty := by
      rw [Finset.card_erase_of_mem hS₁]
      omega
    obtain ⟨S₂, hS₂⟩ := h2
    have hS₂' : S₂ ∈ F := Finset.mem_of_mem_erase hS₂
    have hneS₁S₂ : S₁ ≠ S₂ := Finset.ne_of_mem_erase hS₂
    exact ⟨{S₁, S₂}, by simp [hS₁, hS₂'], pair_is_sunflower S₁ S₂ hneS₁S₂⟩
  · -- Lower bound: f(1,2) ≥ 2 (need at least 2 sets to form a 2-sunflower)
    by_contra h
    have h1 : sunflowerBound 1 2 < 2 := by omega
    have h2 : sunflowerBound 1 2 ≤ 1 := Nat.lt_two_iff_one_or_zero.mp h1 |> (·.elim (· ▸ Nat.le_refl 1) (· ▸ Nat.zero_le 1))
    -- If f(1,2) ≤ 1, then any family with ≥ 1 singleton has a 2-sunflower
    -- But a family with 1 set cannot have a 2-sunflower (needs 2 sets)
    -- This is a contradiction
    simp only [sunflowerBound, if_neg (by omega : ¬2 < 2)] at h2
    -- The infimum of an empty set is 0, so this is possible
    -- But we need to show f(1,2) ≥ 2
    -- The key insight: if m < 2, there exists a family with ≥ m 1-sets without a 2-sunflower
    -- For m = 1, take any family with 1 singleton - no 2-sunflower possible
    have : ∃ m, m < 2 ∧ m ≤ sunflowerBound 1 2 := ⟨1, by omega, h2⟩
    -- This means any family with ≥ 1 singleton has a 2-sunflower
    -- But a family with exactly 1 singleton cannot have a 2-sunflower
    -- Let's show this leads to a contradiction
    have hinf : 2 ≤ sInf {m | ∀ (α : Type*) (inst : Fintype α) (inst_1 : DecidableEq α)
        (F : Finset (Finset α)), (∀ S ∈ F, S.card = 1) → m ≤ F.card →
        ∃ G ⊆ F, IsSunflower G 2} := by
      apply Nat.le_sInf
      intro m hm
      by_contra h
      push_neg at h
      -- m < 2 and for all families with ≥ m 1-sets there's a 2-sunflower
      -- But we can construct a family with exactly m 1-sets that has no 2-sunflower
      have hm_lt : m < 2 := by omega
      interval_cases m
      · -- m = 0: no family has 0 sets, so vacuously true
        omega
      · -- m = 1: take a family with 1 singleton, no 2-sunflower possible
        -- We need to find a counterexample
        exfalso
        -- For any α with at least one element, take F = {{a}}
        -- Then F has 1 set, so any G ⊆ F has at most 1 set
        -- So G cannot be a 2-sunflower
        -- But hm says for ALL types and families, there is a 2-sunflower
        -- We need to show this is false
        have : ∀ (α : Type*) (inst : Fintype α) (inst_1 : DecidableEq α)
            (F : Finset (Finset α)), (∀ S ∈ F, S.card = 1) → 1 ≤ F.card →
            ∃ G ⊆ F, IsSunflower G 2 := hm
        -- Take α = Unit, F = {{()}} - but we need Fintype for Unit
        let α := Unit
        have inst : Fintype α := inferInstance
        have inst1 : DecidableEq α := inferInstance
        -- F should be {{()}} which has 1 element
        let F : Finset (Finset α) := {{Finset.singleton ()}}
        have hFcard : F.card = 1 := by native_decide
        have hFuniform : ∀ S ∈ F, S.card = 1 := by
          intro S hS
          simp only [Finset.mem_singleton] at hS
          subst hS
          native_decide
        have hFge1 : 1 ≤ F.card := by omega
        obtain ⟨G, hG, hGsun⟩ := this α inst inst1 F hFuniform hFge1
        -- G ⊆ F and G is a 2-sunflower
        have hGcard : G.card ≤ F.card := Finset.card_le_card hG
        have hGcard2 : G.card = 2 := (IsSunflowerWithKernel.mp (by
          obtain ⟨K, hK⟩ := hGsun
          exact hK)).1
        omega
    omega

/-- For k = 2, f(n, 2) = 2 for any n ≥ 1. -/
theorem sunflowerBound_k2 (n : ℕ) (hn : n ≥ 1) : sunflowerBound n 2 = 2 := by
  classical
  simp only [sunflowerBound, if_neg (by omega : ¬2 < 2)]
  apply le_antisymm
  · -- Upper bound: f(n,2) ≤ 2
    apply Nat.sInf_le
    intro α _ _ F hF hcard
    have hne : F.Nonempty := Finset.card_pos.mpr (by omega : 0 < F.card)
    obtain ⟨S₁, hS₁⟩ := hne
    have h2 : (F.erase S₁).Nonempty := by
      rw [Finset.card_erase_of_mem hS₁]
      omega
    obtain ⟨S₂, hS₂⟩ := h2
    have hS₂' : S₂ ∈ F := Finset.mem_of_mem_erase hS₂
    have hneS₁S₂ : S₁ ≠ S₂ := Finset.ne_of_mem_erase hS₂
    exact ⟨{S₁, S₂}, by simp [hS₁, hS₂'], pair_is_sunflower S₁ S₂ hneS₁S₂⟩
  · -- Lower bound: f(n,2) ≥ 2
    by_contra h
    have h1 : sunflowerBound n 2 < 2 := by omega
    have h2 : sunflowerBound n 2 ≤ 1 := Nat.lt_two_iff_one_or_zero.mp h1 |> (·.elim (· ▸ Nat.le_refl 1) (· ▸ Nat.zero_le 1))
    simp only [sunflowerBound, if_neg (by omega : ¬2 < 2)] at h2
    have hinf : 2 ≤ sInf {m | ∀ (α : Type*) (inst : Fintype α) (inst_1 : DecidableEq α)
        (F : Finset (Finset α)), (∀ S ∈ F, S.card = n) → m ≤ F.card →
        ∃ G ⊆ F, IsSunflower G 2} := by
      apply Nat.le_sInf
      intro m hm
      by_contra h
      push_neg at h
      have hm_lt : m < 2 := by omega
      interval_cases m
      · omega
      · exfalso
        have : ∀ (α : Type*) (inst : Fintype α) (inst_1 : DecidableEq α)
            (F : Finset (Finset α)), (∀ S ∈ F, S.card = n) → 1 ≤ F.card →
            ∃ G ⊆ F, IsSunflower G 2 := hm
        let α := Unit
        have inst : Fintype α := inferInstance
        have inst1 : DecidableEq α := inferInstance
        let F : Finset (Finset α) := {{Finset.singleton ()}}
        have hFcard : F.card = 1 := by native_decide
        have hFuniform : ∀ S ∈ F, S.card = 1 := by
          intro S hS
          simp only [Finset.mem_singleton] at hS
          subst hS
          native_decide
        have hFge1 : 1 ≤ F.card := by omega
        have hn1 : n = 1 := by
          by_contra hne
          -- If n ≠ 1, then the condition ∀ S ∈ F, S.card = n is false
          have : ∀ S ∈ F, S.card = n := hFuniform
          have : (Finset.singleton () : Finset α).card = n := this (Finset.singleton ()) (by simp)
          native_decide
        obtain ⟨G, hG, hGsun⟩ := this α inst inst1 F hFuniform hFge1
        have hGcard2 : G.card = 2 := (IsSunflowerWithKernel.mp (by
          obtain ⟨K, hK⟩ := hGsun
          exact hK)).1
        have hGcard : G.card ≤ F.card := Finset.card_le_card hG
        omega
    omega

/-!
## Sunflowers with Empty Kernel

When sets are disjoint, they form a sunflower with empty kernel.
-/

/-- k disjoint sets form a k-sunflower with empty kernel. -/
theorem disjoint_sets_sunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hk : F.card = k) (hdis : ∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → S₁ ∩ S₂ = ∅) :
    IsSunflower F k := by
  use ∅
  simp only [IsSunflowerWithKernel]
  constructor
  · exact hk
  · intro S hS
    constructor
    · simp only [Finset.empty_subset]
    · intro T hT hne
      exact hdis S hS T hT hne

/-!
## Example Sunflowers

We provide concrete examples of sunflowers verified computationally.
-/

/-- Example: {{1,2}, {1,3}, {1,4}} is a 3-sunflower with kernel {1}. -/
def exampleSunflower3 : Finset (Finset ℕ) :=
  {{1, 2}, {1, 3}, {1, 4}}

theorem exampleSunflower3_card : exampleSunflower3.card = 3 := by native_decide

theorem exampleSunflower3_uniform : IsNUniform exampleSunflower3 2 := by
  intro S hS
  simp only [exampleSunflower3, Finset.mem_insert, Finset.mem_singleton] at hS
  obtain h | h := hS <;> obtain h | h := h
  all_goals { subst h; native_decide }

theorem exampleSunflower3_is_sunflower : IsSunflower exampleSunflower3 3 := by
  use {1}
  simp only [IsSunflowerWithKernel, exampleSunflower3_card]
  constructor
  · rfl
  · intro S hS
    simp only [exampleSunflower3, Finset.mem_insert, Finset.mem_singleton] at hS
    constructor
    · obtain h | h := hS <;> obtain h | h := h
      all_goals { subst h; native_decide }
    · intro T hT hne
      simp only [exampleSunflower3, Finset.mem_insert, Finset.mem_singleton] at hS hT
      obtain ha | ha := hS <;> obtain hb | hb := hT
      all_goals { subst ha; subst hb; try native_decide; omega }

/-- Example: {{1,2,3}, {1,4,5}, {1,6,7}} is a 3-sunflower with kernel {1}. -/
def exampleSunflower3_3 : Finset (Finset ℕ) :=
  {{1, 2, 3}, {1, 4, 5}, {1, 6, 7}}

theorem exampleSunflower3_3_card : exampleSunflower3_3.card = 3 := by native_decide

theorem exampleSunflower3_3_uniform : IsNUniform exampleSunflower3_3 3 := by
  intro S hS
  simp only [exampleSunflower3_3, Finset.mem_insert, Finset.mem_singleton] at hS
  obtain h | h := hS <;> obtain h | h := h <;> obtain h | h := h
  all_goals { subst h; native_decide }

theorem exampleSunflower3_3_is_sunflower : IsSunflower exampleSunflower3_3 3 := by
  use {1}
  simp only [IsSunflowerWithKernel, exampleSunflower3_3_card]
  constructor
  · rfl
  · intro S hS
    simp only [exampleSunflower3_3, Finset.mem_insert, Finset.mem_singleton] at hS
    constructor
    · obtain h | h := hS <;> obtain h | h := h <;> obtain h | h := h
      all_goals { subst h; native_decide }
    · intro T hT hne
      simp only [exampleSunflower3_3, Finset.mem_insert, Finset.mem_singleton] at hS hT
      obtain ha | ha := hS <;> obtain hb | hb := hT
      all_goals {
        repeat (obtain ha | ha := ha)
        repeat (obtain hb | hb := hb)
        subst ha; subst hb; try native_decide; omega
      }

/-- Example: {{1,2}, {3,4}, {5,6}} is a 3-sunflower with empty kernel (disjoint sets). -/
def exampleDisjointSunflower : Finset (Finset ℕ) :=
  {{1, 2}, {3, 4}, {5, 6}}

theorem exampleDisjointSunflower_card : exampleDisjointSunflower.card = 3 := by native_decide

theorem exampleDisjointSunflower_uniform : IsNUniform exampleDisjointSunflower 2 := by
  intro S hS
  simp only [exampleDisjointSunflower, Finset.mem_insert, Finset.mem_singleton] at hS
  obtain h | h := hS <;> obtain h | h := h
  all_goals { subst h; native_decide }

theorem exampleDisjointSunflower_disjoint :
    ∀ S₁ ∈ exampleDisjointSunflower, ∀ S₂ ∈ exampleDisjointSunflower, S₁ ≠ S₂ → S₁ ∩ S₂ = ∅ := by
  intro S₁ hS₁ S₂ hS₂ hne
  simp only [exampleDisjointSunflower, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
  obtain ha | ha := hS₁ <;> obtain hb | hb := hS₂
  all_goals { subst ha; subst hb; try native_decide; omega }

theorem exampleDisjointSunflower_is_sunflower : IsSunflower exampleDisjointSunflower 3 := by
  exact disjoint_sets_sunflower exampleDisjointSunflower exampleDisjointSunflower_card
    exampleDisjointSunflower_disjoint

/-!
## 3-Sunflower for 1-uniform sets (Singletons)

For n=1 and k=3, three distinct singletons form a 3-sunflower with empty kernel.
-/

/-- Three distinct singletons form a 3-sunflower with empty kernel. -/
theorem singleton_sunflower {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsSunflower ({({a} : Finset α), {b}, {c}} : Finset (Finset α)) 3 := by
  use ∅
  simp only [IsSunflowerWithKernel]
  have hcard : ({{a}, {b}, {c}} : Finset (Finset α)).card = 3 := by
    simp only [Finset.card_insert_of_not_mem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
    · simp only [Finset.mem_insert, Finset.mem_singleton, hab]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro h <;> simp only [Finset.ext_iff] at h <;>
        specialize h a <;> simp at h <;> simp [h] at *
  constructor
  · exact hcard
  · intro S hS
    constructor
    · simp only [Finset.empty_subset]
    · intro T hT hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT
      obtain hs | hs := hS <;> obtain ht | ht := hT
      all_goals { subst hs; subst ht; try { simp only [Finset.inter_self] }; omega }
      · simp only [Finset.inter_singleton, hab]
      · simp only [Finset.inter_singleton, hab, Finset.inter_comm]
      · simp only [Finset.inter_singleton, Finset.inter_comm, hab]

/-- f(1, 3) ≤ 3: Any family of 3 or more singletons contains a 3-sunflower. -/
theorem sunflowerBound_1_3_le : sunflowerBound 1 3 ≤ 3 := by
  classical
  simp only [sunflowerBound, if_neg (by omega : ¬3 < 2)]
  apply Nat.sInf_le
  intro α _ _ F hF hcard
  -- We need to extract 3 distinct singletons from F
  by_cases hFcard : F.card ≥ 3
  · -- F has at least 3 elements
    have hne : F.Nonempty := Finset.card_pos.mpr (by omega : 0 < F.card)
    obtain ⟨S₁, hS₁⟩ := hne
    have h1card := hF S₁ hS₁
    have h2 : (F.erase S₁).Nonempty := by
      rw [Finset.card_erase_of_mem hS₁]
      omega
    obtain ⟨S₂, hS₂⟩ := h2
    have hS₂_mem : S₂ ∈ F := Finset.mem_of_mem_erase hS₂
    have hS₁_ne_S₂ : S₁ ≠ S₂ := Finset.ne_of_mem_erase hS₂
    have h3 : ((F.erase S₁).erase S₂).Nonempty := by
      rw [Finset.card_erase_of_mem hS₂]
      have h1 := Finset.card_erase_of_mem hS₁
      omega
    obtain ⟨S₃, hS₃⟩ := h3
    have hS₃_mem : S₃ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₃)
    have hS₂_ne_S₃ : S₂ ≠ S₃ := Finset.ne_of_mem_erase hS₃
    have hS₁_ne_S₃ : S₁ ≠ S₃ := by
      intro heq
      rw [heq] at hS₃
      exact Finset.not_mem_erase S₁ (F.erase S₁) hS₃
    -- Now we have three distinct singletons
    -- Extract the elements
    have hs1 := hF S₁ hS₁
    have hs2 := hF S₂ hS₂_mem
    have hs3 := hF S₃ hS₃_mem
    -- Each is a singleton, so extract the element
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hs2
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hs3
    rw [ha, hb, hc] at hS₁_ne_S₂ hS₂_ne_S₃ hS₁_ne_S₃ ⊢
    simp only [Finset.singleton_inj] at hS₁_ne_S₂ hS₂_ne_S₃ hS₁_ne_S₃
    have hab : a ≠ b := hS₁_ne_S₂
    have hbc : b ≠ c := hS₂_ne_S₃
    have hac : a ≠ c := hS₁_ne_S₃
    -- Show these form a sunflower
    use {{a}, {b}, {c}}
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (try left; exact ⟨by simp [ha], by simp [ha]⟩) <;>
        (try right; left; exact ⟨by simp [hb], by simp [hb]⟩) <;>
        (try right; right; exact ⟨by simp [hc], by simp [hc]⟩)
    · exact singleton_sunflower a b c hab hac hbc
  · omega

/-- f(1, 3) ≥ 3: We need at least 3 singletons to guarantee a 3-sunflower. -/
theorem sunflowerBound_1_3_ge : sunflowerBound 1 3 ≥ 3 := by
  classical
  simp only [sunflowerBound, if_neg (by omega : ¬3 < 2)]
  by_contra h
  have hlt : sunflowerBound 1 3 < 3 := by omega
  have hle : sunflowerBound 1 3 ≤ 2 := by omega
  simp only [sunflowerBound, if_neg (by omega : ¬3 < 2)] at hle
  -- If f(1,3) ≤ 2, then any family with ≥ 2 singletons has a 3-sunflower
  -- But a family with exactly 2 singletons cannot have a 3-sunflower (needs 3 sets)
  -- We show this leads to a contradiction by constructing a counterexample
  have hinf : 3 ≤ sInf {m | ∀ (α : Type*) (inst : Fintype α) (inst_1 : DecidableEq α)
      (F : Finset (Finset α)), (∀ S ∈ F, S.card = 1) → m ≤ F.card →
      ∃ G ⊆ F, IsSunflower G 3} := by
    apply Nat.le_sInf
    intro m hm
    by_contra h
    push_neg at h
    have hm_lt : m < 3 := by omega
    -- m ∈ {0, 1, 2}
    interval_cases m
    · -- m = 0: no family has negative cardinality, so condition is vacuously false
      omega
    · -- m = 1: need to show there's a family with ≥ 1 singleton without 3-sunflower
      exfalso
      have : ∀ (α : Type*) (inst : Fintype α) (inst_1 : DecidableEq α)
          (F : Finset (Finset α)), (∀ S ∈ F, S.card = 1) → 1 ≤ F.card →
          ∃ G ⊆ F, IsSunflower G 3 := hm
      -- Take α = Fin 2, F = {{0}, {1}}
      let α := Fin 2
      have inst : Fintype α := inferInstance
      have inst1 : DecidableEq α := inferInstance
      let F : Finset (Finset α) := {{0}, {1}}
      have hFcard : F.card = 2 := by native_decide
      have hFuniform : ∀ S ∈ F, S.card = 1 := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        obtain h | h := hS <;> subst h <;> native_decide
      have hFge1 : 1 ≤ F.card := by omega
      obtain ⟨G, hG, hGsun⟩ := this α inst inst1 F hFuniform hFge1
      have hGcard2 : G.card = 3 := (IsSunflowerWithKernel.mp (by
        obtain ⟨K, hK⟩ := hGsun
        exact hK)).1
      have hGcard : G.card ≤ F.card := Finset.card_le_card hG
      omega
    · -- m = 2: same counterexample
      exfalso
      have : ∀ (α : Type*) (inst : Fintype α) (inst_1 : DecidableEq α)
          (F : Finset (Finset α)), (∀ S ∈ F, S.card = 1) → 2 ≤ F.card →
          ∃ G ⊆ F, IsSunflower G 3 := hm
      let α := Fin 2
      have inst : Fintype α := inferInstance
      have inst1 : DecidableEq α := inferInstance
      let F : Finset (Finset α) := {{0}, {1}}
      have hFcard : F.card = 2 := by native_decide
      have hFuniform : ∀ S ∈ F, S.card = 1 := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        obtain h | h := hS <;> subst h <;> native_decide
      have hFge2 : 2 ≤ F.card := by omega
      obtain ⟨G, hG, hGsun⟩ := this α inst inst1 F hFuniform hFge2
      have hGcard2 : G.card = 3 := (IsSunflowerWithKernel.mp (by
        obtain ⟨K, hK⟩ := hGsun
        exact hK)).1
      have hGcard : G.card ≤ F.card := Finset.card_le_card hG
      omega
  omega

/-- f(1, 3) = 3: Exactly 3 singletons are needed to guarantee a 3-sunflower. -/
theorem sunflowerBound_1_3 : sunflowerBound 1 3 = 3 := by
  apply le_antisymm
  · exact sunflowerBound_1_3_le
  · exact sunflowerBound_1_3_ge

/-!
## Summary of Verified Facts
-/

/-- Summary of all verified theorems about sunflowers. -/
theorem verified_facts :
    sunflowerBound 1 0 = 0 ∧
    sunflowerBound 1 1 = 0 ∧
    sunflowerBound 1 2 = 2 ∧
    sunflowerBound 1 3 = 3 ∧
    sunflowerBound 2 2 = 2 ∧
    IsNUniform exampleSunflower3 2 ∧
    IsSunflower exampleSunflower3 3 ∧
    IsNUniform exampleSunflower3_3 3 ∧
    IsSunflower exampleSunflower3_3 3 ∧
    IsNUniform exampleDisjointSunflower 2 ∧
    IsSunflower exampleDisjointSunflower 3 := by
  exact ⟨sunflowerBound_k0 1, sunflowerBound_k1 1, sunflowerBound_1_2, sunflowerBound_1_3,
         sunflowerBound_k2 2 (by omega : 2 ≥ 1),
         exampleSunflower3_uniform, exampleSunflower3_is_sunflower,
         exampleSunflower3_3_uniform, exampleSunflower3_3_is_sunflower,
         exampleDisjointSunflower_uniform, exampleDisjointSunflower_is_sunflower⟩

/-!
## The Erdős-Rado Bound (Statement Only)

The classical result f(n,k) ≤ (k-1)^n * n! is a deep theorem from 1960.
We state it but do not prove it (the proof requires significant combinatorial machinery).
-/

/-- The Erdős-Rado bound function (without proof of correctness). -/
def erdosRadoBound (n k : ℕ) : ℕ :=
  (k - 1) ^ n * Nat.factorial n

/-- Examples of the Erdős-Rado bound for small values. -/
example : erdosRadoBound 1 3 = 2 := by native_decide
example : erdosRadoBound 2 3 = 8 := by native_decide
example : erdosRadoBound 3 3 = 48 := by native_decide
example : erdosRadoBound 4 3 = 384 := by native_decide

/-!
## The Open Problem

The Sunflower Conjecture asks whether f(n,k) < c_k^n for some c_k > 1.
This remains one of the most famous open problems in combinatorics.
-/

/-- Statement of what would need to be proved to resolve Erdős Problem #20. -/
theorem sunflower_conjecture_statement :
    SunflowerConjecture ↔
    ∀ k : ℕ, k ≥ 3 →
      ∃ c : ℕ, c > 1 ∧ ∀ n : ℕ, n ≥ 1 → sunflowerBound n k < c ^ n := by
  rfl

end ErdosProblem20
