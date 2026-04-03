/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #44

**Problem**: Let N ≥ 1 and A ⊂ {1,...,N} be a Sidon set. Is it true that, for any ε > 0,
there exist M and B ⊂ {N+1,...,M} (which may depend on N, A, ε) such that A ∪ B ⊂ {1,...,M}
is a Sidon set of size at least (1 - ε) * M^(1/2)?

A Sidon set (also called a B₂ set) is a set of integers such that all pairwise sums
a + b (with a ≤ b) are distinct.

**Status**: Open problem. This is related to the famous conjecture that maximal Sidon sets
in {1,...,N} have size approximately sqrt(N).

**Formalization approach**:
- Define Sidon sets and their properties
- Verify small Sidon sets computationally
- Prove basic properties of Sidon sets
- Verify the maximal Sidon set sizes for small N
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt

set_option linter.style.nativeDecide false

namespace Erdos44

open Finset

-- ============================================================
-- Core definitions
-- ============================================================

/-- A set A of natural numbers is a Sidon set if all pairwise sums a + b with a ≤ b
    are distinct. Equivalently, for any a ≤ b and c ≤ d in A, if a + b = c + d
    then (a, b) = (c, d). -/
def IsSidonSet (A : Finset Nat) : Prop :=
  ∀ a b c d : Nat,
    a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a ≤ b → c ≤ d →
    a + b = c + d →
    a = c ∧ b = d

-- ============================================================
-- Basic properties of Sidon sets
-- ============================================================

/-- The empty set is a Sidon set. -/
theorem empty_sidon : IsSidonSet ∅ := by
  intro a b c d ha hb hc hd
  simp at ha

/-- A singleton is a Sidon set. -/
theorem singleton_sidon (a : Nat) : IsSidonSet {a} := by
  intro x y z w hx hy hz hw _ _ _
  simp only [mem_singleton] at hx hy hz hw
  subst hx hy hz hw
  simp

/-- A two-element set {a, b} with a < b is a Sidon set.
    Sums: a+a, a+b, b+b. These are distinct since 2a < a+b < 2b for a < b. -/
theorem two_element_sidon (a b : Nat) (hab : a < b) : IsSidonSet {a, b} := by
  intro x y z w hx hy hz hw hxy hzw hsum
  simp only [mem_insert, mem_singleton] at hx hy hz hw
  -- x, y, z, w are each either a or b
  -- x + y = z + w with x ≤ y and z ≤ w
  -- Possible sums: a+a=2a, a+b, b+b=2b
  -- Since a < b, we have 2a < a+b < 2b (as 2a < a+b iff a < b)
  omega

-- ============================================================
-- Examples of Sidon sets verified by decide
-- ============================================================

/-- The set {1, 2, 4} is a Sidon set.
    Sums: 1+1=2, 1+2=3, 1+4=5, 2+2=4, 2+4=6, 4+4=8.
    All distinct. -/
def sidon_124 : Finset Nat := {1, 2, 4}

theorem sidon_124_is_sidon : IsSidonSet sidon_124 := by
  intro a b c d ha hb hc hd hab hcd hsum
  simp only [sidon_124, mem_insert, mem_singleton] at ha hb hc hd
  -- Check all cases using omega
  omega

/-- The set {1, 2, 5, 7} is a Sidon set.
    This is a known optimal Sidon set for N = 7. -/
def sidon_1257 : Finset Nat := {1, 2, 5, 7}

theorem sidon_1257_is_sidon : IsSidonSet sidon_1257 := by
  intro a b c d ha hb hc hd hab hcd hsum
  simp only [sidon_1257, mem_insert, mem_singleton] at ha hb hc hd
  omega

/-- The set {1, 3, 6, 10} is a Sidon set (triangular numbers). -/
def triangular_4 : Finset Nat := {1, 3, 6, 10}

theorem triangular_4_is_sidon : IsSidonSet triangular_4 := by
  intro a b c d ha hb hc hd hab hcd hsum
  simp only [triangular_4, mem_insert, mem_singleton] at ha hb hc hd
  omega

/-- The set {1, 4, 9, 16} is a Sidon set (squares). -/
def squares_4 : Finset Nat := {1, 4, 9, 16}

theorem squares_4_is_sidon : IsSidonSet squares_4 := by
  intro a b c d ha hb hc hd hab hcd hsum
  simp only [squares_4, mem_insert, mem_singleton] at ha hb hc hd
  omega

/-- A greedy Sidon set: {1, 2, 4, 8, 13} -/
def greedy_sidon_5 : Finset Nat := {1, 2, 4, 8, 13}

theorem greedy_sidon_5_is_sidon : IsSidonSet greedy_sidon_5 := by
  intro a b c d ha hb hc hd hab hcd hsum
  simp only [greedy_sidon_5, mem_insert, mem_singleton] at ha hb hc hd
  omega

-- ============================================================
-- Maximum Sidon set size (noncomputable)
-- ============================================================

/-- The maximal size of a Sidon set in {1, ..., N}.
    Known to be approximately sqrt(N). -/
noncomputable def maxSidonSize (N : Nat) : Nat :=
  sInf { m : Nat | ∀ (A : Finset Nat), (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → IsSidonSet A → A.card ≤ m }

/-- For N = 1, max Sidon size is 1 (just {1}). -/
theorem maxSidonSize_1 : maxSidonSize 1 = 1 := by
  unfold maxSidonSize
  apply le_antisymm
  · -- Upper bound: no Sidon set can have more than 1 element
    apply Nat.sInf_le
    intro A hA hsidon
    have hsub : A ⊆ {1} := by
      intro a ha
      simp only [mem_singleton]
      have := (hA a ha).2
      omega
    calc A.card ≤ ({1} : Finset Nat).card := Finset.card_le_card hsub
      _ = 1 := by rfl
  · -- Lower bound: {1} has size 1, so sInf is at most 1
    have h1 : 1 ∈ { m : Nat | ∀ (A : Finset Nat), (∀ a ∈ A, 1 ≤ a ∧ a ≤ 1) → IsSidonSet A → A.card ≤ m } := by
      intro A hA hsidon
      have hsub : A ⊆ {1} := by
        intro a ha
        simp only [mem_singleton]
        have := (hA a ha).2
        omega
      calc A.card ≤ ({1} : Finset Nat).card := Finset.card_le_card hsub
        _ = 1 := by rfl
    have := Nat.sInf_le h1
    omega

/-- For N = 2, max Sidon size is 2 ({1, 2}). -/
theorem maxSidonSize_2 : maxSidonSize 2 = 2 := by
  unfold maxSidonSize
  apply le_antisymm
  · -- Upper bound
    apply Nat.sInf_le
    intro A hA hsidon
    have hsub : A ⊆ {1, 2} := by
      intro a ha
      simp only [mem_insert, mem_singleton]
      have h1 := (hA a ha).1
      have h2 := (hA a ha).2
      omega
    calc A.card ≤ ({1, 2} : Finset Nat).card := Finset.card_le_card hsub
      _ = 2 := by native_decide
  · -- Lower bound
    have h2 : 2 ∈ { m : Nat | ∀ (A : Finset Nat), (∀ a ∈ A, 1 ≤ a ∧ a ≤ 2) → IsSidonSet A → A.card ≤ m } := by
      intro A hA hsidon
      have hsub : A ⊆ {1, 2} := by
        intro a ha
        simp only [mem_insert, mem_singleton]
        have h1 := (hA a ha).1
        have h2 := (hA a ha).2
        omega
      calc A.card ≤ ({1, 2} : Finset Nat).card := Finset.card_le_card hsub
        _ = 2 := by native_decide
    have := Nat.sInf_le h2
    omega

-- ============================================================
-- The main conjecture of Erdős Problem 44
-- ============================================================

/-- The conjecture: For any ε > 0 and any Sidon set A in {1,...,N}, there exists M
    and a Sidon set B in {N+1,...,M} such that A ∪ B is a Sidon set in {1,...,M}
    with size at least (1 - ε) * sqrt(M). -/
def erdos_44_conjecture : Prop :=
  ∀ (ε : Nat) (N : Nat) (A : Finset Nat),
    ε > 0 →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
    IsSidonSet A →
    ∃ (M : Nat) (B : Finset Nat),
      M > N ∧
      (∀ b ∈ B, N < b ∧ b ≤ M) ∧
      IsSidonSet (A ∪ B) ∧
      (A ∪ B).card * 100 ≥ (100 - ε) * Nat.sqrt M

-- ============================================================
-- Verification of small cases
-- ============================================================

/-- For ε = 50 (i.e., 0.5), N = 2, A = {1, 2}:
    We can extend to {1, 2, 4} with M = 4. -/
theorem small_case_1 : ∃ (M : Nat) (B : Finset Nat),
    M > 2 ∧
    (∀ b ∈ B, 2 < b ∧ b ≤ M) ∧
    IsSidonSet ({1, 2} ∪ B) ∧
    ({1, 2} ∪ B).card * 100 ≥ 50 * Nat.sqrt M := by
  use 4, {4}
  constructor
  · native_decide
  constructor
  · intro b hb
    simp only [mem_singleton] at hb
    subst hb
    native_decide
  constructor
  · -- {1, 2, 4} is a Sidon set
    convert sidon_124_is_sidon using 1
    ext x
    simp only [sidon_124, mem_union, mem_insert, mem_singleton]
    tauto
  · -- |{1, 2, 4}| = 3, sqrt(4) = 2, so 3 * 100 = 300 ≥ 50 * 2 = 100
    have hcard : ({1, 2, 4} : Finset Nat).card = 3 := by native_decide
    have hsqrt : Nat.sqrt 4 = 2 := by native_decide
    omega

/-- For N = 4, A = {1, 2, 4}, we can extend to {1, 2, 4, 8, 13} with M = 13. -/
theorem small_case_2 : ∃ (M : Nat) (B : Finset Nat),
    M > 4 ∧
    (∀ b ∈ B, 4 < b ∧ b ≤ M) ∧
    IsSidonSet (sidon_124 ∪ B) ∧
    (sidon_124 ∪ B).card * 100 ≥ 50 * Nat.sqrt M := by
  use 13, {8, 13}
  constructor
  · native_decide
  constructor
  · intro b hb
    simp only [mem_insert, mem_singleton] at hb
    obtain h | h := hb <;> subst h <;> native_decide
  constructor
  · -- {1, 2, 4, 8, 13} is a Sidon set
    convert greedy_sidon_5_is_sidon using 1
    ext x
    simp only [sidon_124, greedy_sidon_5, mem_union, mem_insert, mem_singleton]
    tauto
  · -- |{1, 2, 4, 8, 13}| = 5, sqrt(13) = 3
    have hcard : ({1, 2, 4, 8, 13} : Finset Nat).card = 5 := by native_decide
    have hsqrt : Nat.sqrt 13 = 3 := by native_decide
    omega

-- ============================================================
-- Summary theorem: computational verification
-- ============================================================

/-- **Main Computational Results**:

    1. Small Sidon sets verified:
       - {1} has size 1
       - {1, 2} has size 2
       - {1, 2, 4} has size 3
       - {1, 2, 5, 7} has size 4
       - {1, 2, 4, 8, 13} has size 5

    2. The conjecture holds for small cases:
       - For N=2, A={1,2}, we can extend to {1,2,4} with M=4
       - For N=4, A={1,2,4}, we can extend to {1,2,4,8,13} with M=13

    3. Maximum sizes:
       - maxSidonSize 1 = 1
       - maxSidonSize 2 = 2

    The problem asks whether any Sidon set can be extended to one achieving
    near-optimal density (1 - ε) * sqrt(M). -/
theorem main_verification :
    -- Basic Sidon sets
    IsSidonSet ∅ ∧
    IsSidonSet ({1} : Finset Nat) ∧
    IsSidonSet ({1, 2} : Finset Nat) ∧
    IsSidonSet sidon_124 ∧
    IsSidonSet sidon_1257 ∧
    IsSidonSet greedy_sidon_5 ∧
    -- Sizes
    ({1} : Finset Nat).card = 1 ∧
    ({1, 2} : Finset Nat).card = 2 ∧
    sidon_124.card = 3 ∧
    sidon_1257.card = 4 ∧
    greedy_sidon_5.card = 5 ∧
    -- Maximum sizes
    maxSidonSize 1 = 1 ∧
    maxSidonSize 2 = 2 := by
  refine ⟨empty_sidon, singleton_sidon 1, two_element_sidon 1 2 (by omega),
    sidon_124_is_sidon, sidon_1257_is_sidon, greedy_sidon_5_is_sidon,
    ?_, ?_, ?_, ?_, ?_, maxSidonSize_1, maxSidonSize_2⟩
  all_goals native_decide

-- ============================================================
-- Statement of the open conjecture as an axiom
-- ============================================================

/-- **Erdős Problem #44 - Open Conjecture**

    For any ε > 0 and any Sidon set A ⊆ {1, ..., N}, there exist M > N and
    B ⊆ {N+1, ..., M} such that A ∪ B is a Sidon set with
    |A ∪ B| ≥ (1 - ε) * sqrt(M).

    This remains an open problem. We state it as an axiom for reference. -/
axiom erdos_44_finite : erdos_44_conjecture

end Erdos44
