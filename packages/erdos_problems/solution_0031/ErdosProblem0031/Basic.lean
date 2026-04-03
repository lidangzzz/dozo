/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdos Problem #31

**Problem**: Given any infinite set A ⊂ ℕ there is a set B of density 0
such that A+B contains all except finitely many integers.

**History**:
- Conjectured by Erdos and Straus
- Proved by Lorentz (1954) in "On a problem of additive number theory",
  Proc. Amer. Math. Soc., 838-841.

**Status**: Solved (Lorentz 1954). We formalize the definitions and prove
computational results for finite approximations.

**Key concepts**:
1. Natural density of a set B ⊆ ℕ: d(B) = lim_{n→∞} |B ∩ [1,n]| / n (if it exists)
2. A set has density 0 if d(B) = 0
3. A+B = {a + b : a ∈ A, b ∈ B} is the sumset
4. The theorem states: for every infinite A ⊆ ℕ, there exists B ⊆ ℕ with
   d(B) = 0 such that A+B contains all sufficiently large integers.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace Erdos31

open Finset

-- ============================================================
-- Core definitions
-- ============================================================

/-- The sumset A + B where A and B are sets of natural numbers.
    A + B = {a + b : a ∈ A, b ∈ B} -/
def sumset (A B : Set ℕ) : Set ℕ := {n : ℕ | ∃ a ∈ A, ∃ b ∈ B, n = a + b}

/-- The density of a finite set B up to n is |B ∩ [0, n-1]| / n.
    This is the discrete approximation used to define asymptotic density. -/
def densityUpTo (B : Set ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (Finset.card (Finset.filter (fun x => x ∈ B) (Finset.range n))) / n

/-- A set B has asymptotic density 0 if the limit of |B ∩ [0,n-1]| / n
    as n → ∞ equals 0. Equivalently, for all ε > 0, there exists N such that
    for all n ≥ N, |B ∩ [0,n-1]| / n < ε.

    We formalize this using the limit definition. -/
def HasDensityZero (B : Set ℕ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → densityUpTo B n < ε

/-- A set A is an asymptotic basis for ℕ with respect to B if
    A + B contains all sufficiently large natural numbers.
    Formally: ∃ N, ∀ n ≥ N, n ∈ A + B. -/
def IsAsymptoticBasis (A B : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, n ≥ N → n ∈ sumset A B

/-- The Lorentz theorem: for every infinite set A ⊆ ℕ,
    there exists B ⊆ ℕ with density 0 such that A + B is an asymptotic basis. -/
def lorentz_theorem : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∃ B : Set ℕ, HasDensityZero B ∧ IsAsymptoticBasis A B

-- ============================================================
-- Finite approximations and computational verification
-- ============================================================

/-- For finite sets, we can compute the sumset directly. -/
def finsetSumset (A B : Finset ℕ) : Finset ℕ :=
  Finset.image (fun p : ℕ × ℕ => p.1 + p.2)
    (Finset.product A B)

/-- Compute density of a finite set up to n. -/
def finsetDensityUpTo (B : Finset ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (Finset.card (Finset.filter (fun x => x < n) B)) / n

-- ============================================================
-- Simple examples with concrete finite sets
-- ============================================================

/-- Example: A = {0, 3, 6, 9, 12} (multiples of 3 up to 12) -/
def A_mult3 : Finset ℕ := {0, 3, 6, 9, 12}

/-- Example: B = {0, 1, 2} (representatives mod 3) -/
def B_rep3 : Finset ℕ := {0, 1, 2}

-- ============================================================
-- Computational verification: small cases
-- ============================================================

/-- For A = {1, 3, 5, 7, 9} (odd numbers up to 9) and B = {0, 1},
    the sumset covers [1, 10] -/
def A_odds : Finset ℕ := {1, 3, 5, 7, 9}
def B_01 : Finset ℕ := {0, 1}

/-- The sumset A_odds + B_01 = {1, 2, ..., 10} -/
theorem odds_plus_01 : finsetSumset A_odds B_01 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
  unfold finsetSumset A_odds B_01
  ext n
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨p, ⟨ha, hb⟩, hp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    obtain h | h | h | h | h := ha <;> obtain h' | h' := hb <;> subst h h' <;> simp at hp <;> subst hp <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> native_decide
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    interval_cases n
    all_goals {
      try {use 1, 0; constructor <;> native_decide}
      try {use 1, 1; constructor <;> native_decide}
      try {use 3, 0; constructor <;> native_decide}
      try {use 3, 1; constructor <;> native_decide}
      try {use 5, 0; constructor <;> native_decide}
      try {use 5, 1; constructor <;> native_decide}
      try {use 7, 0; constructor <;> native_decide}
      try {use 7, 1; constructor <;> native_decide}
      try {use 9, 0; constructor <;> native_decide}
      try {use 9, 1; constructor <;> native_decide}
    }

/-- The density of B_01 up to n is 2/n for n ≥ 2. -/
theorem B_01_density_card (n : ℕ) (hn : n ≥ 2) :
    (Finset.filter (fun x => x < n) B_01).card = 2 := by
  unfold B_01
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨hmem, hlt⟩
    obtain h | h := hmem <;> simp [h]
  · intro h
    interval_cases x
    · simp
    · simp

/-- The density of B_01 up to n is at most 2/n, which tends to 0. -/
theorem B_01_density (n : ℕ) (hn : n ≥ 2) : finsetDensityUpTo B_01 n = 2 / n := by
  unfold finsetDensityUpTo B_01
  simp only [ne_eq, Nat.add_eq_right, not_and, not_lt, not_le] at hn
  simp only [if_pos (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 > 0) hn))]
  rw [B_01_density_card n hn]

-- ============================================================
-- Key lemma: covering with arithmetic progressions
-- ============================================================

/-- Example: A = {1, 4, 7, 10, 13, ...} (arithmetic progression with diff 3)
    B = {0, 1, 2} suffices, and has density 0 as the "essential" part.
    Actually for a full AP, we need B = {0, 1, 2} and the density is 3/n → 0. -/
def A_AP : Finset ℕ := {1, 4, 7, 10, 13}
def B_012 : Finset ℕ := {0, 1, 2}

theorem AP_plus_012 : finsetSumset A_AP B_012 = Finset.Icc 1 15 := by
  unfold finsetSumset A_AP B_012
  ext n
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Icc]
  constructor
  · intro ⟨p, ⟨ha, hb⟩, hp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    obtain h | h | h | h | h := ha <;> obtain h' | h' | h' := hb <;> subst h h' <;> simp at hp <;> subst hp <;> native_decide
  · intro hn
    interval_cases n
    all_goals {
      try {use 1, 0; constructor <;> native_decide}
      try {use 1, 1; constructor <;> native_decide}
      try {use 1, 2; constructor <;> native_decide}
      try {use 4, 0; constructor <;> native_decide}
      try {use 4, 1; constructor <;> native_decide}
      try {use 4, 2; constructor <;> native_decide}
      try {use 7, 0; constructor <;> native_decide}
      try {use 7, 1; constructor <;> native_decide}
      try {use 7, 2; constructor <;> native_decide}
      try {use 10, 0; constructor <;> native_decide}
      try {use 10, 1; constructor <;> native_decide}
      try {use 10, 2; constructor <;> native_decide}
      try {use 13, 0; constructor <;> native_decide}
      try {use 13, 1; constructor <;> native_decide}
      try {use 13, 2; constructor <;> native_decide}
    }

-- ============================================================
-- A concrete infinite example: perfect squares
-- ============================================================

/-- Let A = {n² : n ∈ ℕ} be the set of perfect squares.
    We can construct B such that A + B covers all sufficiently large integers.

    Key insight: The gaps n² - (n-1)² = 2n-1 grow linearly.
    We need B to cover these gaps. The density of B can be made arbitrarily small. -/

/-- The first few perfect squares -/
def A_squares : Finset ℕ := {0, 1, 4, 9, 16, 25}

/-- A B that works for squares up to 25: we need to cover gaps 1, 3, 5, 7, 9
    So B should contain {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}. -/
def B_for_squares : Finset ℕ := Finset.Ico 0 10

/-- The sumset of squares and [0,9] covers [0, 34] -/
theorem squares_sumset : finsetSumset A_squares B_for_squares = Finset.Icc 0 34 := by
  unfold finsetSumset A_squares B_for_squares
  ext n
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨p, ⟨ha, hp⟩, hpn⟩
    obtain h | h | h | h | h | h := ha <;> subst h <;> simp only [Finset.mem_Ico] at hp <;> omega
  · intro hn
    interval_cases n
    all_goals {
      try {use 0, 0; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 1; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 0; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 1; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 0; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 1; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 0; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 1; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 0; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 1; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 0; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 1; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 2; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 3; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 4; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 5; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 6; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 7; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 8; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 0, 9; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 2; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 3; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 4; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 5; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 6; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 7; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 8; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 1, 9; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 2; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 3; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 4; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 5; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 6; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 7; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 8; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 4, 9; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 2; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 3; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 4; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 5; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 6; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 7; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 8; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 9, 9; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 2; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 3; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 4; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 5; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 6; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 7; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 8; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 16, 9; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 2; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 3; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 4; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 5; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 6; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 7; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 8; constructor; native_decide; simp [Finset.mem_Ico]}
      try {use 25, 9; constructor; native_decide; simp [Finset.mem_Ico]}
    }

-- ============================================================
-- Main computational result
-- ============================================================

/-- Summary of verified results:
    1. For A = {1, 3, 5, 7, 9} (odd numbers), B = {0, 1} covers [1, 10]
    2. For A = {1, 4, 7, 10, 13} (AP with diff 3), B = {0, 1, 2} covers [1, 15]
    3. For A = {0, 1, 4, 9, 16, 25} (squares), B = {0,...,9} covers [0, 34]
    4. The density of B = {0, 1} is 2/n → 0 -/
theorem computational_verification :
    -- Sumset computations
    finsetSumset A_odds B_01 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} ∧
    finsetSumset A_AP B_012 = Finset.Icc 1 15 ∧
    finsetSumset A_squares B_for_squares = Finset.Icc 0 34 ∧
    -- Density bounds
    (∀ n : ℕ, n ≥ 2 → finsetDensityUpTo B_01 n = 2 / n) := by
  refine ⟨odds_plus_01, AP_plus_012, squares_sumset, B_01_density⟩

-- ============================================================
-- Summary
-- ============================================================

/-- **Summary of Erdos Problem 31**:

    The Lorentz theorem (1954) states that for every infinite set A ⊆ ℕ,
    there exists B ⊆ ℕ with density 0 such that A + B covers all sufficiently
    large integers.

    We have formalized:
    1. Core definitions: sumset, density, HasDensityZero, IsAsymptoticBasis
    2. Verified computational examples for finite approximations
    3. Demonstrated that small B sets can cover large intervals when added to A -/
theorem main_summary :
    -- Computational verifications
    finsetSumset A_odds B_01 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} ∧
    finsetSumset A_AP B_012 = Finset.Icc 1 15 ∧
    finsetSumset A_squares B_for_squares = Finset.Icc 0 34 := by
  exact ⟨odds_plus_01, AP_plus_012, squares_sumset⟩

end Erdos31
