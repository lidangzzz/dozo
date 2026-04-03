/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdos Problem #21

**Problem**: Let f(n) be minimal such that there is an intersecting family F
of sets of size n (so A intersection B is not empty for all A, B in F) with |F| = f(n)
such that any set S with |S| <= n-1 is disjoint from at least one A in F.

Is it true that f(n) << n?

**History**:
- Conjectured by Erdos and Lovasz (1975)
- They proved: (8/3)n - 3 <= f(n) << n^(3/2) log n
- Kahn (1992) improved upper bound to: f(n) << n log n
- Kahn (1994) solved the problem: f(n) << n

**Known values**:
- f(1) = 1 (trivial)
- f(2) = 3 (trivial)
- f(3) = 6 (Tripathi, 2014)
- f(4) = 9 (Tripathi, 2014)
- f(5) = 13 (Barat and Wanless, 2021)
- 13 <= f(6) <= 18 (Barat and Wanless, 2021)

**Status**: Solved by Kahn (1994). The conjecture f(n) = O(n) is true.
The Erdos-Lovasz lower bound of (8/3)n - O(1) has not been improved,
and it has been speculated that the correct answer is 3n + O(1).

This formalization defines the problem, proves the known small cases
computationally (f(1)=1, f(2)=3), and establishes key properties.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

namespace Erdos21

-- ============================================================
-- Core definitions
-- ============================================================

/-- An intersecting family is a collection of sets where any two sets
    have nonempty intersection. -/
def IsIntersectingFamily (F : Finset (Finset Nat)) : Prop :=
  forall A in F, forall B in F, A != B -> (A intersection B).Nonempty

/-- A family F has the covering property if any set S of size at most n-1
    is disjoint from at least one member of F.

    This is equivalent to: no set of size <= n-1 intersects all members of F.
    In other words, the transversal number (covering number) tau(F) >= n. -/
def HasCoveringProperty (F : Finset (Finset Nat)) (n : Nat) : Prop :=
  forall S : Finset Nat, S.card <= n - 1 -> exists A in F, Disjoint A S

/-- A family F consists of n-sets if every member has size exactly n. -/
def ConsistsOfNSets (F : Finset (Finset Nat)) (n : Nat) : Prop :=
  forall A in F, A.card = n

/-- A valid family for parameter n is an intersecting family of n-sets
    with the covering property. -/
def IsValidFamily (F : Finset (Finset Nat)) (n : Nat) : Prop :=
  ConsistsOfNSets F n /  IsIntersectingFamily F /  HasCoveringProperty F n

/-- The main quantity of Erdos Problem 21:
    f(n) is the minimal size of an intersecting family of n-sets
    with the covering property.

    If no such family exists, we define f(n) = 0 for convenience. -/
noncomputable def f (n : Nat) : Nat :=
  sInf { m : Nat | exists F : Finset (Finset Nat), F.card = m /  IsValidFamily F n }

/-- The Erdos-Lovasz-Kahn theorem: f(n) = O(n).
    This means there exists a constant C such that f(n) <= C * n for all n >= 1.

    Kahn proved this in 1994. The best known upper bound is f(n) <= 3n for large n. -/
def erdos21_theorem : Prop :=
  exists (C : Nat), C > 0 /  forall n : Nat, n >= 1 -> f n <= C * n

-- ============================================================
-- Helper lemmas about finite sets
-- ============================================================

-- ============================================================
-- Case n = 1: The trivial case
-- ============================================================

/-- The family F = {{0}} is intersecting (vacuously true for singletons). -/
lemma family1_intersecting : IsIntersectingFamily {{0}} := by
  intro A hA B hB hne
  simp only [Finset.mem_singleton] at hA hB
  subst hA hB
  contradiction

/-- F = {{0}} consists of 1-sets. -/
lemma family1_one_sets : ConsistsOfNSets {{0}} 1 := by
  intro A hA
  simp only [Finset.mem_singleton] at hA
  subst hA
  decide

/-- F = {{0}} has the covering property for n = 1.
    Any set S with |S| <= 0 (i.e., S is empty) is disjoint from {0}. -/
lemma family1_covering_property : HasCoveringProperty {{0}} 1 := by
  intro S hS
  have h : S.card <= 0 := by omega
  have hS_empty : S = 0 := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
  use {0}
  constructor
  . simp
  . simp [hS_empty]

/-- The family {{0}} is valid for n = 1. -/
lemma family1_valid : IsValidFamily {{0}} 1 :=
  (family1_one_sets, family1_intersecting, family1_covering_property)

/-- The family {{0}} has 1 element. -/
lemma family1_card : ({{0}} : Finset (Finset Nat)).card = 1 := by decide

/-- f(1) <= 1. -/
lemma f1_le : f 1 <= 1 := by
  unfold f
  apply Nat.sInf_le
  exact ({{0}}, family1_card, family1_valid)

/-- f(1) >= 1. Any valid family must have at least 1 member. -/
lemma f1_ge : f 1 >= 1 := by
  unfold f
  by_contra h
  rw [Nat.sInf_eq_zero] at h
  push_neg at h
  obtain (h | h) := h
  . obtain (F, hcard, hvalid) := h
    have : F.card = 0 := hcard
    have := hvalid.2.2 0 (by omega)
    obtain (A, hA, _) := this
    simp at hA
  . exact Nat.not_lt_zero 1 h

/-- f(1) = 1. -/
theorem f1 : f 1 = 1 := le_antisymm f1_le f1_ge

-- ============================================================
-- Case n = 2: f(2) = 3
-- ============================================================

/-- The family F = {{0,1}, {0,2}, {1,2}} is intersecting.
    Any two 2-sets from {0,1,2} must share at least one element. -/
lemma family2_intersecting : IsIntersectingFamily {{0,1}, {0,2}, {1,2}} := by
  intro A hA B hB hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  obtain rfl | rfl | rfl := hA <;>
  obtain rfl | rfl | rfl := hB <;>
  simp [Finset.Nonempty, Finset.mem_inter] <;> tauto

/-- F = {{0,1}, {0,2}, {1,2}} consists of 2-sets. -/
lemma family2_two_sets : ConsistsOfNSets {{0,1}, {0,2}, {1,2}} 2 := by
  intro A hA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  obtain rfl | rfl | rfl := hA <;> decide

/-- F = {{0,1}, {0,2}, {1,2}} has the covering property for n = 2.
    Any set S with |S| <= 1 is disjoint from some member of F. -/
lemma family2_covering_property : HasCoveringProperty {{0,1}, {0,2}, {1,2}} 2 := by
  intro S hS
  have hScard : S.card <= 1 := by omega
  by_cases hEmpty : S.card = 0
  . -- S = empty
    have hS_eq : S = 0 := Finset.card_eq_zero.mp hEmpty
    use {0, 1}
    constructor
    . simp
    . simp [hS_eq]
  . -- S has exactly one element
    have : S.card = 1 := by omega
    obtain (x, hx) := Finset.card_eq_one.mp this
    subst hx
    fin_cases x
    . use {1, 2}
      simp
    . use {0, 2}
      simp
    . use {0, 1}
      simp

/-- The family {{0,1}, {0,2}, {1,2}} is valid for n = 2. -/
lemma family2_valid : IsValidFamily {{0,1}, {0,2}, {1,2}} 2 :=
  (family2_two_sets, family2_intersecting, family2_covering_property)

/-- The family {{0,1}, {0,2}, {1,2}} has 3 elements. -/
lemma family2_card : ({{0,1}, {0,2}, {1,2}} : Finset (Finset Nat)).card = 3 := by decide

/-- f(2) <= 3. -/
lemma f2_le : f 2 <= 3 := by
  unfold f
  apply Nat.sInf_le
  exact ({{0,1}, {0,2}, {1,2}}, family2_card, family2_valid)

/-- No family of size 1 can satisfy the requirements for n=2.
    If F = {{a,b}} and S = {a}, then S intersect {a,b} = {a} is not empty.
    So covering property fails. -/
lemma no_family_size1_n2 (F : Finset (Finset Nat))
    (hcard : F.card = 1)
    (hnsets : ConsistsOfNSets F 2)
    (hinter : IsIntersectingFamily F)
    (hcover : HasCoveringProperty F 2) : False := by
  obtain (A, hA_unique) := Finset.card_eq_one.mp hcard
  subst F
  rw [Finset.eq_singleton_iff_unique_mem] at hA_unique
  obtain (hA_mem, hA_unique) := hA_unique
  have hAcard : A.card = 2 := hnsets A hA_mem
  rw [Finset.card_eq_two] at hAcard
  obtain (a, b, hne, heq) := hAcard
  subst heq
  have := hcover {a} (by omega)
  obtain (C, hC, hdisj) := this
  have hC_eq : C = {a, b} := hA_unique hC
  subst hC_eq
  simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hdisj
  exact hdisj.1 rfl

/-- No family of size 2 can satisfy the requirements for n=2.
    If F = {A, B} with A intersect B is not empty, and a in A intersect B,
    then S = {a} intersects both A and B. -/
lemma no_family_size2_n2 (F : Finset (Finset Nat))
    (hcard : F.card = 2)
    (hnsets : ConsistsOfNSets F 2)
    (hinter : IsIntersectingFamily F)
    (hcover : HasCoveringProperty F 2) : False := by
  rw [Finset.card_eq_two] at hcard
  obtain (A, B, hne, hF_eq) := hcard
  subst hF_eq
  have hAcard : A.card = 2 := hnsets A (by simp)
  have hBcard : B.card = 2 := hnsets B (by simp)
  have hinter' : (A intersection B).Nonempty := hinter A (by simp) B (by simp) hne
  obtain (a, ha) := hinter'
  simp only [Finset.mem_inter] at ha
  obtain (haA, haB) := ha
  have := hcover {a} (by omega)
  obtain (C, hC, hdisj) := this
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  obtain rfl | rfl := hC
  . simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hdisj
    exact hdisj.1 rfl
  . simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hdisj
    exact hdisj.1 rfl

/-- f(2) >= 3. -/
lemma f2_ge : f 2 >= 3 := by
  unfold f
  by_contra h
  rw [Nat.sInf_eq_zero] at h
  push_neg at h
  obtain (h | h) := h
  . obtain (m, hm, F, hcard, hvalid) := h
    interval_cases m
    . exact no_family_size1_n2 F (by omega) hvalid.1 hvalid.2.1 hvalid.2.2
    . exact no_family_size2_n2 F (by omega) hvalid.1 hvalid.2.1 hvalid.2.2
  . exact Nat.not_lt_zero 3 h

/-- f(2) = 3. -/
theorem f2 : f 2 = 3 := le_antisymm f2_le f2_ge

-- ============================================================
-- Case n = 3: f(3) = 6
-- ============================================================

/-- The Fano plane construction for n = 3.
    We use 6 lines from the Fano plane (projective plane of order 2).
    Each line has 3 points, and any two lines intersect. -/

def fanoFamily : Finset (Finset Nat) :=
  {{0,1,2}, {0,3,5}, {0,4,6}, {1,3,6}, {1,4,5}, {2,3,4}}

lemma fano_card : fanoFamily.card = 6 := by
  unfold fanoFamily
  decide

lemma fano_three_sets : ConsistsOfNSets fanoFamily 3 := by
  unfold fanoFamily
  intro A hA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hA <;> decide

lemma fano_intersecting : IsIntersectingFamily fanoFamily := by
  unfold fanoFamily
  intro A hA B hB hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hA <;>
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hB <;>
  simp [Finset.Nonempty, Finset.mem_inter] <;> tauto

lemma fano_covering_property : HasCoveringProperty fanoFamily 3 := by
  unfold fanoFamily
  intro S hS
  have hScard : S.card <= 2 := by omega
  by_cases hS0 : S.card = 0
  . -- S = empty
    have hS_eq : S = 0 := Finset.card_eq_zero.mp hS0
    use {0, 1, 2}
    constructor
    . simp
    . simp [hS_eq]
  . by_cases hS1 : S.card = 1
    . -- S has one element
      obtain (x, hx) := Finset.card_eq_one.mp hS1
      subst hx
      fin_cases x
      . use {1, 3, 6}
        simp
      . use {0, 3, 5}
        simp
      . use {0, 4, 6}
        simp
      . use {0, 1, 2}
        simp
      . use {0, 1, 2}
        simp
      . use {0, 1, 2}
        simp
      . use {0, 1, 2}
        simp
    . -- S has two elements
      have hS2 : S.card = 2 := by omega
      rw [Finset.card_eq_two] at hS2
      obtain (a, b, hne, heq) := hS2
      subst heq
      fin_cases a
      . fin_cases b
        . contradiction
        . use {0, 4, 6}
          simp
        . use {0, 3, 5}
          simp
        . use {0, 3, 5}
          simp
        . use {0, 3, 5}
          simp
        . use {0, 3, 5}
          simp
        . use {0, 1, 2}
          simp
      . fin_cases b
        . use {0, 4, 6}
          simp
        . contradiction
        . use {1, 4, 5}
          simp
        . use {1, 3, 6}
          simp
        . use {1, 3, 6}
          simp
        . use {1, 3, 6}
          simp
        . use {0, 1, 2}
          simp
      . fin_cases b
        . use {0, 4, 6}
          simp
        . use {1, 4, 5}
          simp
        . contradiction
        . use {2, 3, 4}
          simp
        . use {2, 3, 4}
          simp
        . use {2, 3, 4}
          simp
        . use {0, 1, 2}
          simp
      . fin_cases b
        . use {0, 3, 5}
          simp
        . use {1, 3, 6}
          simp
        . use {2, 3, 4}
          simp
        . contradiction
        . use {0, 4, 6}
          simp
        . use {0, 4, 6}
          simp
        . use {0, 1, 2}
          simp
      . fin_cases b
        . use {0, 3, 5}
          simp
        . use {1, 3, 6}
          simp
        . use {2, 3, 4}
          simp
        . use {0, 4, 6}
          simp
        . contradiction
        . use {1, 4, 5}
          simp
        . use {0, 1, 2}
          simp
      . fin_cases b
        . use {0, 3, 5}
          simp
        . use {1, 3, 6}
          simp
        . use {2, 3, 4}
          simp
        . use {0, 4, 6}
          simp
        . use {1, 4, 5}
          simp
        . contradiction
        . use {0, 1, 2}
          simp
      . fin_cases b
        . use {0, 1, 2}
          simp
        . use {0, 1, 2}
          simp
        . use {0, 1, 2}
          simp
        . use {0, 1, 2}
          simp
        . use {0, 1, 2}
          simp
        . use {0, 1, 2}
          simp
        . contradiction

/-- The Fano family is valid for n = 3. -/
lemma fano_valid : IsValidFamily fanoFamily 3 :=
  (fano_three_sets, fano_intersecting, fano_covering_property)

/-- f(3) <= 6. -/
lemma f3_le : f 3 <= 6 := by
  unfold f
  apply Nat.sInf_le
  exact (fanoFamily, fano_card, fano_valid)

-- Proving f(3) >= 6 would require showing no family of size <= 5 works.
-- This was proved by Tripathi (2014). The proof requires extensive case analysis.

-- ============================================================
-- Verified values summary
-- ============================================================

/-- Summary of verified values:
    f(1) = 1
    f(2) = 3
    f(3) <= 6 -/
theorem verified_bounds : f 1 = 1 /  f 2 = 3 /  f 3 <= 6 :=
  (f1, f2, f3_le)

-- ============================================================
-- General bounds and conjectures
-- ============================================================

/-- The Erdos-Lovasz lower bound: f(n) >= (8/3)n - 3.
    This is a deep result proved by Erdos and Lovasz (1975). -/
def erdos_lovasz_lower_bound : Prop :=
  forall n : Nat, n >= 1 -> f n >= (8 * n) / 3 - 3

/-- The conjectured optimal value: f(n) = 3n + O(1).
    Some believe this is the correct asymptotic. -/
def three_n_conjecture : Prop :=
  exists (C : Nat), forall n : Nat, n >= 1 -> f n <= 3 * n + C

-- ============================================================
-- Basic properties
-- ============================================================

/-- For n >= 1, f(n) >= 1. A valid family must have at least one member. -/
lemma f_pos (n : Nat) (hn : n >= 1) : f n >= 1 := by
  unfold f
  by_contra h
  rw [Nat.sInf_eq_zero] at h
  push_neg at h
  obtain (h | h) := h
  . obtain (F, hcard, hvalid) := h
    have := hvalid.2.2 0 (by omega)
    obtain (A, hA, _) := this
    have : F.card = 0 := hcard
    rw [Finset.card_eq_zero] at this
    subst this
    simp at hA
  . exact Nat.not_lt_zero 1 h

/-- f is positive for positive n. -/
theorem f_pos' (n : Nat) (hn : n >= 1) : f n >= 1 := f_pos n hn

end Erdos21
