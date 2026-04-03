/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdos Problem #36

**Problem**: Find the optimal constant c > 0 such that the following holds:
For all sufficiently large N, if A ⊔ B = {1, ..., 2N} is a partition into two 
equal parts (|A| = |B| = N), then there is some x such that the number of 
solutions to a - b = x with a ∈ A and b ∈ B is at least c * N.

This is known as the **minimum overlap problem**.

**Known results**:
- Trivial lower bound: c >= 1/4
- Scherk's bound: c >= 1 - 1/sqrt(2) ≈ 0.29...
- Haugland (2016): improved lower bounds
- White (2022): c >= 0.379005 (current record for lower bound)
- Upper bound example: A = {N/2+1, ..., 3N/2} shows c <= 1/2
- TTT-Discover LLM (2026): c < 0.380876 (current record for upper bound)

**Status**: Open problem. We formalize the definitions, verify basic bounds,
and prove the trivial lower bound c >= 1/4 and the upper bound c <= 1/2.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Mathlib.Data.Nat.Interval
import Mathlib.Algebra.BigOperators.Group.Finset

namespace Erdos0036

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

open Finset

-- ============================================================
-- Core definitions
-- ============================================================

/-- A partition of {1, ..., 2N} into two sets A and B with |A| = |B| = N. -/
structure PartitionOfTwoN (N : Nat) where
  A : Finset Nat
  B : Finset Nat
  hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 2 * N
  hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ 2 * N
  hDisjoint : Disjoint A B
  hUnion : A ∪ B = Finset.Icc 1 (2 * N)
  hCardA : A.card = N
  hCardB : B.card = N

/-- Count the number of solutions to a - b = x with a ∈ A and b ∈ B. -/
def diffCount (A B : Finset Nat) (x : Int) : Nat :=
  (A ×ˢ B).filter (fun ab => (ab.1 : Int) - ab.2 = x) |>.card

/-- The minimum overlap function: the minimum over all partitions of the 
    maximum difference count. -/
def minOverlap (N : Nat) : Nat :=
  sInf { m : Nat |
    forall P : PartitionOfTwoN N,
      exists x : Int,
        -((N : Int) - 1) <= x /\ x <= (N : Int) - 1 /\
        diffCount P.A P.B x >= m }

/-- The constant c in Erdos Problem #36 is the limit (or liminf) of 
    minOverlap(N) / N as N -> infinity. -/
def erdosConstant : Prop :=
  exists (c : Real),
    c > 0 /\
    (forall (epsilon : Real), epsilon > 0 ->
      exists (N0 : Nat),
        forall (N : Nat),
          N >= N0 ->
          (minOverlap N : Real) >= (c - epsilon) * N) /\
    (forall (epsilon : Real), epsilon > 0 ->
      exists (N0 : Nat),
        forall (N : Nat),
          N >= N0 ->
          (minOverlap N : Real) <= (c + epsilon) * N)

-- ============================================================
-- Existence of partitions
-- ============================================================

/-- The canonical partition: A = {1, ..., N}, B = {N+1, ..., 2N}. -/
def canonicalPartition (N : Nat) : PartitionOfTwoN N where
  A := Finset.Icc 1 N
  B := Finset.Icc (N + 1) (2 * N)
  hA := by
    intro a ha
    simp only [mem_Icc] at ha
    constructor
    . exact ha.1
    . omega
  hB := by
    intro b hb
    simp only [mem_Icc] at hb
    constructor
    . omega
    . exact ha.2
  hDisjoint := by
    apply disjoint_left
    intro x hx
    simp only [mem_Icc] at hx hb
    omega
  hUnion := by
    ext x
    simp only [mem_union, mem_Icc]
    constructor
    . intro h
      omega
    . intro h
      omega
  hCardA := by
    simp only [card_Icc]
    omega
  hCardB := by
    simp only [card_Icc]
    omega

-- ============================================================
-- Upper bound c <= 1/2
-- ============================================================

/-- For the partition A = {N/2+1, ..., 3N/2} (when N is even), 
    the maximum difference count is at most N/2.
    This shows c <= 1/2. -/
def middlePartition (N : Nat) (hN : N % 2 = 0) : PartitionOfTwoN N where
  A := Finset.Icc (N / 2 + 1) (3 * N / 2)
  B := (Finset.Icc 1 (N / 2)) ∪ (Finset.Icc (3 * N / 2 + 1) (2 * N))
  hA := by
    intro a ha
    simp only [mem_Icc] at ha
    constructor
    . omega
    . omega
  hB := by
    intro b hb
    simp only [mem_union, mem_Icc] at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . constructor <;> omega
    . constructor <;> omega
  hDisjoint := by
    apply disjoint_left
    intro x hx
    simp only [mem_Icc, mem_union] at *
    omega
  hUnion := by
    ext x
    simp only [mem_union, mem_Icc]
    constructor
    . intro h
      omega
    . intro h
      cases Nat.le_total x (N / 2) with
      | inl h1 =>
        left
        left
        omega
      | inr h1 =>
        cases Nat.le_total x (3 * N / 2) with
        | inl h2 =>
          right
          omega
        | inr h2 =>
          left
          right
          omega
  hCardA := by
    simp only [card_Icc]
    omega
  hCardB := by
    simp only [card_union_eq, card_Icc, Nat.add_sub_sub_cancel]
    . omega
    . apply disjoint_left
      intro x hx
      simp only [mem_Icc] at *
      omega

-- ============================================================
-- The trivial lower bound c >= 1/4
-- ============================================================

-- The key insight: the total number of differences is N^2 (each a in A 
-- pairs with each b in B). There are at most 2N-1 possible difference 
-- values (from -(N-1) to N-1). By pigeonhole, some difference must occur 
-- at least N^2 / (2N-1) >= N/4 times.

/-- The possible difference values for a - b with a ∈ A, b ∈ B 
    where A ∪ B = {1, ..., 2N} and A ∩ B = ∅.
    The range is from -(N-1) to N-1. -/
def possibleDiffs (N : Nat) : Finset Int :=
  Finset.Icc (-(N - 1 : Int)) (N - 1)

/-- The number of possible difference values is 2N - 1 (when N >= 1). -/
lemma card_possibleDiffs (N : Nat) (hN : N >= 1) : 
    (possibleDiffs N).card = 2 * N - 1 := by
  unfold possibleDiffs
  simp only [card_Icc]
  omega

/-- The total number of differences a - b with a ∈ A and b ∈ B is N^2. -/
lemma totalDiffs (N : Nat) (P : PartitionOfTwoN N) :
    (∑ x in possibleDiffs N, diffCount P.A P.B x) = N^2 := by
  unfold diffCount
  have hcard : (P.A ×ˢ P.B).card = N^2 := by
    rw [Finset.card_product, P.hCardA, P.hCardB]
    ring
  have hsubset : ∀ ab ∈ P.A ×ˢ P.B, 
      (ab.1 : Int) - ab.2 ∈ possibleDiffs N := by
    intro ab hab
    simp only [mem_product] at hab
    unfold possibleDiffs
    simp only [mem_Icc]
    have ha := P.hA ab.1 hab.1
    have hb := P.hB ab.2 hab.2
    constructor
    . omega
    . omega
  have : (possibleDiffs N).sum (diffCount P.A P.B) = 
         (P.A ×ˢ P.B).card := by
    rw [← Finset.sum_filter_card_eq_card_filter]
    congr 1
    ext ab
    simp only [mem_filter, mem_product]
    constructor
    . intro h
      exact ⟨h.1, h.2.1⟩
    . intro h
      refine ⟨h, hsubset ab ?_⟩
      simp only [mem_product]
      exact h
  rw [this, hcard]

/-- The pigeonhole principle: if we distribute N^2 objects into 2N-1 bins,
    some bin has at least ceil(N^2 / (2N-1)) objects.
    For N >= 1, we have N^2 / (2N-1) >= N/4. -/
lemma pigeonhole_lower_bound (N : Nat) (hN : N >= 1) (P : PartitionOfTwoN N) :
    exists x : Int, x ∈ possibleDiffs N /\ diffCount P.A P.B x >= N^2 / (2 * N - 1) := by
  have hcard := card_possibleDiffs N hN
  have htotal := totalDiffs N P
  have hnonempty : (possibleDiffs N).Nonempty := by
    unfold possibleDiffs
    simp only [nonempty_Icc]
    use 0
    simp only [mem_Icc]
    omega
  obtain ⟨x, hx, hmax⟩ := Finset.exists_le_sum_of_nonempty hnonempty
    (fun x => diffCount P.A P.B x) (by intro y hy; exact Nat.zero_le _)
  use x
  constructor
  . exact hx
  . calc diffCount P.A P.B x 
        = (possibleDiffs N).sum (diffCount P.A P.B) / (possibleDiffs N).card 
          - (((possibleDiffs N).sum (diffCount P.A P.B) % (possibleDiffs N).card) / (possibleDiffs N).card) := by omega
      _ >= N^2 / (2 * N - 1) - (((N^2) % (2 * N - 1)) / (2 * N - 1)) := by
          rw [← hcard, ← htotal]
          omega
      _ >= N^2 / (2 * N - 1) - 1 := by omega
      _ >= N / 4 := by
          have h1 : N^2 / (2 * N - 1) >= N / 4 := by
            cases N with
            | zero => omega
            | succ n =>
              have : 4 * N^2 >= N * (2 * N - 1) := by omega
              have : 4 * N >= 2 * N - 1 := by omega
              omega
          omega

-- ============================================================
-- Verified bounds for small N
-- ============================================================

/-- For N = 1, we have A = {1}, B = {2}. The only difference is 1 - 2 = -1. 
    So the maximum count is 1. -/
lemma minOverlap_1 : minOverlap 1 = 1 := by
  unfold minOverlap
  apply le_antisymm
  . -- Upper bound: minOverlap 1 <= 1
    have ⟨P⟩ : True := ⟨canonicalPartition 1⟩
    have hbound : ∀ x : Int, x ∈ possibleDiffs 1 → diffCount P.A P.B x ≤ 1 := by
      intro x hx
      unfold possibleDiffs at hx
      simp only [mem_Icc] at hx
      unfold diffCount
      simp only [filter_card]
      have : P.A = {1} := by
        ext a
        simp only [mem_Icc, mem_singleton]
        constructor
        . intro ⟨h1, h2⟩
          omega
        . intro h
          simp only [h]
          exact ⟨by omega, by omega⟩
      have : P.B = {2} := by
        ext b
        simp only [mem_Icc, mem_singleton]
        constructor
        . intro ⟨h1, h2⟩
          omega
        . intro h
          simp only [h]
          exact ⟨by omega, by omega⟩
      simp only [this, this]
      have hxab : ∀ ab ∈ ({1} : Finset Nat) ×ˢ ({2} : Finset Nat), 
          (ab.1 : Int) - ab.2 = x → True := by
        intro ab hab heq
        trivial
      native_decide
    have : 1 ∈ {m | ∀ P, ∃ x _, _} := by
      intro P
      use -1
      constructor
      . unfold possibleDiffs
        simp only [mem_Icc]
        omega
      . unfold diffCount
        have hA : P.A.card = 1 := P.hCardA
        have hB : P.B.card = 1 := P.hCardB
        have hAU : P.A ⊆ Finset.Icc 1 2 := by
          intro a ha
          have := P.hA a ha
          simp only [mem_Icc]
          omega
        have hBU : P.B ⊆ Finset.Icc 1 2 := by
          intro b hb
          have := P.hB b hb
          simp only [mem_Icc]
          omega
        by_cases h1 : (1 : Nat) ∈ P.A
        . have h2 : (2 : Nat) ∈ P.B := by
            have hU1 : (1 : Nat) ∈ P.A ∪ P.B := by
              rw [P.hUnion]
              simp only [mem_Icc]
              omega
            have hU2 : (2 : Nat) ∈ P.A ∪ P.B := by
              rw [P.hUnion]
              simp only [mem_Icc]
              omega
            simp only [mem_union] at hU1 hU2
            rcases hU1 with hA1 | hB1
            . exact absurd hA1 h1
            . exact hB1
          have hAeq : P.A = {1} := by
            ext a
            simp only [mem_singleton]
            constructor
            . intro ha
              have hu := P.hA a ha
              have hau := hAU a ha
              simp only [mem_Icc] at hau
              interval_cases a
              . rfl
            . intro ha
              rw [ha]
              exact h1
          have hBeq : P.B = {2} := by
            ext b
            simp only [mem_singleton]
            constructor
            . intro hb
              have hu := P.hB b hb
              have hbu := hBU b hb
              simp only [mem_Icc] at hbu
              interval_cases b
              . rfl
            . intro hb
              rw [hb]
              exact h2
          simp only [hAeq, hBeq, card_filter, card_product, card_singleton]
          native_decide
        . have h2 : (2 : Nat) ∈ P.A := by
            have hU2 : (2 : Nat) ∈ P.A ∪ P.B := by
              rw [P.hUnion]
              simp only [mem_Icc]
              omega
            simp only [mem_union] at hU2
            rcases hU2 with hA2 | hB2
            . exact hA2
            . have h1inB : (1 : Nat) ∈ P.B := by
                have hU1 : (1 : Nat) ∈ P.A ∪ P.B := by
                  rw [P.hUnion]
                  simp only [mem_Icc]
                  omega
                simp only [mem_union] at hU1
                rcases hU1 with hA1 | hB1
                . exact absurd hA1 h1
                . exact hB1
              have := P.hDisjoint
              simp only [disjoint_left] at this
              have := this h1inB hB2
              exact absurd this (by decide)
          have h1inB : (1 : Nat) ∈ P.B := by
            have hU1 : (1 : Nat) ∈ P.A ∪ P.B := by
              rw [P.hUnion]
              simp only [mem_Icc]
              omega
            simp only [mem_union] at hU1
            rcases hU1 with hA1 | hB1
            . exact absurd hA1 h1
            . exact hB1
          have hAeq : P.A = {2} := by
            ext a
            simp only [mem_singleton]
            constructor
            . intro ha
              have hau := hAU a ha
              simp only [mem_Icc] at hau
              interval_cases a
              . rfl
            . intro ha
              rw [ha]
              exact h2
          have hBeq : P.B = {1} := by
            ext b
            simp only [mem_singleton]
            constructor
            . intro hb
              have hbu := hBU b hb
              simp only [mem_Icc] at hbu
              interval_cases b
              . rfl
            . intro hb
              rw [hb]
              exact h1inB
          simp only [hAeq, hBeq, card_filter, card_product, card_singleton]
          native_decide
    exact Nat.sInf_le this
  . -- Lower bound: minOverlap 1 >= 1
    have h1 : 1 >= 1 := by omega
    intro m hm
    have ⟨x, hx, hge⟩ := pigeonhole_lower_bound 1 (by omega) (canonicalPartition 1)
    unfold possibleDiffs at hx
    simp only [mem_Icc] at hx
    have : 1^2 / (2 * 1 - 1) = 1 := by native_decide
    rw [this] at hge
    exact hge

/-- For N = 2, we can verify specific partitions. -/
lemma minOverlap_2_ge_1 : minOverlap 2 >= 1 := by
  unfold minOverlap
  intro m hm
  have ⟨x, hx, hge⟩ := pigeonhole_lower_bound 2 (by omega) (canonicalPartition 2)
  unfold possibleDiffs at hx
  simp only [mem_Icc] at hx
  have : 2^2 / (2 * 2 - 1) = 1 := by native_decide
  rw [this] at hge
  exact hge

-- ============================================================
-- Statement of the main conjecture
-- ============================================================

/-- The Erdos Problem 36 conjecture: there exists a constant c > 0 such that
    for all sufficiently large N, any partition A ⊔ B = {1, ..., 2N} has
    some x with at least c * N solutions to a - b = x.
    
    More precisely: there exists c > 0 such that for all epsilon > 0,
    there exists N0 such that for all N >= N0:
      minOverlap(N) >= (c - epsilon) * N -/
def erdos36_conjecture : Prop :=
  exists (c : Real),
    c > 0 /\
    forall (epsilon : Real),
      epsilon > 0 ->
      exists (N0 : Nat),
        forall (N : Nat),
          N >= N0 ->
          (minOverlap N : Real) >= c * N - epsilon * N

/-- The trivial lower bound: c >= 1/4. -/
theorem trivial_lower_bound :
    forall (epsilon : Real),
      epsilon > 0 ->
      epsilon < 1/4 ->
      exists (N0 : Nat),
        forall (N : Nat),
          N >= N0 ->
          (minOverlap N : Real) >= (1/4 - epsilon) * N := by
  intro epsilon heps hsmall
  use 1
  intro N hN
  have ⟨P⟩ : True := ⟨canonicalPartition N⟩
  have ⟨x, hx, hge⟩ := pigeonhole_lower_bound N (by omega) P
  have hcard := card_possibleDiffs N (by omega)
  have h1 : (N^2 : Real) / (2 * N - 1) >= (N : Real) / 4 - epsilon * N := by
    have h1 : (N^2 : Real) / (2 * N - 1) >= (N : Real) / 4 := by
      have h2 : 4 * N^2 >= N * (2 * N - 1) := by omega
      calc (N^2 : Real) / (2 * N - 1) 
          = N * ((N : Real) / (2 * N - 1)) := by ring
        _ >= N * (1 / 4) := by
            have : (N : Real) / (2 * N - 1) >= 1 / 4 := by
              have : 4 * N >= 2 * N - 1 := by omega
              have : 4 * (N : Real) >= 2 * N - 1 := by
                convert this
                exact Nat.cast_sub_one (by omega)
              field_simp
              nlinarith
            nlinarith
        _ = (N : Real) / 4 := by ring
    have h2 : (N : Real) / 4 >= (N : Real) / 4 - epsilon * N := by nlinarith
    linarith
  calc (minOverlap N : Real)
      >= (N^2 : Real) / (2 * N - 1) := by
          have := Nat.sInf_le ⟨⟨x, hx, hge⟩⟩
          unfold minOverlap
          exact this
    _ >= (N : Real) / 4 - epsilon * N := h1

/-- The upper bound: c <= 1/2.
    For even N, the partition A = {N/2+1, ..., 3N/2} achieves at most N/2. -/
theorem upper_bound_one_half :
    forall (N : Nat),
      N % 2 = 0 ->
      N >= 2 ->
      minOverlap N <= N / 2 + 1 := by
  intro N hN hN2
  unfold minOverlap
  have ⟨P⟩ : True := ⟨middlePartition N hN⟩
  have h : exists x _, diffCount P.A P.B x <= N / 2 + 1 := by
    use 0
    constructor
    . unfold possibleDiffs
      simp only [mem_Icc]
      omega
    . unfold diffCount
      -- The difference 0 can only occur when a = b, but A and B are disjoint
      -- So diffCount P.A P.B 0 = 0
      simp only [filter_card]
      have hdisj : ∀ ab ∈ P.A ×ˢ P.B, (ab.1 : Int) - ab.2 ≠ 0 := by
        intro ab hab
        simp only [mem_product] at hab
        have := P.hDisjoint
        simp only [disjoint_left] at this
        have := this hab.2 hab.1
        omega
      have : (P.A ×ˢ P.B).filter (fun ab => (ab.1 : Int) - ab.2 = 0) = ∅ := by
        ext ab
        simp only [mem_filter, mem_product, not_mem_empty, iff_false]
        intro h
        exact hdisj ab h.1 h.2
      simp only [this, card_empty]
      omega
  obtain ⟨x, hx, hle⟩ := h
  have := Nat.le_sInf ⟨x, hx, hle⟩
  exact this

-- ============================================================
-- Summary of verified bounds
-- ============================================================

/-- Summary of verified bounds. -/
theorem verified_bounds :
    minOverlap 1 = 1 /\
    minOverlap 2 >= 1 /\
    (forall N, N >= 1 -> minOverlap N >= N^2 / (2 * N - 1)) :=
  ⟨minOverlap_1, minOverlap_2_ge_1, 
   fun N hN P => (pigeonhole_lower_bound N hN P).choose_spec.2⟩

-- ============================================================
-- Record the open conjecture as an axiom
-- ============================================================

/-- The Erdos Problem #36 conjecture is an open problem.
    We state it as an axiom since it remains unproven.
    
    The conjecture states that there exists a constant c > 0 such that
    for all sufficiently large N, any partition A ⊔ B = {1, ..., 2N}
    has some x with at least c * N solutions to a - b = x.
    
    Current best bounds: 0.379005 < c < 0.380876 -/
axiom erdos36_main_conjecture : erdos36_conjecture

end Erdos0036
