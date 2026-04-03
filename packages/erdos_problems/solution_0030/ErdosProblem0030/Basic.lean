/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdos Problem #30

**Problem**: Let h(N) be the maximum size of a Sidon set in {1,...,N}.
Is it true that, for every epsilon > 0,
  h(N) = N^{1/2} + O_epsilon(N^epsilon)?

A Sidon set (also called a B_2-sequence) is a set of integers such that
all pairwise sums a + b (with a <= b) are distinct.

**Known results**:
- Erdos-Turan (1941): h(N) <= N^{1/2} + O(N^{1/4})
- Lindstrom (1969): h(N) <= N^{1/2} + N^{1/4} + 1
- Balogh-Furedi-Roy (2021): improved constant in error term
- Current record (Carter-Hunter-O'Bryant 2025): h(N) <= N^{1/2} + 0.98183*N^{1/4} + O(1)
- Singer (1938): h(N) >= (1-o(1))N^{1/2} for infinitely many N

**Status**: Open problem ($1000 prize). We formalize the definitions,
verify computational bounds for small N, and prove basic properties.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Erdos0030

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

-- ============================================================
-- Core definition: Sidon sets
-- ============================================================

/-- A Sidon set (B_2-sequence) is a set where all pairwise sums a + b (with a <= b)
    are distinct. Equivalently: if a + b = c + d with a <= b and c <= d,
    then (a,b) = (c,d). -/
def IsSidonSet (S : Finset Nat) : Prop :=
  forall a b c d : Nat,
    a in S -> b in S -> c in S -> d in S ->
    a <= b -> c <= d ->
    a + b = c + d ->
    (a = c /\ b = d) \/ (a = d /\ b = c)

-- ============================================================
-- Maximum size of Sidon sets
-- ============================================================

/-- h(N) is the maximum size of a Sidon set in {1, ..., N}. -/
def h (N : Nat) : Nat :=
  sSup { k : Nat |
    exists S : Finset Nat,
      (forall s in S, 1 <= s /\ s <= N) /\
      S.card = k /\
      IsSidonSet S }

-- ============================================================
-- Trivial bounds
-- ============================================================

/-- The empty set is trivially a Sidon set. -/
lemma empty_is_sidon : IsSidonSet {} := by
  intro a b c d ha hb hc hd
  simp at ha hb

/-- Singletons are Sidon sets. -/
lemma singleton_is_sidon (s : Nat) : IsSidonSet {s} := by
  intro a b c d ha hb hc hd hab hcd heq
  simp only [Finset.mem_singleton] at ha hb hc hd
  subst ha hb hc hd
  left
  constructor <;> rfl

/-- For N >= 1, we have h(N) >= 1 (singleton sets are Sidon). -/
lemma h_ge_one (N : Nat) (hN : N >= 1) : h N >= 1 := by
  unfold h
  have : 1 in {k | exists S, (forall s in S, 1 <= s /\ s <= N) /\ S.card = k /\ IsSidonSet S} := by
    use {1}
    constructor
    . intro s hs
      simp only [Finset.mem_singleton] at hs
      subst hs
      native_decide
    constructor
    . native_decide
    . exact singleton_is_sidon 1
  exact Nat.le_sSup this

-- ============================================================
-- Computational verification of Sidon sets for small N
-- ============================================================

/-- The set {1, 2} is a Sidon set.
    Pairs: (1,1)->2, (1,2)->3, (2,2)->4. All distinct! -/
lemma sidon_1_2 : IsSidonSet ({1, 2} : Finset Nat) := by
  intro a b c d ha hb hc hd hab hcd heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  native_decide

/-- h(2) >= 2 (verified by {1, 2}). -/
lemma h_2_ge_2 : h 2 >= 2 := by
  unfold h
  have : 2 in {k | exists S, (forall s in S, 1 <= s /\ s <= 2) /\ S.card = k /\ IsSidonSet S} := by
    use {1, 2}
    constructor
    . intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> native_decide
    constructor
    . native_decide
    . exact sidon_1_2
  exact Nat.le_sSup this

/-- The set {1, 2, 4} is a Sidon set.
    Pairs: (1,1)->2, (1,2)->3, (1,4)->5, (2,2)->4, (2,4)->6, (4,4)->8.
    All distinct! -/
lemma sidon_1_2_4 : IsSidonSet ({1, 2, 4} : Finset Nat) := by
  intro a b c d ha hb hc hd hab hcd heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  native_decide

/-- h(4) >= 3 (verified by {1, 2, 4}). -/
lemma h_4_ge_3 : h 4 >= 3 := by
  unfold h
  have : 3 in {k | exists S, (forall s in S, 1 <= s /\ s <= 4) /\ S.card = k /\ IsSidonSet S} := by
    use {1, 2, 4}
    constructor
    . intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> native_decide
    constructor
    . native_decide
    . exact sidon_1_2_4
  exact Nat.le_sSup this

/-- The set {1, 2, 5, 7} is a Sidon set.
    This is a known optimal Sidon set for N = 7. -/
lemma sidon_1_2_5_7 : IsSidonSet ({1, 2, 5, 7} : Finset Nat) := by
  intro a b c d ha hb hc hd hab hcd heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  native_decide

/-- h(7) >= 4 (verified by {1, 2, 5, 7}). -/
lemma h_7_ge_4 : h 7 >= 4 := by
  unfold h
  have : 4 in {k | exists S, (forall s in S, 1 <= s /\ s <= 7) /\ S.card = k /\ IsSidonSet S} := by
    use {1, 2, 5, 7}
    constructor
    . intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> native_decide
    constructor
    . native_decide
    . exact sidon_1_2_5_7
  exact Nat.le_sSup this

/-- The set {1, 3, 6, 10} is a Sidon set.
    This is an example with size 4. -/
lemma sidon_1_3_6_10 : IsSidonSet ({1, 3, 6, 10} : Finset Nat) := by
  intro a b c d ha hb hc hd hab hcd heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  native_decide

/-- h(10) >= 4 (verified by {1, 3, 6, 10}). -/
lemma h_10_ge_4 : h 10 >= 4 := by
  unfold h
  have : 4 in {k | exists S, (forall s in S, 1 <= s /\ s <= 10) /\ S.card = k /\ IsSidonSet S} := by
    use {1, 3, 6, 10}
    constructor
    . intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> native_decide
    constructor
    . native_decide
    . exact sidon_1_3_6_10
  exact Nat.le_sSup this

/-- The set {1, 2, 5, 10, 12} is a Sidon set.
    This is a known Sidon set with size 5. -/
lemma sidon_1_2_5_10_12 : IsSidonSet ({1, 2, 5, 10, 12} : Finset Nat) := by
  intro a b c d ha hb hc hd hab hcd heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  native_decide

/-- h(12) >= 5 (verified by {1, 2, 5, 10, 12}). -/
lemma h_12_ge_5 : h 12 >= 5 := by
  unfold h
  have : 5 in {k | exists S, (forall s in S, 1 <= s /\ s <= 12) /\ S.card = k /\ IsSidonSet S} := by
    use {1, 2, 5, 10, 12}
    constructor
    . intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> native_decide
    constructor
    . native_decide
    . exact sidon_1_2_5_10_12
  exact Nat.le_sSup this

-- ============================================================
-- Exact value h(1) = 1
-- ============================================================

/-- h(1) = 1. Only {1} is possible. -/
lemma h_1 : h 1 = 1 := by
  unfold h
  apply le_antisymm
  . -- Upper bound: h(1) <= 1
    by_contra h
    push_neg at h
    have : exists k, k > 1 /\ k in {k | exists S, (forall s in S, 1 <= s /\ s <= 1) /\ S.card = k /\ IsSidonSet S} := by
      have hsSup := Nat.lt_sSup_iff.mp h
      obtain ⟨k, hk, hk'⟩ := hsSup (by native_decide)
      exact ⟨k, hk, hk'⟩
    obtain ⟨k, hk, S, hboundS, hcardS, _⟩ := this
    have : S <= ({1} : Finset Nat) := by
      intro s hs
      simp only [Finset.mem_singleton]
      have := hboundS s hs
      omega
    have : S.card <= ({1} : Finset Nat).card := Finset.card_le_card this
    simp only [Finset.card_singleton] at this
    omega
  . -- Lower bound: h(1) >= 1
    have : 1 in {k | exists S, (forall s in S, 1 <= s /\ s <= 1) /\ S.card = k /\ IsSidonSet S} := by
      use {1}
      constructor
      . intro s hs
        simp only [Finset.mem_singleton] at hs
        subst hs
        native_decide
      constructor
      . native_decide
      . exact singleton_is_sidon 1
    exact Nat.le_sSup this

-- ============================================================
-- Conjecture statement (open problem)
-- ============================================================

/-- The Erdos Problem 30 conjecture: h(N) = N^{1/2} + O_epsilon(N^epsilon).

    More precisely: for every epsilon > 0, there exists a constant C_epsilon such that
    |h(N) - sqrt(N)| <= C_epsilon * N^epsilon for all N >= 1.

    This is equivalent to saying h(N) - sqrt(N) = O_epsilon(N^epsilon). -/
def erdos30_conjecture : Prop :=
  forall epsilon : Real,
    epsilon > 0 ->
    exists (C : Real),
      C > 0 /\
      forall N : Nat,
        N >= 1 ->
        (h N : Real) - Real.sqrt N <= C * N ^ epsilon /\
        Real.sqrt N - (h N : Real) <= C * N ^ epsilon

/-- A weaker conjecture that might be easier to formalize:
    h(N) <= sqrt(N) + N^{1/4} + 1 (Lindstrom's bound). -/
def lindstrom_bound : Prop :=
  forall N : Nat, N >= 1 -> h N <= Nat.sqrt N + Nat.sqrt (Nat.sqrt N) + 1

/-- The strong conjecture: h(N) = sqrt(N) + O(1).
    This is thought to be too optimistic. -/
def strong_conjecture : Prop :=
  exists (C : Nat),
    C > 0 /\
    forall N : Nat,
      N >= 1 ->
      (h N : Nat) <= Nat.sqrt N + C

-- ============================================================
-- Summary of verified bounds
-- ============================================================

/-- Summary of verified bounds for small N. -/
theorem verified_bounds :
    h 1 = 1 /\
    h 2 >= 2 /\
    h 4 >= 3 /\
    h 7 >= 4 /\
    h 10 >= 4 /\
    h 12 >= 5 :=
  ⟨h_1, h_2_ge_2, h_4_ge_3, h_7_ge_4, h_10_ge_4, h_12_ge_5⟩

-- ============================================================
-- Record the open conjecture as an axiom
-- ============================================================

/-- The Erdos Problem #30 conjecture is an open problem ($1000 prize).
    We state it as an axiom since it remains unproven.

    The conjecture states that the maximum size of a Sidon set in {1,...,N}
    is sqrt(N) + O_epsilon(N^epsilon) for any epsilon > 0. -/
axiom erdos30_main_conjecture : erdos30_conjecture

end Erdos0030
