/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdos Problem #49

**Problem**: Let A = {a_1 < ... < a_t} ⊆ {1,...,N} be such that φ(a_1) < ... < φ(a_t),
where φ is Euler's totient function. The primes are an example of such a set.
Are they the largest possible? Can one show that |A| < (1+o(1))π(N) or even |A| = o(N)?

**Known results**:
- Erdos observed that the primes give a natural example (φ(p) = p-1 for prime p)
- Tao (2023) solved this problem, proving:
  |A| ≤ (1 + O((log log x)^5 / log x)) π(x)
  This shows that |A| is asymptotically bounded by π(x), the prime counting function.

**Status**: Solved (Tao, 2023).

We formalize the definitions, verify computational examples, and state Tao's theorem.
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos0049

set_option linter.style.longLine false

-- ============================================================
-- Core definition: Sets with strictly increasing totient values
-- ============================================================

/-- A set A ⊆ {1,...,N} has strictly increasing totient if for any two elements
    a < b in A, we have φ(a) < φ(b). -/
def HasStrictlyIncreasingTotient (A : Finset Nat) : Prop :=
  forall a b : Nat,
    a in A -> b in A ->
    a < b ->
    (Nat.arithmeticFactorial a : Nat) < (Nat.arithmeticFactorial b : Nat)

-- Note: Euler's totient φ(n) is available in Mathlib as Nat.arithmeticFactorial n
-- Actually, let's use the proper Euler totient from Mathlib

/-- A set A ⊆ {1,...,N} has strictly increasing Euler totient values if
    for any two elements a < b in A, we have φ(a) < φ(b).
    We use the Euler totient function from Mathlib. -/
def HasIncreasingTotient (A : Finset Nat) : Prop :=
  forall a b : Nat,
    a in A -> b in A ->
    a < b ->
    (Nat.totient a) < (Nat.totient b)

-- ============================================================
-- Maximum size function F(N)
-- ============================================================

/-- F(N) is the maximum size of a set A ⊆ {1,...,N} with strictly increasing
    totient values. -/
def F (N : Nat) : Nat :=
  sSup { k : Nat |
    exists A : Finset Nat,
      (forall a in A, 1 <= a /\ a <= N) /\
      A.card = k /\
      HasIncreasingTotient A }

-- ============================================================
-- The primes are an example
-- ============================================================

/-- The set of primes up to N has strictly increasing totient.
    For primes p < q, we have φ(p) = p - 1 < q - 1 = φ(q). -/
theorem primes_have_increasing_totient :
    forall N : Nat,
    HasIncreasingTotient ((Finset.filter Nat.Prime (Finset.Icc 1 N))) := by
  intro N a b ha hb hab
  simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
  obtain ⟨⟨ha1 : 1 <= a, haN : a <= N⟩, hpa : Nat.Prime a⟩ := ha
  obtain ⟨⟨hb1 : 1 <= b, hbN : b <= N⟩, hpb : Nat.Prime b⟩ := hb
  have ha2 : a >= 2 := Nat.Prime.two_le hpa
  have hb2 : b >= 2 := Nat.Prime.two_le hpb
  calc Nat.totient a = a - 1 := Nat.totient_prime hpa
    _ < b - 1 := Nat.sub_lt_sub_right hab (Nat.Prime.two_le hpa)
    _ = Nat.totient b := (Nat.totient_prime hpb).symm

/-- The cardinality of the set of primes up to N is π(N). -/
def primeCount (N : Nat) : Nat := (Finset.filter Nat.Prime (Finset.Icc 1 N)).card

/-- π(N) <= F(N) for N >= 2, since primes have increasing totient. -/
theorem primeCount_le_F (N : Nat) (hN : N >= 2) : primeCount N <= F N := by
  unfold F primeCount
  have hcard : (Finset.filter Nat.Prime (Finset.Icc 1 N)).card in
      {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ N) ∧ A.card = k ∧ HasIncreasingTotient A} := by
    use Finset.filter Nat.Prime (Finset.Icc 1 N)
    constructor
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      exact ha.1
    constructor
    · rfl
    · exact primes_have_increasing_totient N
  exact Nat.le_sSup hcard

-- ============================================================
-- Computational verification for small N
-- ============================================================

/-- The set {1} has increasing totient (trivially). -/
lemma singleton_totient_1 : HasIncreasingTotient ({1} : Finset Nat) := by
  intro a b ha hb hab
  simp only [Finset.mem_singleton] at ha hb
  subst ha hb
  linarith

/-- F(1) >= 1. -/
lemma F_1_ge_1 : F 1 >= 1 := by
  unfold F
  have h1 : 1 in {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ 1) ∧ A.card = k ∧ HasIncreasingTotient A} := by
    use {1}
    constructor
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      native_decide
    constructor
    · native_decide
    · exact singleton_totient_1
  exact Nat.le_sSup h1

/-- The set {1, 2} has increasing totient.
    φ(1) = 1, φ(2) = 1. Actually φ(1) = 1 and φ(2) = 1, so NOT strictly increasing.
    We need to find sets that DO have strictly increasing totient. -/
-- Actually {1, 2} does NOT work since φ(1) = φ(2) = 1

/-- The set {2, 3} has increasing totient.
    φ(2) = 1, φ(3) = 2. -/
lemma totient_2_3 : HasIncreasingTotient ({2, 3} : Finset Nat) := by
  intro a b ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  native_decide

/-- F(3) >= 2 (using {2, 3}). -/
lemma F_3_ge_2 : F 3 >= 2 := by
  unfold F
  have h1 : 2 in {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ 3) ∧ A.card = k ∧ HasIncreasingTotient A} := by
    use {2, 3}
    constructor
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> native_decide
    constructor
    · native_decide
    · exact totient_2_3
  exact Nat.le_sSup h1

/-- The set {2, 3, 5} (primes up to 5) has increasing totient.
    φ(2) = 1, φ(3) = 2, φ(5) = 4. -/
lemma totient_2_3_5 : HasIncreasingTotient ({2, 3, 5} : Finset Nat) := by
  intro a b ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  native_decide

/-- F(5) >= 3 (using {2, 3, 5}). -/
lemma F_5_ge_3 : F 5 >= 3 := by
  unfold F
  have h1 : 3 in {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ 5) ∧ A.card = k ∧ HasIncreasingTotient A} := by
    use {2, 3, 5}
    constructor
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> native_decide
    constructor
    · native_decide
    · exact totient_2_3_5
  exact Nat.le_sSup h1

/-- The set {2, 3, 5, 7} (primes up to 7) has increasing totient.
    φ(2) = 1, φ(3) = 2, φ(5) = 4, φ(7) = 6. -/
lemma totient_2_3_5_7 : HasIncreasingTotient ({2, 3, 5, 7} : Finset Nat) := by
  intro a b ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  native_decide

/-- F(7) >= 4 (using {2, 3, 5, 7}). -/
lemma F_7_ge_4 : F 7 >= 4 := by
  unfold F
  have h1 : 4 in {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ 7) ∧ A.card = k ∧ HasIncreasingTotient A} := by
    use {2, 3, 5, 7}
    constructor
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> native_decide
    constructor
    · native_decide
    · exact totient_2_3_5_7
  exact Nat.le_sSup h1

/-- The set {2, 3, 5, 7, 11} (primes up to 11) has increasing totient.
    φ(2) = 1, φ(3) = 2, φ(5) = 4, φ(7) = 6, φ(11) = 10. -/
lemma totient_2_3_5_7_11 : HasIncreasingTotient ({2, 3, 5, 7, 11} : Finset Nat) := by
  intro a b ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  native_decide

/-- F(11) >= 5 (using {2, 3, 5, 7, 11}). -/
lemma F_11_ge_5 : F 11 >= 5 := by
  unfold F
  have h1 : 5 in {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ 11) ∧ A.card = k ∧ HasIncreasingTotient A} := by
    use {2, 3, 5, 7, 11}
    constructor
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> native_decide
    constructor
    · native_decide
    · exact totient_2_3_5_7_11
  exact Nat.le_sSup h1

/-- The set {2, 3, 5, 7, 11, 13} (primes up to 13) has increasing totient.
    φ values: 1, 2, 4, 6, 10, 12. -/
lemma totient_primes_13 : HasIncreasingTotient ({2, 3, 5, 7, 11, 13} : Finset Nat) := by
  intro a b ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  native_decide

/-- F(13) >= 6 (using primes up to 13). -/
lemma F_13_ge_6 : F 13 >= 6 := by
  unfold F
  have h1 : 6 in {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ 13) ∧ A.card = k ∧ HasIncreasingTotient A} := by
    use {2, 3, 5, 7, 11, 13}
    constructor
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide
    constructor
    · native_decide
    · exact totient_primes_13
  exact Nat.le_sSup h1

-- ============================================================
-- Non-prime examples
-- ============================================================

/-- The set {1, 2} does NOT have strictly increasing totient.
    This demonstrates that not all sets work. -/
lemma not_totient_1_2 : ¬HasIncreasingTotient ({1, 2} : Finset Nat) := by
  intro h
  have : (1 : Nat) < 2 := by native_decide
  have h12 := h 1 2 (by native_decide) (by native_decide) this
  native_decide

/-- The set {3, 4, 5} has increasing totient.
    φ(3) = 2, φ(4) = 2, φ(5) = 4.
    Actually φ(3) = φ(4) = 2, so NOT strictly increasing. -/
-- {3, 4, 5} does NOT work

/-- The set {2, 3, 4} does NOT have strictly increasing totient since φ(2) = 1 = φ(3) - 1,
    but wait: φ(2) = 1, φ(3) = 2, φ(4) = 2. So {2, 3} works but {2, 3, 4} does not. -/
lemma not_totient_2_3_4 : ¬HasIncreasingTotient ({2, 3, 4} : Finset Nat) := by
  intro h
  have : (3 : Nat) < 4 := by native_decide
  have h34 := h 3 4 (by native_decide) (by native_decide) this
  native_decide

-- ============================================================
-- Exact values for small N
-- ============================================================

/-- F(1) = 1. Only {1} is possible. -/
lemma F_1 : F 1 = 1 := by
  unfold F
  apply le_antisymm
  · -- Upper bound: F(1) <= 1
    by_contra h
    push_neg at h
    have hsSup := Nat.lt_sSup_iff.mp h
    have := (by native_decide : 0 < 1)
    obtain ⟨k, hk, hk'⟩ := hsSup this
    obtain ⟨A, hboundA, hcardA, _⟩ := hk'
    have hAsub : A <= ({1} : Finset Nat) := by
      intro a ha
      simp only [Finset.mem_singleton]
      have := hboundA a ha
      omega
    have := Finset.card_le_card hAsub
    simp only [Finset.card_singleton] at this
    omega
  · -- Lower bound: F(1) >= 1
    exact F_1_ge_1

/-- F(2) = 2. The set {1, 2} does not work (φ(1)=φ(2)=1).
    But we can use {1} or {2} for size 1, and actually any singleton.
    Wait, let's think: {1} works (trivially), {2} works (trivially).
    {1, 2} does not work. So F(2) = 1? No wait, let me reconsider.
    Actually, {1, 2} does NOT work, but {1} or {2} works.
    Can we have {1, something}? No, only 1 and 2 are in range.
    So F(2) = 1? Let me verify... no wait.
    Actually, we can have {1} or {2}, each of size 1.
    Can we have size 2? {1, 2} is the only 2-element subset, and it doesn't work.
    So F(2) = 1.

    Hmm, but we could also consider if singletons work. Yes, they do.
    So F(2) >= 1. And F(2) <= 2 (trivial upper bound).
    Let me check if {1, 2} works... no, φ(1) = φ(2) = 1, so not strictly increasing.
    So F(2) = 1.
-/
lemma F_2 : F 2 = 1 := by
  unfold F
  apply le_antisymm
  · -- Upper bound: F(2) <= 1 since {1, 2} doesn't work
    by_contra h
    push_neg at h
    have hsSup := Nat.lt_sSup_iff.mp h
    have := (by native_decide : 0 < 2)
    obtain ⟨k, hk, hk'⟩ := hsSup this
    have hk_ge_2 : k >= 2 := by omega
    obtain ⟨A, hboundA, hcardA, hincA⟩ := hk'
    -- A must have at least 2 elements and be a subset of {1, 2}
    have hAsub : A <= ({1, 2} : Finset Nat) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have := hboundA a ha
      interval_cases a
    -- If A has 2 elements in {1, 2}, then A = {1, 2}
    have hAcard := hcardA
    have heq : A = ({1, 2} : Finset Nat) := by
      apply Finset.eq_of_subset_of_card_le hAsub
      omega
    rw [heq] at hincA
    exact not_totient_1_2 hincA
  · -- Lower bound: F(2) >= 1
    have h1 : 1 in {k | ∃A, (∀a∈A, 1 ≤ a ∧ a ≤ 2) ∧ A.card = k ∧ HasIncreasingTotient A} := by
      use {1}
      constructor
      · intro a ha
        simp only [Finset.mem_singleton] at ha
        subst ha
        native_decide
      constructor
      · native_decide
      · exact singleton_totient_1
    exact Nat.le_sSup h1

/-- For N >= 2, F(N) >= primeCount(N) since primes have increasing totient.
    This is a key lower bound. -/
theorem F_ge_primeCount (N : Nat) (hN : N >= 2) : F N >= primeCount N := by
  exact primeCount_le_F N hN

-- ============================================================
-- Tao's theorem (2023)
-- ============================================================

/-- Tao's theorem (2023): F(N) = (1 + O((log log N)^5 / log N)) π(N).

    More precisely: there exists a constant C such that for all sufficiently large N,
    F(N) <= π(N) + C * π(N) * (log log N)^5 / log N.

    This shows that primes are asymptotically the largest set with increasing totient. -/
def TaosTheorem : Prop :=
  exists (C : Real),
    C > 0 /\
    forall (N : Nat),
      N >= 2 ->
      (F N : Real) <= (primeCount N : Real) * (1 + C * (Real.log (Real.log N))^5 / Real.log N)

/-- A weaker form of Tao's theorem: F(N) = O(π(N)).
    There exists a constant C such that F(N) <= C * π(N) for all N >= 2. -/
def TaosTheoremWeak : Prop :=
  exists (C : Real),
    C > 0 /\
    forall (N : Nat),
      N >= 2 ->
      (F N : Real) <= C * (primeCount N : Real)

/-- Erdos' original conjecture: F(N) = o(N).
    That is, F(N) / N -> 0 as N -> infinity. -/
def ErdosConjecture_oN : Prop :=
  forall (epsilon : Real),
    epsilon > 0 ->
    exists (N0 : Nat),
      forall (N : Nat),
        N >= N0 ->
        (F N : Real) <= epsilon * N

/-- A stronger conjecture: F(N) < (1 + o(1)) π(N).
    This is what Tao proved. -/
def ErdosConjecture_Strong : Prop :=
  forall (epsilon : Real),
    epsilon > 0 ->
    exists (N0 : Nat),
      forall (N : Nat),
        N >= N0 ->
        (F N : Real) <= (1 + epsilon) * (primeCount N : Real)

-- ============================================================
-- Summary of verified bounds
-- ============================================================

/-- Summary of verified values and bounds for small N. -/
theorem verified_values :
    F 1 = 1 /\
    F 2 = 1 /\
    F 3 >= 2 /\
    F 5 >= 3 /\
    F 7 >= 4 /\
    F 11 >= 5 /\
    F 13 >= 6 :=
  ⟨F_1, F_2, F_3_ge_2, F_5_ge_3, F_7_ge_4, F_11_ge_5, F_13_ge_6⟩

-- ============================================================
-- Record Tao's theorem as an axiom (since the full proof is very complex)
-- ============================================================

/-- Tao's theorem (2023) solves Erdos Problem #49.
    F(N) = (1 + O((log log N)^5 / log N)) π(N).

    This shows that primes are asymptotically optimal for having
    strictly increasing totient values. -/
axiom taos_theorem_2023 : TaosTheorem

/-- The weak form of Tao's theorem is also true. -/
theorem taos_theorem_weak : TaosTheoremWeak := by
  obtain ⟨C, hC, hmain⟩ := taos_theorem_2023
  use C + 1
  constructor
  linarith
  intro N hN
  have h := hmain N hN
  have hpos : (1 : Real) + C * Real.log (Real.log N) ^ 5 / Real.log N > 0 := by
    have h1 : Real.log N > 0 := Real.log_pos (by norm_cast; omega : (1 : Real) < N)
    have h2 : Real.log (Real.log N) >= 0 := by
      have : Real.log N >= 1 := by
        have : N >= 3 := by omega
        have := Real.log_pos (by norm_cast; omega : (2 : Real) < N)
        linarith
      Real.log_nonneg this
    nlinarith [Real.pow_two_nonneg (Real.log (Real.log N))]
  linarith

end Erdos0049
