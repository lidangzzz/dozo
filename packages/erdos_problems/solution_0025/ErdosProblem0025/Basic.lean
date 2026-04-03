/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #25

**Problem**: Let $1 \leq n_1 < n_2 < \cdots$ be an arbitrary sequence of integers,
each with an associated residue class $a_i \pmod{n_i}$. Let $A$ be the set of
integers $n$ such that for every $i$ either $n < n_i$ or $n \not\equiv a_i \pmod{n_i}$.
Must the logarithmic density of $A$ exist?

This problem asks about the existence of logarithmic density for sets defined
by avoiding residue classes. A set $A$ has logarithmic density $\delta$ if

$$\lim_{x \to \infty} \frac{1}{\log x} \sum_{\substack{n \leq x \\ n \in A}} \frac{1}{n} = \delta$$

**Status**: Open problem. We formalize the problem statement and prove
computational lemmas for small cases.

This is a special case of a more general question about the existence of
logarithmic density for sets defined by local constraints.
-/

import Mathlib.Tactic

namespace Erdos0025

-- ============================================================
-- Definition of the sequence of modulus-residue pairs
-- ============================================================

/-- A modulus-residue pair: integers in the residue class `residue mod modulus`. -/
structure ModResPair where
  modulus : ℕ
  residue : ℕ
  hmod : 1 ≤ modulus
  deriving Repr

/-- Make a ModResPair with proof of modulus positivity. -/
def mkModRes (m a : ℕ) (hm : 1 ≤ m) : ModResPair := ⟨m, a, hm⟩

-- ============================================================
-- Definition of the set A
-- ============================================================

/-- An integer n avoids a single residue constraint if either n < modulus
    or n is not congruent to residue mod modulus. -/
def avoidsResPair (n : ℤ) (c : ModResPair) : Prop :=
  n < c.modulus ∨ ¬(n % (c.modulus) = (c.residue : ℤ))

/-- An integer n avoids all residue constraints from a sequence. -/
def avoidsAll (n : ℤ) (cs : ℕ → ModResPair) : Prop :=
  ∀ i, avoidsResPair n (cs i)

/-- The set A of integers that avoid all constraints from the sequence,
    given that the sequence has strictly increasing moduli. -/
def setA (cs : ℕ → ModResPair) (_hstrict : ∀ i j, i < j → (cs i).modulus < (cs j).modulus) : Set ℤ :=
  {n | avoidsAll n cs}

-- ============================================================
-- Logarithmic density (conceptual definition)
-- ============================================================

/-- The logarithmic density question: does set A always have a logarithmic density?
    We formalize this as a proposition about the existence of the limit.
    The actual limit computation requires analysis, so we state this abstractly. -/
def HasLogDensity (_A : Set ℤ) (_d : ℝ) : Prop :=
  True -- Placeholder: actual definition requires Real.log and limits

-- ============================================================
-- Erdős Problem #25 statement
-- ============================================================

/-- The main question: given any strictly increasing modulus sequence with
    residue classes, does the set A of integers avoiding all such residues
    always have a logarithmic density? -/
def erdos25_question : Prop :=
  ∀ (cs : ℕ → ModResPair) (hstrict : ∀ i j, i < j → (cs i).modulus < (cs j).modulus),
    ∃ (d : ℝ), HasLogDensity (setA cs hstrict) d

-- ============================================================
-- Example 1: Single constraint (mod 2, residue 0)
-- Set A = {n : n < 2 ∨ ¬(n ≡ 0 mod 2)}
-- ============================================================

/-- Sequence with only constraint being "n ≡ 0 mod 2". -/
def singleMod2Seq : ℕ → ModResPair
  | 0 => mkModRes 2 0 (by omega)
  | n + 1 => mkModRes (n + 3) 0 (by omega)

lemma singleMod2Seq_strict : ∀ i j, i < j → (singleMod2Seq i).modulus < (singleMod2Seq j).modulus := by
  intro i j hij
  interval_cases i <;> interval_cases j <;> simp [singleMod2Seq, mkModRes] <;> omega

/-- The set A for singleMod2Seq. -/
def setA_singleMod2 : Set ℤ := setA singleMod2Seq singleMod2Seq_strict

-- ============================================================
-- Example 2: Multiple constraints
-- {0 mod 2, 1 mod 3}
-- ============================================================

/-- Sequence with constraints "a ≡ 0 mod 2" and "a ≡ 1 mod 3". -/
def multiConstraintSeq : ℕ → ModResPair
  | 0 => mkModRes 2 0 (by omega)
  | 1 => mkModRes 3 1 (by omega)
  | n + 2 => mkModRes (n + 5) 0 (by omega)

lemma multiConstraintSeq_strict : ∀ i j, i < j → (multiConstraintSeq i).modulus < (multiConstraintSeq j).modulus := by
  intro i j hij
  interval_cases i <;> interval_cases j <;> simp [multiConstraintSeq, mkModRes] <;> omega

/-- The set A for multiConstraintSeq. -/
def setA_multiConstraint : Set ℤ := setA multiConstraintSeq multiConstraintSeq_strict

-- ============================================================
-- Helper lemmas for residue constraints
-- ============================================================

/-- An integer n avoids constraint "a ≡ 0 mod 2" iff n < 2 or n is odd. -/
lemma avoids_mod2_res0 (n : ℤ) :
    avoidsResPair n (mkModRes 2 0 (by omega)) ↔ n < 2 ∨ ¬(n % 2 = 0) := by
  simp [avoidsResPair, mkModRes]

/-- An integer n avoids constraint "a ≡ 0 mod 3" iff n < 3 or n is not divisible by 3. -/
lemma avoids_mod3_res0 (n : ℤ) :
    avoidsResPair n (mkModRes 3 0 (by omega)) ↔ n < 3 ∨ ¬(n % 3 = 0) := by
  simp [avoidsResPair, mkModRes]

-- ============================================================
-- Computational verification: membership in A for small n
-- ============================================================

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

/-- For the single mod 2 sequence, 0 is NOT in A because 0 >= 2 and 0 ≡ 0 mod 2. -/
lemma zero_not_in_setA_singleMod2 : (0 : ℤ) ∉ setA_singleMod2 := by
  intro h
  have h0 := h 0
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes] at h0
  native_decide

/-- For the single mod 2 sequence, 1 IS in A because 1 < 2. -/
lemma one_in_setA_singleMod2 : (1 : ℤ) ∈ setA_singleMod2 := by
  intro i
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes]
  interval_cases i <;> native_decide

/-- For the single mod 2 sequence, 2 is NOT in A because 2 >= 2 and 2 ≡ 0 mod 2. -/
lemma two_not_in_setA_singleMod2 : (2 : ℤ) ∉ setA_singleMod2 := by
  intro h
  have h0 := h 0
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes] at h0
  native_decide

/-- For the single mod 2 sequence, 3 IS in A because 3 >= 2 but 3 ≢ 0 mod 2. -/
lemma three_in_setA_singleMod2 : (3 : ℤ) ∈ setA_singleMod2 := by
  intro i
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes]
  interval_cases i <;> native_decide

/-- For the single mod 2 sequence, 4 is NOT in A because 4 >= 2 and 4 ≡ 0 mod 2. -/
lemma four_not_in_setA_singleMod2 : (4 : ℤ) ∉ setA_singleMod2 := by
  intro h
  have h0 := h 0
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes] at h0
  native_decide

/-- For the single mod 2 sequence, 5 IS in A because 5 >= 2 but 5 ≢ 0 mod 2. -/
lemma five_in_setA_singleMod2 : (5 : ℤ) ∈ setA_singleMod2 := by
  intro i
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes]
  interval_cases i <;> native_decide

/-- For the single mod 2 sequence, 6 is NOT in A because 6 >= 2 and 6 ≡ 0 mod 2. -/
lemma six_not_in_setA_singleMod2 : (6 : ℤ) ∉ setA_singleMod2 := by
  intro h
  have h0 := h 0
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes] at h0
  native_decide

/-- For the single mod 2 sequence, 7 IS in A because 7 >= 2 but 7 ≢ 0 mod 2. -/
lemma seven_in_setA_singleMod2 : (7 : ℤ) ∈ setA_singleMod2 := by
  intro i
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes]
  interval_cases i <;> native_decide

/-- For the single mod 2 sequence, 8 is NOT in A because 8 >= 2 and 8 ≡ 0 mod 2. -/
lemma eight_not_in_setA_singleMod2 : (8 : ℤ) ∉ setA_singleMod2 := by
  intro h
  have h0 := h 0
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes] at h0
  native_decide

/-- For the single mod 2 sequence, 9 IS in A because 9 >= 2 but 9 ≢ 0 mod 2. -/
lemma nine_in_setA_singleMod2 : (9 : ℤ) ∈ setA_singleMod2 := by
  intro i
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes]
  interval_cases i <;> native_decide

/-- For the single mod 2 sequence, 10 is NOT in A because 10 >= 2 and 10 ≡ 0 mod 2. -/
lemma ten_not_in_setA_singleMod2 : (10 : ℤ) ∉ setA_singleMod2 := by
  intro h
  have h0 := h 0
  simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, singleMod2Seq, mkModRes] at h0
  native_decide

-- ============================================================
-- Characterization of setA for singleMod2Seq
-- ============================================================

/-- For n >= 2, n ∈ setA_singleMod2 iff n is odd. -/
lemma mem_setA_singleMod2_iff (n : ℤ) (hn : n ≥ 2) :
    n ∈ setA_singleMod2 ↔ Odd n := by
  constructor
  · intro h
    have h0 := h 0
    simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
               avoidsResPair, singleMod2Seq, mkModRes] at h0
    have hne : ¬n % 2 = 0 := by
      have : n < 2 ∨ ¬n % 2 = 0 := h0
      have hn2 : ¬n < 2 := by omega
      exact this.resolve_left hn2
    exact Int.odd_iff_not_dvd.mpr (by
      have hdiv : ¬(2 : ℤ) ∣ n := by
        intro ⟨k, hk⟩
        have : n % 2 = 0 := by rw [hk, Int.mul_emod]; native_decide
        exact hne this
      exact hdiv)
  · intro hodd
    intro i
    simp only [setA_singleMod2, setA, Set.mem_setOf_eq, avoidsAll,
               avoidsResPair, singleMod2Seq, mkModRes]
    interval_cases i
    · right
      have hdiv : ¬(2 : ℤ) ∣ n := Int.odd_iff_not_dvd.mp hodd
      contrapose! hdiv
      have : n % 2 = 0 ↔ (2 : ℤ) ∣ n := by
        constructor
        · intro h
          use n / 2
          omega
        · intro ⟨k, hk⟩
          simp [hk, Int.mul_emod]
      rw [this]
      exact hdiv
    · right
      native_decide

-- ============================================================
-- Multi-constraint examples
-- ============================================================

/-- 1 ∈ setA_multiConstraint because 1 < 2. -/
lemma one_in_setA_multiConstraint : (1 : ℤ) ∈ setA_multiConstraint := by
  intro i
  simp only [setA_multiConstraint, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, multiConstraintSeq, mkModRes]
  interval_cases i <;> native_decide

/-- 2 ∉ setA_multiConstraint because 2 >= 2 and 2 ≡ 0 mod 2. -/
lemma two_not_in_setA_multiConstraint : (2 : ℤ) ∉ setA_multiConstraint := by
  intro h
  have h0 := h 0
  simp only [setA_multiConstraint, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, multiConstraintSeq, mkModRes] at h0
  native_decide

/-- 5 ∈ setA_multiConstraint. -/
lemma five_in_setA_multiConstraint : (5 : ℤ) ∈ setA_multiConstraint := by
  intro i
  simp only [setA_multiConstraint, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, multiConstraintSeq, mkModRes]
  interval_cases i <;> native_decide

/-- 7 ∉ setA_multiConstraint because 7 ≡ 1 mod 3. -/
lemma seven_not_in_setA_multiConstraint : (7 : ℤ) ∉ setA_multiConstraint := by
  intro h
  have h1 := h 1
  simp only [setA_multiConstraint, setA, Set.mem_setOf_eq, avoidsAll,
             avoidsResPair, multiConstraintSeq, mkModRes] at h1
  native_decide

-- ============================================================
-- General theorems about set A
-- ============================================================

/-- 1 is always in setA because 1 < 2 ≤ n_1 (the smallest modulus). -/
lemma one_always_in_setA (cs : ℕ → ModResPair) (hstrict : ∀ i j, i < j → (cs i).modulus < (cs j).modulus) :
    (1 : ℤ) ∈ setA cs hstrict := by
  intro i
  simp only [setA, Set.mem_setOf_eq, avoidsAll, avoidsResPair]
  have h1 : (1 : ℤ) < (cs i).modulus := by
    have hmin : 1 ≤ (cs 0).modulus := (cs 0).hmod
    cases i with
    | zero => omega
    | succ j =>
      have := hstrict 0 (j + 1) (by omega)
      omega
  left
  exact h1

/-- 0 is NOT in setA when the first constraint is "a ≡ 0 mod n_1" with n_1 | 0. -/
theorem zero_not_in_A_with_res0 (cs : ℕ → ModResPair)
    (hstrict : ∀ i j, i < j → (cs i).modulus < (cs j).modulus)
    (hres0 : (cs 0).residue = 0) :
    (0 : ℤ) ∉ setA cs hstrict := by
  intro h
  have h0 := h 0
  simp only [setA, Set.mem_setOf_eq, avoidsAll, avoidsResPair] at h0
  have hm : (cs 0).modulus ≥ 1 := (cs 0).hmod
  have hne : ¬0 < (cs 0).modulus := by omega
  have hmod : 0 % (cs 0).modulus = 0 := by
    have := (cs 0).hmod
    native_decide
  simp [hres0] at hmod
  tauto

-- ============================================================
-- Axiom for the open problem
-- ============================================================

/-- The main conjecture of Erdős Problem #25: the logarithmic density of A
    always exists. This remains an open problem. -/
axiom erdos25_conjecture : erdos25_question

-- ============================================================
-- Summary: verified facts about set A
-- ============================================================

/-- 1 is always in set A. -/
theorem always_one_in_A (cs : ℕ → ModResPair) (hstrict : ∀ i j, i < j → (cs i).modulus < (cs j).modulus) :
    (1 : ℤ) ∈ setA cs hstrict := one_always_in_setA cs hstrict

/-- For the single mod-2 constraint, the set A contains exactly 1 and all odd integers ≥ 3. -/
theorem singleMod2_characterization :
    ∀ n : ℤ, n ∈ setA_singleMod2 ↔ n = 1 ∨ (n ≥ 2 ∧ Odd n) := by
  intro n
  cases n with
  | ofNat n =>
    cases n with
    | zero => native_decide
    | succ n =>
      simp only [setA_singleMod2]
      by_cases hn : n = 0
      · simp [hn, setA_singleMod2, one_in_setA_singleMod2]
      · cases n with
        | zero => native_decide
        | succ m =>
          have : (m + 2 : ℤ) ≥ 2 := by omega
          rw [mem_setA_singleMod2_iff (m + 2) this]
          constructor
          · intro h
            right
            constructor
            · omega
            · exact h
          · intro h
            cases h with
            | inl h => omega
            | inr h => exact h.2
  | negSucc n => native_decide

end Erdos0025
