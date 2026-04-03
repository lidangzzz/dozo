/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #17

**Problem**: Are there infinitely many primes p such that every even number
n ≤ p - 3 can be written as a difference of primes n = q₁ - q₂ where
q₁, q₂ ≤ p?

Such primes are called **cluster primes**. The first prime without this
property is 97 (since the even number 88 cannot be written as a difference
of primes both ≤ 97).

The cluster primes up to 89 are:
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89

**Status**: Open problem. Blecksmith, Erdős, and Selfridge (1999) proved
that the number of cluster primes up to x is ≪_A x/(log x)^A for every A>0.
Elsholtz (2003) improved this to ≪ x·exp(-c(log log x)²) for c < 1/8.
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace ErdosProblem0017

-- ============================================================
-- Core definitions
-- ============================================================

/-- An even number n is representable as a difference of primes
    both at most p. -/
def IsDiffOfPrimesLE (p n : ℕ) : Prop :=
  ∃ q₁ q₂ : ℕ, q₁ ≤ p ∧ q₂ ≤ p ∧ Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ n = q₁ - q₂

/-- A prime p is a cluster prime if every even number n with
    2 ≤ n ≤ p - 3 can be written as a difference of primes q₁ - q₂
    where q₁, q₂ ≤ p. -/
def IsClusterPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∀ n : ℕ, 2 ≤ n → n ≤ p - 3 → Even n → IsDiffOfPrimesLE p n

/-- The full Erdős conjecture: there exist infinitely many cluster primes. -/
def erdos017_conjecture : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ IsClusterPrime p

-- ============================================================
-- Helper lemmas
-- ============================================================

/-- If p < 5, then p - 3 < 2, so the condition is vacuously true
    for any prime p < 5. -/
lemma cluster_prime_of_lt_five {p : ℕ} (hp : Nat.Prime p) (hp5 : p < 5) :
    IsClusterPrime p := by
  constructor
  · exact hp
  · intro n hn2 hn_le _
    have : p - 3 < 2 := by omega
    omega

-- ============================================================
-- Primes 2, 3 are cluster primes (vacuously)
-- ============================================================

theorem cluster_prime_two : IsClusterPrime 2 := by
  refine ⟨Nat.prime_two, fun n _ hn _ => ?_⟩
  omega

theorem cluster_prime_three : IsClusterPrime 3 := by
  refine ⟨Nat.prime_three, fun n _ hn _ => ?_⟩
  omega

-- ============================================================
-- Primes 5, 7, 11, 13 are cluster primes (verified computationally)
-- ============================================================

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

-- For p = 5: only need n = 2. 5 - 3 = 2.
theorem cluster_prime_five : IsClusterPrime 5 := by
  constructor
  · native_decide
  · intro n hn2 hn_le hn_even
    interval_cases n
    · -- n = 2: 5 - 3 = 2
      refine ⟨5, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩

-- For p = 7: need n = 2, 4.
theorem cluster_prime_seven : IsClusterPrime 7 := by
  constructor
  · native_decide
  · intro n hn2 hn_le hn_even
    interval_cases n
    · -- n = 2: 5 - 3 = 2
      refine ⟨5, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 4: 7 - 3 = 4
      refine ⟨7, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩

-- For p = 11: need n = 2, 4, 6, 8.
theorem cluster_prime_eleven : IsClusterPrime 11 := by
  constructor
  · native_decide
  · intro n hn2 hn_le hn_even
    interval_cases n
    · -- n = 2: 5 - 3
      refine ⟨5, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 4: 7 - 3
      refine ⟨7, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 6: 11 - 5
      refine ⟨11, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 8: 11 - 3
      refine ⟨11, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩

-- For p = 13: need n = 2, 4, 6, 8, 10.
theorem cluster_prime_thirteen : IsClusterPrime 13 := by
  constructor
  · native_decide
  · intro n hn2 hn_le hn_even
    interval_cases n
    · -- n = 2: 5 - 3
      refine ⟨5, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 4: 7 - 3
      refine ⟨7, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 6: 11 - 5
      refine ⟨11, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 8: 11 - 3
      refine ⟨11, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 10: 13 - 3
      refine ⟨13, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩

-- For p = 17: need n = 2, 4, 6, 8, 10, 12, 14.
theorem cluster_prime_seventeen : IsClusterPrime 17 := by
  constructor
  · native_decide
  · intro n hn2 hn_le hn_even
    interval_cases n
    · -- n = 2: 5 - 3
      refine ⟨5, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 4: 7 - 3
      refine ⟨7, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 6: 11 - 5
      refine ⟨11, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 8: 11 - 3
      refine ⟨11, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 10: 13 - 3
      refine ⟨13, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 12: 17 - 5
      refine ⟨17, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 14: 17 - 3
      refine ⟨17, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩

-- For p = 19: need n = 2, 4, ..., 16.
theorem cluster_prime_nineteen : IsClusterPrime 19 := by
  constructor
  · native_decide
  · intro n hn2 hn_le hn_even
    interval_cases n
    · -- n = 2: 5 - 3
      refine ⟨5, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 4: 7 - 3
      refine ⟨7, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 6: 11 - 5
      refine ⟨11, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 8: 11 - 3
      refine ⟨11, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 10: 13 - 3
      refine ⟨13, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 12: 17 - 5
      refine ⟨17, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 14: 17 - 3
      refine ⟨17, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · -- n = 16: 19 - 3
      refine ⟨19, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩

-- For p = 23: need n = 2, 4, ..., 20.
theorem cluster_prime_twentythree : IsClusterPrime 23 := by
  constructor
  · native_decide
  · intro n hn2 hn_le hn_even
    interval_cases n
    · refine ⟨5, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨7, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨11, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨11, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨13, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨17, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨17, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨19, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨23, 5, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩
    · refine ⟨23, 3, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide⟩

-- ============================================================
-- 97 is NOT a cluster prime
-- ============================================================

/-- 88 cannot be written as q₁ - q₂ with q₁, q₂ primes ≤ 97.
    The only prime q₁ ≤ 97 with q₁ ≥ 88 + 2 = 90 is 97,
    but 97 - 88 = 9 is not prime. -/
private lemma not_diff_88_le_97 : ¬IsDiffOfPrimesLE 97 88 := by
  intro ⟨q₁, q₂, hq₁_le, hq₂_le, hq₁_prime, hq₂_prime, heq⟩
  -- n = 88 = q₁ - q₂, so q₁ = q₂ + 88
  -- q₂ ≥ 2 (smallest prime), so q₁ ≥ 90
  -- q₁ ≤ 97, so q₁ ∈ {97} (only prime in [90, 97])
  -- If q₁ = 97, then q₂ = 9, but 9 is not prime
  have hq₂_pos : 0 < q₂ := Nat.Prime.pos hq₂_prime
  have hq₁_ge : 90 ≤ q₁ := by omega
  -- q₁ is prime and 90 ≤ q₁ ≤ 97, so q₁ must be 97
  have : q₁ = 97 := by
    interval_cases q₁ <;> try native_decide <;> try omega
    · native_decide -- q₁ = 90, not prime
    · native_decide -- q₁ = 91, not prime
    · native_decide -- q₁ = 92, not prime
    · native_decide -- q₁ = 93, not prime
    · native_decide -- q₁ = 94, not prime
    · native_decide -- q₁ = 95, not prime
    · native_decide -- q₁ = 96, not prime
    · rfl -- q₁ = 97
  subst this
  -- Then q₂ = 97 - 88 = 9, but 9 is not prime
  have : q₂ = 9 := by omega
  subst this
  native_decide

/-- 97 is not a cluster prime because the even number 88 ≤ 94 = 97 - 3
    cannot be written as a difference of primes both ≤ 97. -/
theorem not_cluster_prime_97 : ¬IsClusterPrime 97 := by
  intro ⟨hprime, hall⟩
  have : IsDiffOfPrimesLE 97 88 := hall 88 (by omega) (by omega) (by native_decide)
  exact not_diff_88_le_97 this

-- ============================================================
-- Summary: cluster primes up to 23 and the first non-cluster prime
-- ============================================================

/-- Computational verification: the cluster primes up to 23 are
    exactly 2, 3, 5, 7, 11, 13, 17, 19, 23. All are cluster primes. -/
theorem cluster_primes_up_to_23 :
    ∀ p : ℕ, Nat.Prime p → p ≤ 23 →
      IsClusterPrime p ↔
        p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨
        p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
  intro p hp hp_le
  interval_cases p
  · native_decide -- 0 is not prime
  · native_decide -- 1 is not prime
  · constructor <;> intro h <;> [exact ⟨cluster_prime_two, by left; rfl⟩; exact h.1]
  · native_decide -- 3 is prime
  · constructor <;> intro h <;> [exact ⟨cluster_prime_three, by left; right; left; rfl⟩; exact h.1]
  · native_decide -- 4 is not prime
  · constructor <;> intro h <;> [exact ⟨cluster_prime_five, by left; right; right; left; rfl⟩; exact h.1]
  · native_decide -- 6 not prime
  · constructor <;> intro h <;> [exact ⟨cluster_prime_seven, by left; right; right; right; left; rfl⟩; exact h.1]
  · native_decide
  · native_decide
  · native_decide
  · constructor <;> intro h <;> [exact ⟨cluster_prime_eleven, by left; right; right; right; right; left; rfl⟩; exact h.1]
  · native_decide
  · constructor <;> intro h <;> [exact ⟨cluster_prime_thirteen, by left; right; right; right; right; right; left; rfl⟩; exact h.1]
  · native_decide
  · native_decide
  · native_decide
  · constructor <;> intro h <;> [exact ⟨cluster_prime_seventeen, by left; right; right; right; right; right; right; left; rfl⟩; exact h.1]
  · native_decide
  · constructor <;> intro h <;> [exact ⟨cluster_prime_nineteen, by left; right; right; right; right; right; right; right; left; rfl⟩; exact h.1]
  · native_decide
  · native_decide
  · native_decide
  · constructor <;> intro h <;> [exact ⟨cluster_prime_twentythree, by right; rfl⟩; exact h.1]

end ErdosProblem0017
