/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #406

**Problem**: Is it true that there are only finitely many powers of 2
which have only the digits 0 and 1 when written in base 3?

**Known solutions**: 2^0 = 1 (= "1" in base 3),
                    2^2 = 4 (= "11" in base 3),
                    2^8 = 256 (= "100111" in base 3)

**Status**: Open problem. We formalize the conjecture and verify
the known solutions computationally for small exponents.
-/

import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

namespace Erdos406

/-- A natural number has only digits 0 and 1 in base b
    if all its digits in that base are at most 1. -/
def HasDigits01 (b n : ℕ) : Prop :=
  ∀ d ∈ Nat.digits b n, d ≤ 1

/-- A natural number has only digits 0 and 1 in base 3. -/
abbrev HasTernaryDigits01 (n : ℕ) : Prop := HasDigits01 3 n

/-- The conjecture of Erdős Problem 406:
    the set of k such that 2^k has only digits 0 and 1 in base 3 is
    exactly {0, 2, 8}. -/
def erdos406_conjecture : Prop :=
  ∀ k, HasTernaryDigits01 (2 ^ k) → k = 0 ∨ k = 2 ∨ k = 8

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

-- ============================================================
-- Digit computations in base 3
-- ============================================================

private lemma digits3_one : Nat.digits 3 1 = [1] := by native_decide
private lemma digits3_two : Nat.digits 3 2 = [2] := by native_decide
private lemma digits3_four : Nat.digits 3 4 = [1, 1] := by native_decide
private lemma digits3_eight : Nat.digits 3 8 = [2, 2] := by native_decide
private lemma digits3_sixteen : Nat.digits 3 16 = [1, 2, 1] := by native_decide
private lemma digits3_thirtytwo : Nat.digits 3 32 = [2, 1, 0, 1] := by native_decide
private lemma digits3_sixtyfour : Nat.digits 3 64 = [1, 0, 1, 2] := by native_decide
private lemma digits3_128 : Nat.digits 3 128 = [2, 0, 2, 1, 1] := by native_decide
private lemma digits3_256 : Nat.digits 3 256 = [1, 1, 1, 0, 0, 1] := by native_decide

-- Power computations
private lemma two_pow_0 : (2 : ℕ) ^ 0 = 1 := by native_decide
private lemma two_pow_1 : (2 : ℕ) ^ 1 = 2 := by native_decide
private lemma two_pow_2 : (2 : ℕ) ^ 2 = 4 := by native_decide
private lemma two_pow_3 : (2 : ℕ) ^ 3 = 8 := by native_decide
private lemma two_pow_4 : (2 : ℕ) ^ 4 = 16 := by native_decide
private lemma two_pow_5 : (2 : ℕ) ^ 5 = 32 := by native_decide
private lemma two_pow_6 : (2 : ℕ) ^ 6 = 64 := by native_decide
private lemma two_pow_7 : (2 : ℕ) ^ 7 = 128 := by native_decide
private lemma two_pow_8 : (2 : ℕ) ^ 8 = 256 := by native_decide

-- ============================================================
-- Membership helper
-- ============================================================

/-- Show that d ∈ [a] ↔ d = a. -/
private lemma mem_singleton_iff {α : Type*} {a d : α} :
    d ∈ [a] ↔ d = a := by simp

/-- Show that d ∈ a :: l ↔ d = a ∨ d ∈ l. -/
private lemma mem_cons_iff {α : Type*} {a : α} {l : List α} {d : α} :
    d ∈ a :: l ↔ d = a ∨ d ∈ l := by simp

-- ============================================================
-- Verify the three known solutions
-- ============================================================

lemma ternary01_one : HasTernaryDigits01 1 := by
  intro d hd
  rw [digits3_one] at hd
  rw [mem_singleton_iff] at hd
  subst hd
  omega

lemma ternary01_four : HasTernaryDigits01 4 := by
  intro d hd
  rw [digits3_four] at hd
  rw [mem_cons_iff, mem_singleton_iff] at hd
  obtain h | h := hd <;> subst h <;> omega

lemma ternary01_256 : HasTernaryDigits01 256 := by
  intro d hd
  rw [digits3_256] at hd
  rw [mem_cons_iff] at hd
  obtain h | hd := hd
  · subst h; omega
  rw [mem_cons_iff] at hd
  obtain h | hd := hd
  · subst h; omega
  rw [mem_cons_iff] at hd
  obtain h | hd := hd
  · subst h; omega
  rw [mem_cons_iff] at hd
  obtain h | hd := hd
  · subst h; omega
  rw [mem_cons_iff] at hd
  obtain h | hd := hd
  · subst h; omega
  rw [mem_singleton_iff] at hd
  subst hd
  omega

-- ============================================================
-- Verify non-solutions (each contains digit 2 in base 3)
-- ============================================================

private lemma not_ternary_core (n : ℕ) (hdigits : Nat.digits 3 n = L)
    (hmem : 2 ∈ L) : ¬HasTernaryDigits01 n := by
  intro h
  have := h 2 (by rw [hdigits]; exact hmem)
  omega

lemma not_ternary01_two : ¬HasTernaryDigits01 2 :=
  not_ternary_core 2 digits3_two (by native_decide : 2 ∈ [2])

lemma not_ternary01_eight : ¬HasTernaryDigits01 8 :=
  not_ternary_core 8 digits3_eight (by native_decide : 2 ∈ [2, 2])

lemma not_ternary01_sixteen : ¬HasTernaryDigits01 16 :=
  not_ternary_core 16 digits3_sixteen (by native_decide : 2 ∈ [1, 2, 1])

lemma not_ternary01_thirtytwo : ¬HasTernaryDigits01 32 :=
  not_ternary_core 32 digits3_thirtytwo (by native_decide : 2 ∈ [2, 1, 0, 1])

lemma not_ternary01_sixtyfour : ¬HasTernaryDigits01 64 :=
  not_ternary_core 64 digits3_sixtyfour (by native_decide : 2 ∈ [1, 0, 1, 2])

lemma not_ternary01_128 : ¬HasTernaryDigits01 128 :=
  not_ternary_core 128 digits3_128 (by native_decide : 2 ∈ [2, 0, 2, 1, 1])

-- ============================================================
-- Solutions expressed in terms of 2^k
-- ============================================================

lemma solution_k0 : HasTernaryDigits01 (2 ^ 0) := by rw [two_pow_0]; exact ternary01_one
lemma solution_k2 : HasTernaryDigits01 (2 ^ 2) := by rw [two_pow_2]; exact ternary01_four
lemma solution_k8 : HasTernaryDigits01 (2 ^ 8) := by rw [two_pow_8]; exact ternary01_256

lemma not_solution_k1 : ¬HasTernaryDigits01 (2 ^ 1) := by rw [two_pow_1]; exact not_ternary01_two
lemma not_solution_k3 : ¬HasTernaryDigits01 (2 ^ 3) := by rw [two_pow_3]; exact not_ternary01_eight
lemma not_solution_k4 : ¬HasTernaryDigits01 (2 ^ 4) := by rw [two_pow_4]; exact not_ternary01_sixteen
lemma not_solution_k5 : ¬HasTernaryDigits01 (2 ^ 5) := by rw [two_pow_5]; exact not_ternary01_thirtytwo
lemma not_solution_k6 : ¬HasTernaryDigits01 (2 ^ 6) := by rw [two_pow_6]; exact not_ternary01_sixtyfour
lemma not_solution_k7 : ¬HasTernaryDigits01 (2 ^ 7) := by rw [two_pow_7]; exact not_ternary01_128

-- ============================================================
-- Main result: computational verification for 0 ≤ k ≤ 8
-- ============================================================

/-- **Computational Verification**: For 0 ≤ k ≤ 8, the power 2^k has
    only digits 0 and 1 in base 3 if and only if k ∈ {0, 2, 8}.

    Specifically:
    - 2^0 = 1 = "1"₃ (only digit 1)
    - 2^2 = 4 = "11"₃ (digits 1, 1)
    - 2^8 = 256 = "100111"₃ (digits 1, 0, 0, 1, 1, 1)
    are the only solutions among 2^k for 0 ≤ k ≤ 8. -/
theorem verified_up_to_8 (k : ℕ) (hk : k ≤ 8) :
    HasTernaryDigits01 (2 ^ k) ↔ k = 0 ∨ k = 2 ∨ k = 8 := by
  interval_cases k
  · constructor
    · intro; left; rfl
    · intro; exact solution_k0
  · constructor
    · intro h; exact absurd h not_solution_k1
    · intro h; omega
  · constructor
    · intro; right; left; rfl
    · intro; exact solution_k2
  · constructor
    · intro h; exact absurd h not_solution_k3
    · intro h; omega
  · constructor
    · intro h; exact absurd h not_solution_k4
    · intro h; omega
  · constructor
    · intro h; exact absurd h not_solution_k5
    · intro h; omega
  · constructor
    · intro h; exact absurd h not_solution_k6
    · intro h; omega
  · constructor
    · intro h; exact absurd h not_solution_k7
    · intro h; omega
  · constructor
    · intro; right; right; rfl
    · intro; exact solution_k8

end Erdos406
