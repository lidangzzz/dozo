/-
Erdős Problem #373

Show that the equation n! = a_1! * a_2! * ... * a_k!
with n - 1 > a_1 ≥ a_2 ≥ ... ≥ a_k ≥ 2 has only finitely many solutions.

The only known non-trivial solution is 10! = 6! * 7!.

This file formalizes the problem statement, verifies the known solution,
proves nonexistence for small n, and establishes key lemmas.
-/
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

set_option linter.style.nativeDecide false

open Nat

namespace ErdosProblem373

/-! ## Problem Statement -/

/-- A valid factorial product specification:
    (sorted non-increasing, all elements ≥ 2) -/
def IsValidFactorialSpec (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ ∀ a ∈ l, 2 ≤ a

/-- A solution: valid spec, all elements < n-1, n! = product of factorials -/
def IsSolution (n : ℕ) (l : List ℕ) : Prop :=
  IsValidFactorialSpec l ∧
  (∀ a ∈ l, a < n - 1) ∧
  n ! = (l.map Nat.factorial).prod

/-- Erdos 373 conjecture: finitely many n admit solutions.
    This remains an open problem. -/
def erdos_373_conjecture : Prop :=
    {n : ℕ | ∃ l, IsSolution n l}.Finite

/-! ## Accessor lemmas -/

lemma IsSolution.spec {n l} (h : IsSolution n l) : IsValidFactorialSpec l := h.1
lemma IsSolution.bound {n l} (h : IsSolution n l) : ∀ a ∈ l, a < n - 1 := h.2.1
lemma IsSolution.prod_eq {n l} (h : IsSolution n l) : n ! = (l.map Nat.factorial).prod := h.2.2
lemma IsSolution.ge_two {n l} (h : IsSolution n l) : ∀ a ∈ l, 2 ≤ a := h.spec.2

/-! ## The Known Solution: 10! = 6! * 7! -/

theorem valid_spec_7_6 : IsValidFactorialSpec [7, 6] := by
  unfold IsValidFactorialSpec
  constructor
  · decide
  · intro a ha
    simp at ha
    omega

theorem solution_10_7_6 : IsSolution 10 [7, 6] := by
  unfold IsSolution
  constructor
  · exact valid_spec_7_6
  constructor
  · intro a ha
    simp at ha
    omega
  · native_decide

theorem exists_solution : ∃ n l, IsSolution n l :=
  ⟨10, [7, 6], solution_10_7_6⟩

/-! ## No solutions for small n -/

/-- No solution with n = 3. -/
theorem no_solution_n3 : ¬ ∃ l, IsSolution 3 l := by
  rintro ⟨l, hsol⟩
  have h_prod := hsol.prod_eq
  change 6 = _ at h_prod
  cases l with
  | nil => simp at h_prod
  | cons a as =>
    have ha := hsol.bound a List.mem_cons_self
    have ha2 := hsol.ge_two a List.mem_cons_self
    linarith

/-- Helper: if all elements of a list equal k, product of factorials = k!^length. -/
private lemma all_eq_factorial_prod (l : List ℕ) (k : ℕ) (h : ∀ a ∈ l, a = k) :
    (l.map Nat.factorial).prod = k ! ^ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have ha : a = k := h a List.mem_cons_self
    have has : ∀ b ∈ as, b = k := by
      intro b hb; exact h b (List.mem_cons_of_mem a hb)
    rw [ha, ih has, Nat.pow_succ, Nat.mul_comm]

/-- No solution with n = 4. -/
theorem no_solution_n4 : ¬ ∃ l, IsSolution 4 l := by
  rintro ⟨l, hsol⟩
  have h_prod := hsol.prod_eq
  change 24 = _ at h_prod
  have h_all_two : ∀ a ∈ l, a = 2 := by
    intro a ha
    have h_ge := hsol.ge_two a ha
    have h_lt := hsol.bound a ha
    omega
  rw [all_eq_factorial_prod l 2 h_all_two] at h_prod
  simp only [Nat.factorial_two] at h_prod
  -- 2^k = 24 is impossible since 2^4 = 16 < 24 < 32 = 2^5
  by_contra h_main
  by_cases h_le : l.length ≤ 4
  · have h_pow_le : 2 ^ l.length ≤ 16 := Nat.pow_le_pow_right (by decide) h_le
    omega
  · push Not at h_le
    have h5 : 5 ≤ l.length := by omega
    have h_pow_ge : 32 ≤ 2 ^ l.length := calc
      32 = 2 ^ 5 := by native_decide
      _ ≤ 2 ^ l.length := Nat.pow_le_pow_right (by decide) h5
    omega

/-- Helper: 5 does not divide any factorial in {2!, 3!} = {2, 6}. -/
private lemma not_dvd_five_fac (a : ℕ) (ha : a = 2 ∨ a = 3) : ¬((5 : ℕ) ∣ a !) := by
  cases ha with
  | inl h => subst h; native_decide
  | inr h => subst h; native_decide

/-- Helper: 5 cannot divide a product of factorials from {2!, 3!}.
    Uses Euclid's lemma: since 5 is prime, if 5 | a * b then 5 | a ∨ 5 | b. -/
private lemma not_dvd_five_prod (l : List ℕ) (h23 : ∀ a ∈ l, a = 2 ∨ a = 3) :
    ¬((5 : ℕ) ∣ (l.map Nat.factorial).prod) := by
  have h5p : (5 : ℕ).Prime := by native_decide
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    intro h_dvd
    have h_a23 : a = 2 ∨ a = 3 := h23 a List.mem_cons_self
    have h_as23 : ∀ b ∈ as, b = 2 ∨ b = 3 := by
      intro b hb; exact h23 b (List.mem_cons_of_mem a hb)
    have h_or : (5 : ℕ) ∣ a ! ∨ (5 : ℕ) ∣ (as.map Nat.factorial).prod :=
      h5p.dvd_mul.mp h_dvd
    cases h_or with
    | inl h5a => exact absurd h5a (not_dvd_five_fac a h_a23)
    | inr h5rest => exact ih h_as23 h5rest

/-- No solution with n = 5. All factors in {2,3}, so factorials in {2,6}.
    Since 5 | 120 but 5 ∤ 2 and 5 ∤ 6, by Euclid's lemma, 5 cannot divide
    any product of 2s and 6s. -/
theorem no_solution_n5 : ¬ ∃ l, IsSolution 5 l := by
  rintro ⟨l, hsol⟩
  have h_prod := hsol.prod_eq
  change 120 = _ at h_prod
  have h23 : ∀ a ∈ l, a = 2 ∨ a = 3 := by
    intro a ha
    have h_ge := hsol.ge_two a ha
    have h_lt := hsol.bound a ha
    omega
  have h_no_five := not_dvd_five_prod l h23
  have : (5 : ℕ) ∣ 120 := by native_decide
  rw [h_prod] at this
  exact h_no_five this

/-- The solution set is nonempty (witness: n = 10). -/
theorem solution_set_nonempty :
    ∃ n, n ∈ {n : ℕ | ∃ l, IsSolution n l} := by
  use 10
  exact ⟨[7, 6], solution_10_7_6⟩

end ErdosProblem373
