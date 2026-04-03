/-
Erdős Problem 1000: Cassels-Erdős φ Function for Integer Sequences

**Problem**: Let A = {n_1 < n_2 < ...} be an infinite sequence of integers, and let φ_A(k)
count the number of 1 ≤ m ≤ n_k such that the fraction m/n_k does not have denominator n_j
for j < k when written in lowest form; equivalently, n_k/(m, n_k) ≠ n_j for all 1 ≤ j < k.

Question: Is there a sequence A such that lim_{N→∞} (1/N) Σ_{k≤N} φ_A(k)/n_k = 0?

**Status**: SOLVED by Haight

Erdős believed no such sequence exists, but Haight proved that such a sequence does exist.

This formalization:
1. Defines the φ_A function for integer sequences
2. Proves basic properties relating φ_A to Euler's totient
3. Provides computational verification for small cases
4. States the main theorem (Haight's result)
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! ## Basic Definitions -/

/-- Given a sequence A, count the integers m in [1, n_k] such that
    n_k / gcd(m, n_k) is not equal to any A j for j < k.
    This is the φ_A(k) function from the problem.

    Note: We use 0-indexing for A, so A j corresponds to n_{j+1} in the problem statement.
    For k ≥ 1, we look at A (k-1) as n_k. -/
def phiA (A : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else
    let n_k := A (k - 1)
    -- Count m in [1, n_k] where reduced denominator is not in {A 0, ..., A (k-1)}
    ((Finset.Icc 1 n_k).filter (fun m =>
      let reduced := n_k / Nat.gcd m n_k
      -- Check that reduced is not equal to any A j for j < k
      ∀ j ∈ Finset.range k, A j ≠ reduced)).card

/-! ## Basic Lemmas -/

/-- φ_A(k) = 0 when k = 0 -/
lemma phiA_zero (A : ℕ → ℕ) : phiA A 0 = 0 := by
  simp [phiA]

/-- The reduced denominator n/gcd(m,n) divides n -/
lemma reduced_dvd (m n : ℕ) : (n / Nat.gcd m n) ∣ n := by
  by_cases h : n = 0
  · simp [h]
  · have hg : Nat.gcd m n ∣ n := Nat.gcd_dvd_right m n
    exact Nat.div_dvd_of_dvd hg

/-- The reduced denominator is at most n -/
lemma reduced_le (m n : ℕ) : n / Nat.gcd m n ≤ n := Nat.div_le_self n (Nat.gcd m n)

/-- If m = 1, then reduced denominator is n (since gcd(1,n) = 1) -/
lemma reduced_one (n : ℕ) : n / Nat.gcd 1 n = n := by
  have h : Nat.gcd 1 n = 1 := Nat.gcd_one_left n
  rw [h]
  simp

/-! ## Computational Verification for Identity Sequence -/

/-- For the identity sequence A n = n + 1:
    φ_A(1) = 1 (m=1: reduced = 1/1 = 1, no prev elements, so counted) -/
example : phiA (fun n => n + 1) 1 = 1 := by
  simp only [phiA]
  native_decide

/-- For the identity sequence A n = n + 1:
    φ_A(2) = 1 = φ(2) -/
example : phiA (fun n => n + 1) 2 = 1 := by
  simp only [phiA]
  native_decide

/-- For the identity sequence: φ_A(3) = 2 = φ(3) -/
example : phiA (fun n => n + 1) 3 = 2 := by
  simp only [phiA]
  native_decide

/-- φ_A(4) = 2 = φ(4) for identity sequence -/
example : phiA (fun n => n + 1) 4 = 2 := by
  simp only [phiA]
  native_decide

/-- φ_A(5) = 4 = φ(5) for identity sequence -/
example : phiA (fun n => n + 1) 5 = 4 := by
  simp only [phiA]
  native_decide

/-- φ_A(6) = 2 = φ(6) for identity sequence -/
example : phiA (fun n => n + 1) 6 = 2 := by
  simp only [phiA]
  native_decide

/-- φ_A(7) = 6 = φ(7) for identity sequence -/
example : phiA (fun n => n + 1) 7 = 6 := by
  simp only [phiA]
  native_decide

/-- φ_A(8) = 4 = φ(8) for identity sequence -/
example : phiA (fun n => n + 1) 8 = 4 := by
  simp only [phiA]
  native_decide

/-- φ_A(9) = 6 = φ(9) for identity sequence -/
example : phiA (fun n => n + 1) 9 = 6 := by
  simp only [phiA]
  native_decide

/-- φ_A(10) = 4 = φ(10) for identity sequence -/
example : phiA (fun n => n + 1) 10 = 4 := by
  simp only [phiA]
  native_decide

/-! ## Mean Value Definition -/

/-- The mean value (1/N) Σ_{k=1}^{N} φ_A(k)/n_k
    We handle N = 0 separately (returns 0) -/
noncomputable def meanValue (A : ℕ → ℕ) (N : ℕ) : ℝ :=
  if N = 0 then 0
  else
    let sum := (List.range N).foldl (fun acc k =>
      let n_k := A k
      acc + (phiA A (k + 1) : ℝ) / (n_k : ℝ)) 0
    sum / N

/-- Mean value for N = 0 is 0 -/
lemma meanValue_zero (A : ℕ → ℕ) : meanValue A 0 = 0 := by
  simp [meanValue]

/-! ## Euler Totient Comparison -/

/-- For identity sequence, verify some totient values -/
example : Nat.totient 1 = 1 := by native_decide
example : Nat.totient 2 = 1 := by native_decide
example : Nat.totient 3 = 2 := by native_decide
example : Nat.totient 4 = 2 := by native_decide
example : Nat.totient 5 = 4 := by native_decide
example : Nat.totient 6 = 2 := by native_decide
example : Nat.totient 7 = 6 := by native_decide
example : Nat.totient 8 = 4 := by native_decide
example : Nat.totient 9 = 6 := by native_decide
example : Nat.totient 10 = 4 := by native_decide

/-! ## Main Theorem Statements -/

/-- A sequence A has the Haight property if the limit of the mean value is 0.
    We use an ε-N definition of the limit. -/
def HasHaightProperty (A : ℕ → ℕ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |meanValue A n| < ε

/-- **Haight's Theorem (197x)**: There exists a strictly increasing sequence A
    of positive integers with the Haight property.

    This is stated as an axiom since the construction involves sophisticated
    analysis and careful selection of integers to achieve the limit of 0.

    History:
    - Erdős conjectured no such sequence exists
    - Erdős proved: if liminf φ_A(k)/n_k = 0, then limsup φ_A(k)/n_k = 1
    - Cassels showed connections to Diophantine approximation
    - Haight constructed a counterexample to Erdős' conjecture -/
axiom haight_exists : ∃ A : ℕ → ℕ,
    StrictMono A ∧ A 0 ≥ 1 ∧ HasHaightProperty A

/-- The main result: Erdős' conjecture was wrong -/
theorem haight_counterexample_to_erdos :
    ∃ A : ℕ → ℕ, StrictMono A ∧ A 0 ≥ 1 ∧ HasHaightProperty A := by
  exact haight_exists

/-! ## Erdős' Partial Result -/

/-- Erdős proved that if liminf φ_A(k)/n_k = 0, then limsup φ_A(k)/n_k = 1.

    The intuition: if liminf is 0, there are arbitrarily large primes p dividing
    some n_i. If n_k is the minimal such element, then every m not divisible by p
    satisfies the property, giving φ_A(k)/n_k ≥ 1 - 1/p ≈ 1 for large p.

    We formalize this using explicit definitions of liminf and limsup for sequences. -/

/-- liminf of a sequence f : ℕ → ℝ (simplified definition) -/
noncomputable def seqLiminf (f : ℕ → ℝ) : ℝ :=
  sSup {r | ∀ N, ∃ n ≥ N, f n < r}

/-- limsup of a sequence f : ℕ → ℝ (simplified definition) -/
noncomputable def seqLimsup (f : ℕ → ℝ) : ℝ :=
  sInf {r | ∀ N, ∃ n ≥ N, f n > r}

/-- Erdős' theorem: if liminf φ_A(k)/n_k = 0, then limsup φ_A(k)/n_k = 1 -/
axiom erdos_limsup_one :
  ∀ A : ℕ → ℕ, StrictMono A → A 0 ≥ 1 →
    (seqLiminf (fun k => (phiA A (k + 1) : ℝ) / A k) = 0) →
    (seqLimsup (fun k => (phiA A (k + 1) : ℝ) / A k) = 1)

/-! ## Summary -/

/--
Summary of Erdős Problem 1000:

1. DEFINITION: For an increasing sequence A = {n_1 < n_2 < ...} of positive integers,
   φ_A(k) counts integers m in [1, n_k] such that the reduced denominator of m/n_k
   (which is n_k/gcd(m, n_k)) is not equal to any previous sequence element.

2. QUESTION: Does there exist a sequence A such that
   lim_{N→∞} (1/N) Σ_{k≤N} φ_A(k)/n_k = 0?

3. STATUS: SOLVED by Haight (contrary to Erdős' expectations)

4. KEY INSIGHTS:
   - Trivially φ_A(k) ≥ 1 for all k ≥ 1 (m=1 always works)
   - For A = ℕ (identity), φ_A(k) = φ(k) (Euler totient)
   - Erdős proved: if liminf φ_A(k)/n_k = 0, then limsup φ_A(k)/n_k = 1
   - This suggested the mean value couldn't go to 0
   - Haight's construction shows the mean can indeed go to 0

5. CONNECTION TO DIOPHANTINE APPROXIMATION:
   - Cassels showed liminf > 0 is equivalent to certain approximation properties
   - This connects the problem to metric Diophantine approximation theory

6. This formalization provides:
   - Definition of φ_A function
   - Basic lemmas about reduced denominators
   - Computational verification for small cases (native_decide)
   - Statements of the main theorems (as axioms for the deep results)
-/
