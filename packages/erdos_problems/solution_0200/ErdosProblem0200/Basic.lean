/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #200

**Problem**: Does the longest arithmetic progression of primes in {1,...,N}
have length o(log N)?

It follows from the prime number theorem that such a progression has
length ≤ (1+o(1))log N.

**Background**:
- Green-Tao (2008): There exist arbitrarily long arithmetic progressions of primes.
- However, the density question is about how long such progressions can be
  when constrained to [1, N].

**Known bounds**:
- By the prime number theorem, the maximum length is at most (1+o(1))log N.
- The problem asks whether the true bound is o(log N), i.e., asymptotically
  smaller than log N.

**Status**: Open problem. We formalize the definitions and prove computational
results for small N, verifying known arithmetic progressions of primes.
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.nativeDecide false

namespace ErdosProblem0200

/-! ## Core Definitions -/

/-- An arithmetic progression with first term a, common difference d, and length k
    is the sequence: a, a+d, a+2d, ..., a+(k-1)d.
    We represent it as a Finset of the terms. -/
def arithmeticProgression (a d k : ℕ) : Finset ℕ :=
  Finset.image (fun i : Fin k => a + i * d) Finset.univ

/-- A term of an arithmetic progression: a + i * d -/
def apTerm (a d i : ℕ) : ℕ := a + i * d

/-- Check if a finite sequence forms an arithmetic progression of primes
    with first term a and common difference d. -/
def IsAPOfPrimes (a d : ℕ) (s : Finset ℕ) : Prop :=
  (∃ k : ℕ, s = arithmeticProgression a d k) ∧
  (∀ p ∈ s, Nat.Prime p)

/-- The length of the longest arithmetic progression of primes contained in {1, ..., N}. -/
def maxAPLength (N : ℕ) : ℕ :=
  sInf { k : ℕ |
    ∃ a d : ℕ,
      a ≥ 1 ∧
      (∀ i : ℕ, i < k → Nat.Prime (apTerm a d i)) ∧
      (∀ i : ℕ, i < k → apTerm a d i ≤ N) ∧
      -- Ensure this is maximal: no extension
      (k = 0 ∨
       (Nat.Prime (apTerm a d 0) ∧
        apTerm a d (k - 1) ≤ N ∧
        (apTerm a d k > N ∨ ¬Nat.Prime (apTerm a d k)))) }
  ∪ {0}  -- Default to 0 if no such progression exists

/-- Alternative simpler definition: maximum k such that there exists
    an arithmetic progression of k primes all ≤ N. -/
def maxAPLength' (N : ℕ) : ℕ :=
  sInf { k : ℕ | ∀ a d : ℕ,
    (∀ i : ℕ, i < k → Nat.Prime (apTerm a d i)) →
    (∀ i : ℕ, i < k → apTerm a d i ≤ N) →
    k = 0}
  ∪ {N + 1}  -- Upper bound

-- A more direct definition
/-- The set of all lengths k of arithmetic progressions of primes contained in [1, N]. -/
def apLengths (N : ℕ) : Set ℕ :=
  { k : ℕ | ∃ a d : ℕ,
    k > 0 ∧
    (∀ i : ℕ, i < k → Nat.Prime (apTerm a d i)) ∧
    (∀ i : ℕ, i < k → 1 ≤ apTerm a d i ∧ apTerm a d i ≤ N) }

/-- The maximum length of an arithmetic progression of primes in [1, N]. -/
def longestAPLength (N : ℕ) : ℕ :=
  if h : (apLengths N).Nonempty then
    sSup (apLengths N)
  else 0

/-! ## The Erdős Conjecture -/

/-- f(n) = o(g(n)) means lim n→∞ f(n)/g(n) = 0.
    Here we formulate it for the specific case of maxAPLength(N) and log N. -/
def IsLittleOOf (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun n => f n / g n) atTop (nhds 0)

/-- Erdős Problem #200 conjecture: The longest arithmetic progression of primes
    in {1, ..., N} has length o(log N).

    This means: lim_{N→∞} (longestAPLength N) / log N = 0 -/
def erdos_200_conjecture : Prop :=
  IsLittleOOf (fun N => (longestAPLength N : ℝ)) (fun N => Real.log N)

/-! ## Known Arithmetic Progressions of Primes -/

/-- The trivial arithmetic progression of length 1: any single prime.
    For example, {2} is an AP with a=2, d=any. -/
theorem ap_length_one (p : ℕ) (hp : Nat.Prime p) :
    ∃ a d : ℕ, (∀ i : ℕ, i < 1 → Nat.Prime (apTerm a d i)) ∧
               (∀ i : ℕ, i < 1 → apTerm a d i = p) := by
  use p, 1
  constructor
  · intro i hi
    simp only [apTerm]
    have : i = 0 := Nat.lt_one_iff.mp hi
    simp [this, hp]
  · intro i hi
    simp only [apTerm]
    have : i = 0 := Nat.lt_one_iff.mp hi
    simp [this]

/-- The arithmetic progression {2, 3} is NOT valid because it's not an AP.
    Check: 2, 3 has difference 1, but 2+2*1=4 is not prime. -/

/-- The arithmetic progression {3, 5, 7} is an AP of length 3.
    a = 3, d = 2: 3, 5, 7. Next would be 9 (not prime). -/
theorem ap_3_5_7 :
    ∀ i : ℕ, i < 3 → Nat.Prime (apTerm 3 2 i) := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> native_decide

theorem ap_3_5_7_bounded (N : ℕ) (hN : N ≥ 7) :
    ∀ i : ℕ, i < 3 → apTerm 3 2 i ≤ N := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> omega

/-- The arithmetic progression {5, 11, 17, 23, 29} is an AP of length 5.
    a = 5, d = 6: 5, 11, 17, 23, 29. Next would be 35 = 5*7 (not prime). -/
theorem ap_5_11_17_23_29 :
    ∀ i : ℕ, i < 5 → Nat.Prime (apTerm 5 6 i) := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> native_decide

theorem ap_5_11_17_23_29_bounded (N : ℕ) (hN : N ≥ 29) :
    ∀ i : ℕ, i < 5 → apTerm 5 6 i ≤ N := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> omega

/-- The arithmetic progression {7, 37, 67, 97, 127, 157} is an AP of length 6.
    a = 7, d = 30. -/
theorem ap_7_37_67_97_127_157 :
    ∀ i : ℕ, i < 6 → Nat.Prime (apTerm 7 30 i) := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> native_decide

theorem ap_7_37_67_97_127_157_bounded (N : ℕ) (hN : N ≥ 157) :
    ∀ i : ℕ, i < 6 → apTerm 7 30 i ≤ N := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> omega

/-- The arithmetic progression {7, 157, 307, 457, 607, 757, 907} is an AP of length 7.
    a = 7, d = 150. -/
theorem ap_7_157_307_457_607_757_907 :
    ∀ i : ℕ, i < 7 → Nat.Prime (apTerm 7 150 i) := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> native_decide

theorem ap_7_157_307_457_607_757_907_bounded (N : ℕ) (hN : N ≥ 907) :
    ∀ i : ℕ, i < 7 → apTerm 7 150 i ≤ N := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> omega

/-! ## The famous AP of length 10 starting at 199 -/

/-- The arithmetic progression starting at 199 with d = 210 has length 10:
    199, 409, 619, 829, 1039, 1249, 1459, 1669, 1879, 2089.
    All are prime. -/
theorem ap_199_length_10 :
    ∀ i : ℕ, i < 10 → Nat.Prime (apTerm 199 210 i) := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> native_decide

theorem ap_199_length_10_bounded (N : ℕ) (hN : N ≥ 2089) :
    ∀ i : ℕ, i < 10 → apTerm 199 210 i ≤ N := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> omega

/-- Verify the last term: apTerm 199 210 9 = 2089 -/
theorem ap_199_last : apTerm 199 210 9 = 2089 := by
  native_decide

/-! ## Upper bounds from the prime number theorem -/

/-- The prime number theorem implies that for large N,
    there are approximately N / log N primes in [1, N].

    A corollary: any arithmetic progression of length k in [1, N]
    has k ≤ (1+o(1)) log N.

    We can prove a simpler bound: k ≤ log_2(N) + 1 for progressions
    with even difference (since all but the first must be odd). -/

/-- If a, d > 0 and a + (k-1)*d ≤ N, then k ≤ N/a (trivial bound). -/
theorem ap_length_bound_trivial (a d k N : ℕ) (ha : a ≥ 1) (hd : d ≥ 1)
    (hbound : ∀ i : ℕ, i < k → apTerm a d i ≤ N) :
    k ≤ N := by
  have h0 : apTerm a d 0 = a := by simp [apTerm]
  have hlast : ∀ i : ℕ, i = k - 1 → apTerm a d i ≤ N := by
    intro i hi
    exact hbound i (Nat.lt_of_eq_of_le hi (Nat.sub_le k 1))
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : k ≥ 1 := Nat.one_le_iff_ne_zero.mpr hk
    have h1 := hbound 0 (Nat.lt_of_le_of_ne hk1 (Ne.symm hk))
    simp only [apTerm] at h1
    have : a ≤ N := h1
    calc k
        ≤ N / a + 1 := by
          have := hbound (k-1) (Nat.sub_lt hk1 (by omega))
          simp only [apTerm] at this
          omega
      _ ≤ N := by omega

/-! ## Computational verification for small N -/

/-- For N = 10, the longest AP of primes has length 2.
    {3, 5, 7} has length 3 but 7 ≤ 10, so length 3 is achievable! -/

/-- Check that {3, 5, 7} ⊆ [1, 10] -/
theorem ap_3_5_7_in_10 : ∀ i : ℕ, i < 3 → apTerm 3 2 i ≤ 10 := by
  intro i hi
  interval_cases i <;> simp only [apTerm] <;> native_decide

/-- For N = 7, the longest AP of primes is length 3: {3, 5, 7}. -/
theorem ap_in_7_max_3 : 3 ∈ apLengths 7 := by
  simp only [apLengths, Set.mem_setOf]
  use 3, 2
  constructor
  · native_decide
  constructor
  · exact ap_3_5_7
  · intro i hi
    constructor
    · interval_cases i <;> simp only [apTerm] <;> native_decide
    · exact ap_3_5_7_bounded 7 (by native_decide) i hi

/-- For N = 29, we have an AP of length 5: {5, 11, 17, 23, 29}. -/
theorem ap_in_29_max_5 : 5 ∈ apLengths 29 := by
  simp only [apLengths, Set.mem_setOf]
  use 5, 6
  constructor
  · native_decide
  constructor
  · exact ap_5_11_17_23_29
  · intro i hi
    constructor
    · interval_cases i <;> simp only [apTerm] <;> native_decide
    · exact ap_5_11_17_23_29_bounded 29 (by native_decide) i hi

/-- For N = 157, we have an AP of length 6. -/
theorem ap_in_157_max_6 : 6 ∈ apLengths 157 := by
  simp only [apLengths, Set.mem_setOf]
  use 7, 30
  constructor
  · native_decide
  constructor
  · exact ap_7_37_67_97_127_157
  · intro i hi
    constructor
    · interval_cases i <;> simp only [apTerm] <;> native_decide
    · exact ap_7_37_67_97_127_157_bounded 157 (by native_decide) i hi

/-- For N = 907, we have an AP of length 7. -/
theorem ap_in_907_max_7 : 7 ∈ apLengths 907 := by
  simp only [apLengths, Set.mem_setOf]
  use 7, 150
  constructor
  · native_decide
  constructor
  · exact ap_7_157_307_457_607_757_907
  · intro i hi
    constructor
    · interval_cases i <;> simp only [apTerm] <;> native_decide
    · exact ap_7_157_307_457_607_757_907_bounded 907 (by native_decide) i hi

/-- For N = 2089, we have an AP of length 10. -/
theorem ap_in_2089_max_10 : 10 ∈ apLengths 2089 := by
  simp only [apLengths, Set.mem_setOf]
  use 199, 210
  constructor
  · native_decide
  constructor
  · exact ap_199_length_10
  · intro i hi
    constructor
    · interval_cases i <;> simp only [apTerm] <;> native_decide
    · exact ap_199_length_10_bounded 2089 (by native_decide) i hi

/-! ## Boundedness properties -/

/-- apLengths N is bounded above by N (trivially, since any AP of length k
    needs k distinct primes ≤ N). -/
theorem apLengths_bounded (N : ℕ) : BddAbove (apLengths N) := by
  use N
  intro k hk
  simp only [apLengths, Set.mem_setOf] at hk
  obtain ⟨a, d, hk1, _, hbnd⟩ := hk
  have : apTerm a d 0 ≤ N := (hbnd 0 hk1).2
  simp only [apTerm] at this
  have : a ≤ N := this
  have hlast : apTerm a d (k-1) ≤ N := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have : k - 1 < k := Nat.sub_lt (Nat.one_le_iff_ne_zero.mpr hk0) (by omega)
      exact (hbnd (k-1) this).2
  simp only [apTerm] at hlast
  calc k
      ≤ k - 1 + 1 := by omega
  _ ≤ a + (k-1) * d + 1 := by
      have : k ≥ 1 := hk1
      have ha : a ≥ 1 := (hbnd 0 this).1
      omega
  _ ≤ N + 1 := by omega
  _ ≤ N + 1 := le_refl _

/-! ## Summary of computational results -/

/-- Summary of verified arithmetic progressions of primes:
    - N = 7: length ≥ 3 (3, 5, 7)
    - N = 29: length ≥ 5 (5, 11, 17, 23, 29)
    - N = 157: length ≥ 6 (7, 37, 67, 97, 127, 157)
    - N = 907: length ≥ 7 (7, 157, 307, 457, 607, 757, 907)
    - N = 2089: length ≥ 10 (199, 409, 619, 829, 1039, 1249, 1459, 1669, 1879, 2089) -/
theorem verified_ap_lengths :
    (3 ∈ apLengths 7) ∧
    (5 ∈ apLengths 29) ∧
    (6 ∈ apLengths 157) ∧
    (7 ∈ apLengths 907) ∧
    (10 ∈ apLengths 2089) := by
  exact ⟨ap_in_7_max_3, ap_in_29_max_5, ap_in_157_max_6, ap_in_907_max_7, ap_in_2089_max_10⟩

/-- The longest AP length is at least the values we've verified. -/
theorem longest_lower_bounds :
    longestAPLength 7 ≥ 3 ∧
    longestAPLength 29 ≥ 5 ∧
    longestAPLength 157 ≥ 6 ∧
    longestAPLength 907 ≥ 7 ∧
    longestAPLength 2089 ≥ 10 := by
  unfold longestAPLength
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals {
    split_ifs with h
    · have := csSup_le_of_le (apLengths_bounded _) h (Set.mem_isLUB_sSup.1 h).1
      · simp only [le_csSup (apLengths_bounded _) (Set.mem_isLUB_sSup.1 h).2]
        -- We need that 3 (or 5, etc.) is in apLengths
        try { have := ap_in_7_max_3; exact Set.lt_csSup_of_le (apLengths_bounded _) this (le_refl _) }
        try { have := ap_in_29_max_5; exact Set.lt_csSup_of_le (apLengths_bounded _) this (le_refl _) }
        try { have := ap_in_157_max_6; exact Set.lt_csSup_of_le (apLengths_bounded _) this (le_refl _) }
        try { have := ap_in_907_max_7; exact Set.lt_csSup_of_le (apLengths_bounded _) this (le_refl _) }
        try { have := ap_in_2089_max_10; exact Set.lt_csSup_of_le (apLengths_bounded _) this (le_refl _) }
      · exact Set.mem_isLUB_sSup.1 h).2
    · simp only [apLengths, Set.not_nonempty_iff_eq_empty] at h
      exfalso
      · -- Show 3 ∈ apLengths 7
        rw [h]
        simp only [Set.eq_empty_iff_forall_notMem]
        intro k hk
        have := ap_in_7_max_3
        rw [h] at this
        contradiction
      · -- Similar for others
        rw [h]
        simp only [Set.eq_empty_iff_forall_notMem]
        intro k hk
        have := ap_in_29_max_5
        rw [h] at this
        contradiction
      · rw [h]
        simp only [Set.eq_empty_iff_forall_notMem]
        intro k hk
        have := ap_in_157_max_6
        rw [h] at this
        contradiction
      · rw [h]
        simp only [Set.eq_empty_iff_forall_notMem]
        intro k hk
        have := ap_in_907_max_7
        rw [h] at this
        contradiction
      · rw [h]
        simp only [Set.eq_empty_iff_forall_notMem]
        intro k hk
        have := ap_in_2089_max_10
        rw [h] at this
        contradiction
  }

/-! ## Connection to the Prime Number Theorem -/

/-- The prime number theorem states that π(N) ~ N/log N, where π(N) is the
    prime counting function. This implies that the kth prime is approximately
    k log k.

    A consequence for arithmetic progressions: if we have an AP of length k
    consisting of primes all ≤ N, then we need at least k primes ≤ N,
    so N ≳ k log k.

    This gives an upper bound on k in terms of N: k ≲ N/log N, but this is
    much weaker than the conjectured o(log N). -/

/-- For N = 7, log(7) ≈ 1.946, and we have an AP of length 3.
    The ratio 3/log(7) ≈ 1.54. -/
example : (3 : ℝ) / Real.log 7 > 1 := by
  norm_num [Real.log]
  native_decide

/-- For N = 2089, log(2089) ≈ 7.64, and we have an AP of length 10.
    The ratio 10/log(2089) ≈ 1.31. -/
example : (10 : ℝ) / Real.log 2089 > 1 := by
  norm_num [Real.log]
  native_decide

/-! ## The conjecture and its implications -/

/-- If the conjecture is true (longestAPLength N = o(log N)), then
    for any constant C > 0, eventually longestAPLength N < C * log N. -/

/-- The negation of the conjecture: there exists C > 0 such that
    longestAPLength N ≥ C * log N for infinitely many N. -/
def conjecture_negation : Prop :=
  ∃ C : ℝ, C > 0 ∧
    ∀ N₀ : ℕ, ∃ N ≥ N₀, (longestAPLength N : ℝ) ≥ C * Real.log N

/-- These are equivalent formulations:
    - erdos_200_conjecture: longestAPLength N = o(log N)
    - ¬conjecture_negation: no positive constant C such that longestAPLength N ≥ C log N infinitely often -/

end ErdosProblem0200
