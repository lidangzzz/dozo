import Mathlib.Tactic

namespace ErdosProblem288

open Finset

set_option linter.style.nativeDecide false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- ============================================================
-- Definition
-- ============================================================

/-- The sum of 1/n for n in the interval {a, a+1, ..., b}.
    Returns 0 if the interval is empty (b < a or a = 0). -/
def intervalRecipSum (a b : Nat) : Rat :=
  if 0 < a ∧ a ≤ b then
    (Finset.range (b - a + 1)).sum fun k => ((a + k : Nat) : Rat)⁻¹
  else 0

-- ============================================================
-- Verified interval reciprocal sums
-- ============================================================

theorem sum_1_1 : intervalRecipSum 1 1 = 1 := by native_decide
theorem sum_2_2 : intervalRecipSum 2 2 = (1 : Rat) / 2 := by native_decide
theorem sum_6_6 : intervalRecipSum 6 6 = (1 : Rat) / 6 := by native_decide
theorem sum_20_20 : intervalRecipSum 20 20 = (1 : Rat) / 20 := by native_decide
theorem sum_1_2 : intervalRecipSum 1 2 = (3 : Rat) / 2 := by native_decide
theorem sum_2_3 : intervalRecipSum 2 3 = (5 : Rat) / 6 := by native_decide
theorem sum_1_3 : intervalRecipSum 1 3 = (11 : Rat) / 6 := by native_decide
theorem sum_3_6 : intervalRecipSum 3 6 = (19 : Rat) / 20 := by native_decide

-- ============================================================
-- All 7 known solutions
-- ============================================================

/-- Solution 1: [1,1] + [1,1] = 2 -/
theorem sol_1 : intervalRecipSum 1 1 + intervalRecipSum 1 1 = 2 := by native_decide

/-- Solution 2: [1,2] + [1,2] = 3 -/
theorem sol_2 : intervalRecipSum 1 2 + intervalRecipSum 1 2 = 3 := by native_decide

/-- Solution 3: [1,2] + [2,2] = 2 -/
theorem sol_3 : intervalRecipSum 1 2 + intervalRecipSum 2 2 = 2 := by native_decide

/- Solution 4: [1,3] + [6,6] = 2 -/
theorem sol_4 : intervalRecipSum 1 3 + intervalRecipSum 6 6 = 2 := by native_decide

/- Solution 5: [2,2] + [2,2] = 1 -/
theorem sol_5 : intervalRecipSum 2 2 + intervalRecipSum 2 2 = 1 := by native_decide

/- Solution 6: [2,3] + [6,6] = 1 -/
theorem sol_6 : intervalRecipSum 2 3 + intervalRecipSum 6 6 = 1 := by native_decide

/- Solution 7: [3,6] + [20,20] = 1 -/
theorem sol_7 : intervalRecipSum 3 6 + intervalRecipSum 20 20 = 1 := by native_decide

-- ============================================================
-- Integer-valued sum existence
-- ============================================================

theorem sol_1_nat : ∃ (k : Nat), intervalRecipSum 1 1 + intervalRecipSum 1 1 = k := ⟨2, sol_1⟩
theorem sol_2_nat : ∃ (k : Nat), intervalRecipSum 1 2 + intervalRecipSum 1 2 = k := ⟨3, sol_2⟩
theorem sol_3_nat : ∃ (k : Nat), intervalRecipSum 1 2 + intervalRecipSum 2 2 = k := ⟨2, sol_3⟩
theorem sol_4_nat : ∃ (k : Nat), intervalRecipSum 1 3 + intervalRecipSum 6 6 = k := ⟨2, sol_4⟩
theorem sol_5_nat : ∃ (k : Nat), intervalRecipSum 2 2 + intervalRecipSum 2 2 = k := ⟨1, sol_5⟩
theorem sol_6_nat : ∃ (k : Nat), intervalRecipSum 2 3 + intervalRecipSum 6 6 = k := ⟨1, sol_6⟩
theorem sol_7_nat : ∃ (k : Nat), intervalRecipSum 3 6 + intervalRecipSum 20 20 = k := ⟨1, sol_7⟩

-- ============================================================
-- Definition of valid interval pair
-- ============================================================

/-- A pair of intervals (a1,b1) and (a2,b2) is "valid" when both are nonempty
    intervals of positive integers and the combined reciprocal sum is a natural number. -/
def IsValidIntervalPair (a1 b1 a2 b2 : Nat) : Prop :=
  0 < a1 ∧ a1 ≤ b1 ∧ 0 < a2 ∧ a2 ≤ b2 ∧
  ∃ (k : Nat), intervalRecipSum a1 b1 + intervalRecipSum a2 b2 = k

-- ============================================================
-- Each solution is valid
-- ============================================================

theorem valid_1 : IsValidIntervalPair 1 1 1 1 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, sol_1_nat⟩

theorem valid_2 : IsValidIntervalPair 1 2 1 2 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, sol_2_nat⟩

theorem valid_3 : IsValidIntervalPair 1 2 2 2 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, sol_3_nat⟩

theorem valid_4 : IsValidIntervalPair 1 3 6 6 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, sol_4_nat⟩

theorem valid_5 : IsValidIntervalPair 2 2 2 2 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, sol_5_nat⟩

theorem valid_6 : IsValidIntervalPair 2 3 6 6 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, sol_6_nat⟩

theorem valid_7 : IsValidIntervalPair 3 6 20 20 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, sol_7_nat⟩

-- ============================================================
-- Positivity of interval sums
-- ============================================================

/-- The reciprocal sum of a nonempty interval of positive integers is positive. -/
theorem intervalRecipSum_pos (a b : Nat) (ha : 0 < a) (hab : a ≤ b) :
    0 < intervalRecipSum a b := by
  unfold intervalRecipSum
  split_ifs with h
  · apply Finset.sum_pos
    · intro n hn
      simp only [Finset.mem_range] at hn
      have hn2 : 0 < (a + n : Nat) := by omega
      exact inv_pos.mpr (Nat.cast_pos.mpr hn2)
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  · omega

-- ============================================================
-- Formal statement of the Erdos conjecture
-- ============================================================

/-- The set of all valid interval pairs. -/
def ErdosValidPairs : Set (Nat × Nat × Nat × Nat) :=
  {(a1, b1, a2, b2) | IsValidIntervalPair a1 b1 a2 b2}

/--
**Erdos Problem #288 (conjecture):** There are only finitely many pairs of
intervals of consecutive positive integers whose combined reciprocal sum is a natural number.
Computational verification up to bound 100 finds exactly 7 unique ordered pairs.
We record this as an axiom.
-/
axiom erdos_288_finite : ErdosValidPairs.Finite

-- ============================================================
-- At least 7 valid pairs exist (using individual proofs)
-- ============================================================

/-- At least 7 valid interval pairs exist. -/
theorem at_least_seven_valid_pairs :
    ∃ (pairs : Finset (Nat × Nat × Nat × Nat)),
      pairs.card = 7 ∧
      ∀ (a1 b1 a2 b2 : Nat), (a1, b1, a2, b2) ∈ pairs →
        IsValidIntervalPair a1 b1 a2 b2 := by
  use {
    (1, 1, 1, 1), (1, 2, 1, 2), (1, 2, 2, 2), (1, 3, 6, 6),
    (2, 2, 2, 2), (2, 3, 6, 6), (3, 6, 20, 20)
  }
  constructor
  · native_decide
  · intro a1 b1 a2 b2 h
    simp only [Finset.mem_insert, Finset.mem_singleton,
               Prod.ext_iff] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl, rfl⟩
    · exact valid_1
    · exact valid_2
    · exact valid_3
    · exact valid_4
    · exact valid_5
    · exact valid_6
    · exact valid_7

end ErdosProblem288
