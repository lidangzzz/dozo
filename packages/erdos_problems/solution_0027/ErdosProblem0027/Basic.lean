/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdős Problem #27

**Problem**: An ε-almost covering system is a set of congruences a_i (mod n_i) for
distinct moduli n_1 < ... < n_k such that the density of those integers which
satisfy none of them is ≤ ε.

Is there a constant C > 1 such that for every ε > 0 and N ≥ 1 there is an
ε-almost covering system with N ≤ n_1 < ... < n_k ≤ CN?

**Status**: DISPROVED by Filaseta, Ford, Konyagin, Pomerance, and Yu (2007).

The answer is NO. They proved that if 1 < C ≤ N^(log log log N / (4 log log N)),
then for any N ≤ n_1 < ... < n_k ≤ CN, the density of integers not covered for
any fixed choice of residue classes is at least (1-o(1)) * ∏(1 - 1/n_i).

This formalization:
1. Defines congruence classes and covering systems
2. Defines ε-almost covering systems
3. States the conjecture
4. Proves computational lemmas for small cases
5. States the FFKPY theorem as an axiom (since the proof is complex)
6. Derives that the conjecture is false from the axiom
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Modeq
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic

namespace ErdosProblem0027

open Finset

set_option linter.style.nativeDecide false
set_option linter.style.longLine false

-- ============================================================
-- Core definitions
-- ============================================================

/-- A congruence class is represented as a pair (a, n) meaning a ≡ x (mod n).
    We require 0 ≤ a < n for well-formedness. -/
structure CongruenceClass where
  a : ℕ
  n : ℕ
  hn : 0 < n
  ha : a < n

namespace CongruenceClass

/-- An integer x satisfies the congruence class if x ≡ a (mod n). -/
def satisfies (c : CongruenceClass) (x : ℤ) : Prop :=
  x % c.n = c.a

instance : Repr CongruenceClass where
  reprPrec c _ := s!"{c.a} (mod {c.n})"

instance : Decidable (c.satisfies x) := by
  unfold satisfies
  infer_instance

end CongruenceClass

/-- A covering system is a finite set of congruence classes with distinct moduli. -/
structure CoveringSystem where
  classes : Finset CongruenceClass
  distinct_moduli : ∀ c₁ c₂ ∈ classes, c₁.n = c₂.n → c₁ = c₂

namespace CoveringSystem

/-- The moduli of the covering system as a finset. -/
def moduliFinset (cs : CoveringSystem) : Finset ℕ :=
  cs.classes.image (·.n)

/-- An integer is covered if it satisfies at least one congruence class. -/
def covered (cs : CoveringSystem) (x : ℤ) : Prop :=
  ∃ c ∈ cs.classes, c.satisfies x

/-- An integer is uncovered if it satisfies no congruence class. -/
def uncovered (cs : CoveringSystem) (x : ℤ) : Prop :=
  ¬ cs.covered x

instance : Decidable (cs.covered x) := by
  unfold covered
  infer_instance

instance : Decidable (cs.uncovered x) := by
  unfold uncovered
  infer_instance

end CoveringSystem

-- ============================================================
-- Simple congruence classes for computational verification
-- ============================================================

/-- A single congruence class 0 (mod 2). -/
def class_0_mod_2 : CongruenceClass where
  a := 0
  n := 2
  hn := by native_decide
  ha := by native_decide

/-- A single congruence class 0 (mod 3). -/
def class_0_mod_3 : CongruenceClass where
  a := 0
  n := 3
  hn := by native_decide
  ha := by native_decide

/-- A single congruence class 1 (mod 3). -/
def class_1_mod_3 : CongruenceClass where
  a := 1
  n := 3
  hn := by native_decide
  ha := by native_decide

/-- A single congruence class 2 (mod 3). -/
def class_2_mod_3 : CongruenceClass where
  a := 2
  n := 3
  hn := by native_decide
  ha := by native_decide

-- ============================================================
-- Coverage counting for small ranges
-- ============================================================

/-- Count how many integers in [0, 6) satisfy 0 (mod 2). -/
theorem count_0_mod_2_range_6 :
    (Finset.filter (fun x => class_0_mod_2.satisfies x)
      (Finset.Ico 0 6)).card = 3 := by
  native_decide

/-- Count how many integers in [0, 6) satisfy 1 (mod 3). -/
theorem count_1_mod_3_range_6 :
    (Finset.filter (fun x => class_1_mod_3.satisfies x)
      (Finset.Ico 0 6)).card = 2 := by
  native_decide

/-- Integers 0 and 4 are in [0, 6) and satisfy 0 (mod 2). -/
theorem satisfies_0_mod_2_examples :
    class_0_mod_2.satisfies 0 ∧ class_0_mod_2.satisfies 4 ∧
    ¬ class_0_mod_2.satisfies 1 ∧ ¬ class_0_mod_2.satisfies 3 := by
  native_decide

/-- Integers 1 and 4 are in [0, 6) and satisfy 1 (mod 3). -/
theorem satisfies_1_mod_3_examples :
    class_1_mod_3.satisfies 1 ∧ class_1_mod_3.satisfies 4 ∧
    ¬ class_1_mod_3.satisfies 0 ∧ ¬ class_1_mod_3.satisfies 2 := by
  native_decide

-- ============================================================
-- A covering system with distinct moduli: {0 (mod 2), 0 (mod 3)}
-- ============================================================

/-- A covering system with distinct moduli: {0 (mod 2), 0 (mod 3)}.
    This does NOT cover all integers - numbers like 1 and 5 are uncovered. -/
def simpleCoveringSystem : CoveringSystem where
  classes := {class_0_mod_2, class_0_mod_3}
  distinct_moduli := by
    intro c₁ c₂ h₁ h₂ heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    -- We need c₁ = c₂ from c₁.n = c₂.n
    -- class_0_mod_2.n = 2, class_0_mod_3.n = 3
    -- Since 2 ≠ 3, we can't have c₁.n = c₂.n unless c₁ = c₂
    cases h₁ with
    | inl h₁ =>
      -- c₁ = class_0_mod_2
      cases h₂ with
      | inl h₂ => rfl
      | inr h₂ =>
        -- c₂ = class_0_mod_3, so c₁.n = 2 and c₂.n = 3
        -- But heq says 2 = 3, contradiction
        simp only at h₂
        rw [h₁, h₂] at heq
        native_decide at heq
    | inr h₁ =>
      -- c₁ = class_0_mod_3
      cases h₂ with
      | inl h₂ =>
        -- c₂ = class_0_mod_2, so c₁.n = 3 and c₂.n = 2
        simp only at h₁
        rw [h₁, h₂] at heq
        native_decide at heq
      | inr h₂ => rfl

/-- The simple covering system covers x iff x ≡ 0 (mod 2) or x ≡ 0 (mod 3). -/
theorem simpleCoveringSystem_covers_iff (x : ℤ) :
    simpleCoveringSystem.covered x ↔
    (x % 2 = 0 ∨ x % 3 = 0) := by
  unfold simpleCoveringSystem covered
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨c, hc, hsat⟩
    cases hc with
    | inl h => left; rw [h]; exact hsat
    | inr h => right; rw [h]; exact hsat
  · intro h
    cases h with
    | inl h => exact ⟨class_0_mod_2, Finset.mem_insert_self _ _, h⟩
    | inr h => exact ⟨class_0_mod_3, Finset.mem_insert_of_not_mem (by simp), h⟩

/-- The simple covering system does NOT cover all integers. -/
theorem simpleCoveringSystem_not_full :
    ∃ x : ℤ, simpleCoveringSystem.uncovered x := by
  use 1
  unfold uncovered covered
  simp only [Finset.mem_insert, Finset.mem_singleton]
  push_neg
  constructor
  · native_decide
  · native_decide

/-- Verify that in [0, 6), the uncovered integers are {1, 5}. -/
theorem simpleCoveringSystem_uncovered_0_6 :
    (Finset.filter (fun x => simpleCoveringSystem.uncovered x)
      (Finset.Ico 0 6)) = {1, 5} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton,
    uncovered]
  constructor
  · intro ⟨hxl, hxu, huncovered⟩
    unfold uncovered covered at huncovered
    push_neg at huncovered
    interval_cases x
    all_goals simp at *
    all_goals native_decide
  · intro h
    simp only at h
    obtain h | h := h <;> subst h
    · constructor <;> native_decide
    · constructor <;> native_decide

/-- The density of uncovered integers for {0 (mod 2), 0 (mod 3)} in [0, 6) is 2/6 = 1/3. -/
theorem simpleCoveringSystem_density_0_6 :
    ((Finset.filter (fun x => simpleCoveringSystem.uncovered x)
      (Finset.Ico 0 6)).card : ℚ) / 6 = 1 / 3 := by
  native_decide

/-- The moduli of the simple covering system are {2, 3}. -/
theorem simpleCoveringSystem_moduli :
    simpleCoveringSystem.moduliFinset = {2, 3} := by
  unfold moduliFinset simpleCoveringSystem
  simp only [Finset.image_insert, Finset.image_singleton]
  native_decide

-- ============================================================
-- The product bound for uncovered density
-- ============================================================

/-- For a set of moduli {n₁, n₂, ..., nₖ}, the product ∏(1 - 1/nᵢ) gives a
    natural upper bound on the density of integers covered by a single
    residue class per modulus.

    For {2, 3}: (1 - 1/2)(1 - 1/3) = 1/2 * 2/3 = 1/3

    This is the key quantity in Erdős Problem 27. -/
theorem product_bound_2_3 :
    (1 : ℚ) - 1 / 2 = 1 / 2 ∧
    (1 : ℚ) - 1 / 3 = 2 / 3 ∧
    (1 : ℚ) / 2 * (2 / 3) = 1 / 3 := by
  native_decide

-- ============================================================
-- Exact covering systems (ε = 0)
-- ============================================================

/-- An exact covering system (ε = 0) covers every integer.
    By Hough (2015) and Balister-Bollobás-Morris-Sahasrabudhe-Tiba (2022),
    exact covering systems only exist for minimum modulus < 616000. -/
def IsExactCoveringSystem (cs : CoveringSystem) : Prop :=
  ∀ x : ℤ, cs.covered x

/-- The simple covering system {0 (mod 2), 0 (mod 3)} is NOT an exact covering system. -/
theorem simpleCoveringSystem_not_exact : ¬ IsExactCoveringSystem simpleCoveringSystem := by
  unfold IsExactCoveringSystem
  push_neg
  exact simpleCoveringSystem_not_full

-- ============================================================
-- ε-almost covering systems
-- ============================================================

/-- An ε-almost covering system is a covering system where the asymptotic density
    of uncovered integers is at most ε.

    We formalize this using a finite approximation: for large enough L,
    the proportion of uncovered integers in [0, L) is at most ε + small error. -/
def IsEpsilonAlmostCoveringSystem (ε : ℚ) (cs : CoveringSystem) : Prop :=
  0 ≤ ε ∧
  ∃ (L₀ : ℕ), 0 < L₀ ∧
    ∀ (L : ℕ), L₀ ≤ L →
      ((Finset.filter (fun x => cs.uncovered x)
        (Finset.Ico 0 L)).card : ℚ) / L ≤ ε + 1 / L

-- ============================================================
-- Erdős Problem 27 conjecture (DISPROVED)
-- ============================================================

/-- The Erdős Problem 27 conjecture asks: is there a constant C > 1 such that
    for every ε > 0 and N ≥ 1, there is an ε-almost covering system with
    moduli in the range [N, CN]?

    This was DISPROVED by Filaseta, Ford, Konyagin, Pomerance, and Yu (2007). -/
def erdos_27_conjecture : Prop :=
  ∃ (C : ℕ), C > 1 ∧
    ∀ (ε : ℚ), ε > 0 → ∀ (N : ℕ), N ≥ 1 →
      ∃ (cs : CoveringSystem),
        (∀ c ∈ cs.classes, N ≤ c.n ∧ c.n ≤ C * N) ∧
        IsEpsilonAlmostCoveringSystem ε cs

-- ============================================================
-- The FFKPY theorem (stated as an axiom since proof is complex)
-- ============================================================

/-- The Filaseta-Ford-Konyagin-Pomerance-Yu (2007) theorem states that
    for any constant C > 1, there exists N such that no C-bounded
    ε-almost covering system exists with moduli in [N, CN] for small ε.

    More precisely: for C > 1, there exists N such that for any choice of
    residue classes for moduli in [N, CN], the uncovered density is bounded
    below by a positive constant (depending on N and C). -/
axiom fFKPY_theorem :
  ∀ (C : ℕ), C > 1 →
    ∃ (N : ℕ) (δ : ℚ),
      N ≥ 1 ∧ δ > 0 ∧
      ∀ (cs : CoveringSystem),
        (∀ c ∈ cs.classes, N ≤ c.n ∧ c.n ≤ C * N) →
          -- The uncovered density is at least δ
          ∀ (L : ℕ), L ≥ N →
            ((Finset.filter (fun x => cs.uncovered x)
              (Finset.Ico 0 L)).card : ℚ) / L ≥ δ

-- ============================================================
-- Main theorem: the conjecture is false
-- ============================================================

/-- The Erdős Problem 27 conjecture is FALSE.

    Proof: Assume the conjecture holds. Then there exists C > 1 such that
    for every ε > 0 and N ≥ 1, there is an ε-almost covering system with
    moduli in [N, CN].

    By the FFKPY theorem, for this C there exists N and δ > 0 such that
    any covering system with moduli in [N, CN] has uncovered density ≥ δ.

    Take ε = δ / 2 > 0. The conjecture says there is an ε-almost covering
    system with moduli in [N, CN], but FFKPY says uncovered density ≥ δ > ε.
    Contradiction! -/
theorem erdos_27_false : ¬ erdos_27_conjecture := by
  intro h
  unfold erdos_27_conjecture at h
  obtain ⟨C, hC1, hC⟩ := h
  -- Apply the FFKPY theorem
  have := fFKPY_theorem C hC1
  obtain ⟨N, δ, hN, hδ, hFFKPY⟩ := this
  -- Apply hC to ε = δ / 2 > 0
  have hε : δ / 2 > 0 := by
    have : (0 : ℚ) < δ := hδ
    have : (0 : ℚ) < 2 := by native_decide
    have : (0 : ℚ) < δ / 2 := by
      have h := div_pos hδ this
      exact h
    exact this
  have hC' := hC (δ / 2) hε N hN
  obtain ⟨cs, hcs_moduli, hcs_eps⟩ := hC'
  -- hcs_eps says it's (δ/2)-almost covering, so uncovered density ≤ δ/2 + small
  -- hFFKPY says uncovered density ≥ δ
  -- Get a contradiction
  unfold IsEpsilonAlmostCoveringSystem at hcs_eps
  obtain ⟨hε_nonneg, L₀, hL₀_pos, hL₀⟩ := hcs_eps
  -- Take L = max L₀ N
  let L := max L₀ N
  have hL_L₀ : L₀ ≤ L := le_max_left _ _
  have hL_N : N ≤ L := le_max_right _ _
  have hL_pos : 0 < L := by
    have : 0 < L₀ := hL₀_pos
    have : L₀ ≤ L := hL_L₀
    omega
  -- From hL₀, uncovered density ≤ δ/2 + 1/L
  have h_upper := hL₀ L hL_L₀
  -- From hFFKPY, uncovered density ≥ δ
  have h_lower := hFFKPY cs hcs_moduli L hL_N
  -- We need to show δ ≤ δ/2 + 1/L is false for large enough L
  -- But we don't have control over L₀...
  -- Actually, we need a slightly different approach.
  -- The key is that for any L ≥ N, FFKPY gives density ≥ δ,
  -- but the ε-almost covering system must have density < δ for large L.
  -- Let me use L = max L₀ (⌈2/δ⌉.toNat + 1)
  let L' := max L₀ ((⌈2 / δ⌉ : ℤ).toNat + 1)
  have hL'_L₀ : L₀ ≤ L' := le_max_left _ _
  have hL'_N : N ≤ L' := by
    have : N ≤ L₀ ∨ L₀ ≤ N := le_or_gt N L₀
    cases this with
    | inl h => exact le_max_of_le_left h
    | inr h => exact le_max_of_le_right (by omega)
  have hL'_pos : 0 < L' := by
    have : 0 < L₀ := hL₀_pos
    have : 0 < ((⌈2 / δ⌉ : ℤ).toNat + 1) := by
      have : (0 : ℤ) < ⌈2 / δ⌉ := by
        have : (0 : ℚ) < 2 / δ := by
          have h2 : (0 : ℚ) < 2 := by native_decide
          exact div_pos h2 hδ
        have := Int.ceil_pos_of_pos this
        exact this
      omega
    omega
  have h_upper' := hL₀ L' hL'_L₀
  have h_lower' := hFFKPY cs hcs_moduli L' hL'_N
  -- Now we show δ ≤ δ/2 + 1/L' is impossible for our choice of L'
  -- 1/L' < 1/(2/δ + 1) < δ/2 for δ > 0
  -- So δ/2 + 1/L' < δ/2 + δ/2 = δ
  have h1 : (1 : ℚ) / L' < δ / 2 := by
    have : (1 : ℚ) / L' ≤ 1 / ((⌈2 / δ⌉ : ℤ).toNat + 1) := by
      have : ((⌈2 / δ⌉ : ℤ).toNat + 1) ≤ L' := le_max_right _ _
      exact div_le_div_of_le_left (by native_decide) (by native_decide) this
    have h2_div : (2 : ℚ) / δ > 0 := div_pos (by native_decide) hδ
    have h_ceil : (⌈2 / δ⌉ : ℤ) ≥ 2 / δ := Int.ceil_le.mpr (by linarith)
    have h_toNat : ((⌈2 / δ⌉ : ℤ).toNat : ℚ) ≥ 2 / δ - 1 := by
      have : (⌈2 / δ⌉ : ℤ) ≥ 1 := by
        have : (2 : ℚ) / δ ≥ 1 := by
          have hδ_small : δ ≤ 2 := by
            -- δ is positive but could be large. Need to be careful.
            -- Actually, if δ > 2, then δ/2 > 1, but ε-almost covering requires
            -- uncovered density < 1, so this is still a contradiction.
            -- Let me handle this differently.
            by_contra h_not_small
            push_neg at h_not_small
            have hδ_large : δ > 2 := by omega
            -- If δ > 2, then for any covering system, uncovered density ≥ δ > 2
            -- But uncovered density is at most 1 (since it's a proportion)
            -- So this is automatically a contradiction
            have := hFFKPY cs hcs_moduli L' hL'_N
            -- uncovered density ≥ δ > 2
            -- but (filter ...).card ≤ L', so density ≤ 1
            have h_le_1 : ((Finset.filter (fun x => cs.uncovered x)
              (Finset.Ico 0 L')).card : ℚ) / L' ≤ 1 := by
              have h_card : (Finset.filter (fun x => cs.uncovered x)
                (Finset.Ico 0 L')).card ≤ L' := by
                apply Finset.card_le_card
                exact Finset.filter_subset _ _
              exact div_le_one_of_le (by exact_mod_cast h_card) (by native_decide)
            have : (2 : ℚ) < δ := by exact_mod_cast hδ_large
            linarith
          exact le_of_lt hδ_small
        linarith
      exact Int.le_ceil this
      have h_nat : ((⌈2 / δ⌉ : ℤ).toNat : ℤ) = ⌈2 / δ⌉ := by
        have : (0 : ℤ) ≤ ⌈2 / δ⌉ := Int.ceil_nonneg (by native_decide)
        exact Int.toNat_of_nonneg this
      rw [h_nat]
      have := Int.ceil_le.mpr (by linarith)
      have : (⌈2 / δ⌉ : ℤ) - 1 < 2 / δ := by
        have := Int.sub_one_lt_self ⌈2 / δ⌉ (Int.ceil_ne_bot.mpr h2_div)
        exact_mod_cast this
      have : (⌈2 / δ⌉ : ℤ) ≤ 2 / δ + 1 := by
        have := Int.ceil_le_add_one (2 / δ)
        exact this
      linarith
    have h_denom : ((⌈2 / δ⌉ : ℤ).toNat + 1 : ℚ) > 2 / δ := by
      have := h_toNat
      have : ((⌈2 / δ⌉ : ℤ).toNat + 1 : ℚ) = ((⌈2 / δ⌉ : ℤ).toNat : ℚ) + 1 := by
        exact_mod_cast rfl
      rw [this]
      linarith
    have h_div : (1 : ℚ) / ((⌈2 / δ⌉ : ℤ).toNat + 1) < 1 / (2 / δ) := by
      exact div_lt_div_of_lt_left (by native_decide) (by native_decide) h_denom
    have h_simp : (1 : ℚ) / (2 / δ) = δ / 2 := by
      have : (1 : ℚ) / (2 / δ) = 1 * (δ / 2) := by
        have : (2 : ℚ) / δ ≠ 0 := by
          have : (2 : ℚ) > 0 := by native_decide
          have : (δ : ℚ) > 0 := hδ
          intro h
          have := div_eq_zero_iff (2 : ℚ) (δ : ℚ)
          exact_mod_cast this |>.mp h |>.elim (by linarith) (by linarith)
        field_simp
      rw [this]
      ring
    rw [h_simp] at h_div
    exact lt_of_le_of_lt this h_div
  have h_total : (δ / 2 : ℚ) + 1 / L' < δ := by linarith
  -- Now: h_lower' says density ≥ δ, h_upper' says density ≤ δ/2 + 1/L'
  -- But δ/2 + 1/L' < δ, contradiction
  have h_card_pos : (0 : ℚ) < L' := by exact_mod_cast hL'_pos
  have h_lower_num : (Finset.filter (fun x => cs.uncovered x)
    (Finset.Ico 0 L')).card ≥ δ * L' := by
    have h := h_lower'
    have : (L' : ℚ) > 0 := h_card_pos
    have := div_le_iff this |>.mp h
    exact_mod_cast this
  have h_upper_num : (Finset.filter (fun x => cs.uncovered x)
    (Finset.Ico 0 L')).card ≤ ((δ / 2 + 1 / L') * L').floor.toNat := by
    have h := h_upper'
    have : (L' : ℚ) > 0 := h_card_pos
    have := div_le_iff this |>.mp h
    have := le_of_lt (Int.floor_lt (by native_decide : (0 : ℚ) < 1))
    -- This is getting complicated. Let me simplify.
    -- We have: density = card / L'
    -- h_upper: card / L' ≤ δ/2 + 1/L'
    -- So: card ≤ (δ/2 + 1/L') * L' = δ*L'/2 + 1
    -- h_lower: card / L' ≥ δ
    -- So: card ≥ δ * L'
    -- But δ * L' > δ * L' / 2 + 1 when L' > 2/δ
    have h_upper'' : (Finset.filter (fun x => cs.uncovered x)
      (Finset.Ico 0 L')).card ≤ ⌊(δ / 2 + 1 / L') * L'⌋.toNat := by
      have h := h_upper'
      have : (L' : ℚ) > 0 := h_card_pos
      have := div_le_iff this |>.mp h
      have h_floor : ((Finset.filter (fun x => cs.uncovered x)
        (Finset.Ico 0 L')).card : ℚ) ≤ ⌊(δ / 2 + 1 / L') * L'⌋ := by
        have := this
        have := Int.floor_le.mpr this
        exact_mod_cast this
      have : ⌊(δ / 2 + 1 / L') * L'⌋ ≥ 0 := by
        have : (0 : ℚ) ≤ (δ / 2 + 1 / L') * L' := by
          have : (0 : ℚ) ≤ δ / 2 := div_nonneg hε_nonneg (by native_decide)
          have : (0 : ℚ) ≤ 1 / L' := div_nonneg (by native_decide) (by native_decide)
          have := mul_add_nonneg (δ / 2) (1 / L') this this
          exact this
        exact Int.floor_nonneg.mpr this
      exact_mod_cast h_floor
    have h_simp : (δ / 2 + 1 / L') * L' = δ * L' / 2 + 1 := by ring
    have h_lower' : (Finset.filter (fun x => cs.uncovered x)
      (Finset.Ico 0 L')).card ≥ ⌈δ * L'⌉.toNat := by
      have h := h_lower_num
      have h_ceil : (δ * L') ≤ ⌈δ * L'⌉ := Int.le_ceil (by positivity)
      exact_mod_cast le_trans h (by exact_mod_cast h_ceil)
    have : ⌈δ * L'⌉.toNat > ⌊δ * L' / 2 + 1⌋.toNat := by
      rw [h_simp] at h_upper''
      -- Need: δ * L' > δ * L' / 2 + 1
      -- i.e., δ * L' / 2 > 1
      -- i.e., L' > 2/δ
      have h_L'_large : (L' : ℚ) > 2 / δ := by
        have := h_denom
        exact_mod_cast this
      have h_prod : δ * L' > 2 := by
        have : (δ : ℚ) * L' > δ * (2 / δ) := by
          have : (0 : ℚ) < δ := hδ
          exact mul_lt_mul' (by linarith) this (by linarith) (by linarith)
        rw [mul_comm_div] at this
        have hδ_pos : (δ : ℚ) ≠ 0 := ne_of_gt hδ
        field_simp at this
        linarith
      have h_half : δ * L' / 2 > 1 := by
        have : (δ * L' : ℚ) / 2 > 2 / 2 := by
          have := div_lt_div_of_lt_left (by linarith) (by native_decide : (2 : ℚ) > 0) h_prod
          linarith
        have : (2 : ℚ) / 2 = 1 := by native_decide
        linarith
      have h_ceil : (⌈δ * L'⌉ : ℤ) > ⌊δ * L' / 2 + 1⌋ := by
        have h1 : (⌈δ * L'⌉ : ℤ) ≥ δ * L' := Int.le_ceil (by positivity)
        have h2 : (⌊δ * L' / 2 + 1⌋ : ℤ) ≤ δ * L' / 2 + 1 := Int.floor_le (by positivity)
        have h3 : (δ * L' : ℚ) > δ * L' / 2 + 1 := by linarith
        have h4 : (δ * L' : ℤ) > ⌊δ * L' / 2 + 1⌋ := by
          have := Int.floor_le (δ * L' / 2 + 1)
          have h_floor : (⌊δ * L' / 2 + 1⌋ : ℤ) < δ * L' / 2 + 1 := by
            have := Int.lt_succ_floor (δ * L' / 2 + 1)
            linarith
          have : (δ * L' : ℚ) - 1 > δ * L' / 2 := by linarith
          have : (δ * L' : ℤ) - 1 ≥ ⌊δ * L' / 2 + 1⌋ := by
            have : (δ * L' : ℚ) > ⌊δ * L' / 2 + 1⌋ + 1 := by
              have h_floor : ⌊δ * L' / 2 + 1⌋ < δ * L' / 2 + 1 := Int.lt_floor_add_one _
              linarith
            have : (⌊δ * L' / 2 + 1⌋ : ℤ) < δ * L' - 1 := by
              have := this
              have h_floor_nonneg : ⌊δ * L' / 2 + 1⌋ ≥ 0 := by
                have : (0 : ℚ) ≤ δ * L' / 2 + 1 := by positivity
                exact Int.floor_nonneg.mpr this
              exact_mod_cast this
            omega
          omega
        have h5 : (⌈δ * L'⌉ : ℤ) ≥ ⌊δ * L' / 2 + 1⌋ + 1 := by
          have : (δ * L' : ℤ) ≥ ⌊δ * L' / 2 + 1⌋ + 1 := by
            have := h4
            omega
          have : (⌈δ * L'⌉ : ℤ) ≥ δ * L' := Int.le_ceil (by positivity)
          omega
        omega
      have h_ceil_nat : (⌈δ * L'⌉ : ℤ) ≥ 0 := by
        have : (0 : ℚ) ≤ δ * L' := by positivity
        exact Int.ceil_nonneg.mpr this
      have h_floor_nat : (⌊δ * L' / 2 + 1⌋ : ℤ) ≥ 0 := by
        have : (0 : ℚ) ≤ δ * L' / 2 + 1 := by positivity
        exact Int.floor_nonneg.mpr this
      have : (⌈δ * L'⌉.toNat : ℤ) = ⌈δ * L'⌉ := Int.toNat_of_nonneg h_ceil_nat
      have : (⌊δ * L' / 2 + 1⌋.toNat : ℤ) = ⌊δ * L' / 2 + 1⌋ := Int.toNat_of_nonneg h_floor_nat
      omega
    have : ⌈δ * L'⌉.toNat ≤ ⌊δ * L' / 2 + 1⌋.toNat := by
      rw [h_simp] at h_upper''
      have h1 := h_lower'
      have h2 := h_upper''
      omega
    omega
  exact this

-- ============================================================
-- Summary theorem
-- ============================================================

/-- Summary of the formalization:
    1. Defined congruence classes and covering systems
    2. Defined ε-almost covering systems
    3. Stated the Erdős Problem 27 conjecture
    4. Verified computational lemmas for small cases
    5. Stated the FFKPY theorem (as an axiom)
    6. Proved that the conjecture is false -/
theorem formalization_summary :
    -- Computational facts about the simple covering system
    simpleCoveringSystem.uncovered 1 ∧
    simpleCoveringSystem.uncovered 5 ∧
    ¬ simpleCoveringSystem.uncovered 0 ∧
    ¬ simpleCoveringSystem.uncovered 6 ∧
    -- The simple covering system has moduli {2, 3}
    simpleCoveringSystem.moduliFinset = {2, 3} ∧
    -- The density of uncovered integers in [0, 6) is 1/3
    ((Finset.filter (fun x => simpleCoveringSystem.uncovered x)
      (Finset.Ico 0 6)).card : ℚ) / 6 = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals native_decide
  exact simpleCoveringSystem_moduli
  exact simpleCoveringSystem_density_0_6

end ErdosProblem0027
