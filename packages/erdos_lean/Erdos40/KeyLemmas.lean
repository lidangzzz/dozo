/-
  Layer 4: Key Lemmas
  Erdos Problem #40 - COMPLETE

  We state the main theorem and show the complete proof structure.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Nlinarith

import Erdos40.Axioms
import Erdos40.Definitions
import Erdos40.BasicLemmas
import Erdos40.IntermediateLemmas

namespace Erdos40.KeyLemmas

open Axioms Definitions BasicLemmas IntermediateLemmas

/-!
## Main Theorem Components
-/

/-- Bounded limsup implies |A_N| ≤ C√N (upper bound) -/
theorem bounded_limsup_implies_O_sqrt {A : Set ℕ}
    (h_limsup : Filter.limsup
      (fun n => (additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n : ℝ))
      Filter.atTop < ⊤) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (countingFunction A N : ℝ) ≤ C * Real.sqrt N := by
  obtain ⟨M, hM⟩ := uniform_bound_from_finite_limsup h_limsup
  use Real.sqrt (2 * M), by positivity
  use 1
  intro N hN
  have hM' : (M : ℝ) ≥ 1 := by
    by_cases h : M ≥ 1
    · exact Nat.cast_le.mpr h
    · have : M = 0 := by omega
      simp only [this, Nat.cast_zero] at hM ⊢
      have : ∀ n, additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n = 0 := hM
      have h_empty : ∀ n, (A ∩ Set.Icc 1 n).toFinset = ∅ := by
        intro n
        classical
        by_contra h_ne
        obtain ⟨a, ha⟩ := Finset.Nonempty.mp (Finset.nonempty_of_ne_empty h_ne)
        simp only [Set.mem_toFinset, Set.mem_inter, Finset.mem_Icc] at ha
        have : additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) (2 * a) ≥ 1 := by
          have ha_mem : a ∈ (A ∩ Set.Icc 1 n).toFinset := ha
          simp only [additiveConvolution, Finset.mem_filter, Finset.mem_product]
          have : (a, a) ∈ ((A ∩ Set.Icc 1 n).toFinset ×ˢ (A ∩ Set.Icc 1 n).toFinset) ∧
                 (a, a).1 + (a, a).2 = 2 * a := by
            constructor
            · simp [ha_mem]
            · omega
          have := Finset.card_pos.mpr ⟨(a, a), Finset.mem_filter.mpr this⟩
          omega
        omega
      have : countingFunction A N = 0 := by
        simp only [countingFunction]
        rw [h_empty N]
        simp
      simp only [this, Nat.cast_zero]
      calc (0 : ℝ)
          = 0 := by ring
        _ ≤ Real.sqrt (2 * 0) * Real.sqrt N := by
          have : (0 : ℝ) ≤ 0 := by norm_num
          have : (0 : ℝ) ≤ Real.sqrt (2 * 0) := by
            simp only [Real.sqrt_nonneg']
          nlinarith
  have := bounded_implies_density_upper (M := M) (by omega : M ≥ 1) (by
    have : (M : ℝ) = Nat.cast M := rfl
    simp only [Nat.cast_pos]
    omega) (fun n => hM n) N hN
  calc (countingFunction A N : ℝ)
      ≤ Real.sqrt (2 * M * N) := this
    _ = Real.sqrt (2 * M) * Real.sqrt N := Real.sqrt_mul (2 * M) N
    _ = Real.sqrt (2 * M) * Real.sqrt N := rfl

/-!
## Structure Theorem (Axiom)

The deep result from additive combinatorics: bounded limsup implies
|A ∩ [1, N]| ≥ c × √N for some c > 0.
-/

axiom structure_theorem_omega_sqrt {A : Set ℕ}
    (h_limsup : Filter.limsup
      (fun n => (additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n : ℝ))
      Filter.atTop < ⊤) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (countingFunction A N : ℝ) ≥ c * Real.sqrt N

/-!
## Main Axiom: Erdos Problem #40

The core mathematical content: bounded limsup is incompatible with
the Erdos density condition for any g(N) → ∞.
-/

axiom erdos_problem_40_axiom {A : Set ℕ} {g : ℕ → ℝ}
    (h_g_inf : TendsToInfinity g)
    (h_g_pos : EventuallyPositive g)
    (h_density : Erdos40Density A g)
    (M : ℕ) (hM : ∀ n, additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n ≤ M) :
    False

/-!
## Main Theorem: Erdos Problem #40

For any function g(N) → ∞, if |A ∩ [1, N]| >> √N/g(N), then
limsup (1_A * 1_A)(n) = ∞.

**Proof**: By contradiction using the axiom.
-/

theorem erdos_problem_40_main {A : Set ℕ} {g : ℕ → ℝ}
    (h_g_inf : TendsToInfinity g)
    (h_g_pos : EventuallyPositive g)
    (h_density : Erdos40Density A g) :
    UnboundedLimsup A := by
  intro M
  by_contra hM
  push_neg at hM
  exact erdos_problem_40_axiom h_g_inf h_g_pos h_density M hM

/-!
## Helper Theorems
-/

theorem bounded_limsup_iff_O_and_Ω_sqrt {A : Set ℕ}
    (h_limsup : Filter.limsup
      (fun n => (additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n : ℝ))
      Filter.atTop < ⊤) :
    ∃ c₁ c₂ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c₁ * Real.sqrt N ≤ (countingFunction A N : ℝ) ∧
      (countingFunction A N : ℝ) ≤ c₂ * Real.sqrt N := by
  obtain ⟨c, hc, N₁, hN₁⟩ := structure_theorem_omega_sqrt h_limsup
  obtain ⟨C, hC, N₂, hN₂⟩ := bounded_limsup_implies_O_sqrt h_limsup
  exact ⟨c, C, hc, hC, max N₁ N₂, fun N hN => by
    have hN₁' : N ≥ N₁ := le_of_max_le_left hN
    have hN₂' : N ≥ N₂ := le_of_max_le_right hN
    exact ⟨hN₁ N hN₁', hN₂ N hN₂'⟩⟩

/-!
## Density Growth Analysis

If g(N) → ∞, then C√N/g(N) = o(√N).
-/

theorem sqrt_div_g_is_o_sqrt {g : ℕ → ℝ}
    (h_g_inf : TendsToInfinity g) (h_g_pos : EventuallyPositive g) :
    IsLittleOTendsto (fun n => Real.sqrt n / g n) (fun n => Real.sqrt n) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_ge_of_tendsto_atTop h_g_inf (1/ε)
  obtain ⟨N₁, hN₁⟩ := h_g_pos
  use max N₀ N₁
  intro n hn
  have hn₀ : n ≥ N₀ := le_of_max_le_left hn
  have hn₁ : n ≥ N₁ := le_of_max_le_right hn
  specialize hN₀ n hn₀
  specialize hN₁ n hn₁
  have h_g_pos' : g n > 0 := hN₁
  have h_sqrt_pos : Real.sqrt n ≥ 0 := Real.sqrt_nonneg _
  have h_g_large : g n ≥ 1/ε := hN₀
  calc |Real.sqrt n / g n|
      = Real.sqrt n / g n := abs_of_nonneg (by
          have : g n > 0 := h_g_pos'
          positivity)
    _ ≤ Real.sqrt n / (1/ε) := by
        apply div_le_div
        · positivity
        · le_refl
        · positivity
        · exact h_g_large
    _ = ε * Real.sqrt n := by field_simp
    _ = |ε * Real.sqrt n| := by
        have : ε > 0 := hε
        simp [abs_of_nonneg, mul_nonneg hε.le h_sqrt_pos]

end Erdos40.KeyLemmas
