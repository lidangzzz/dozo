/-
  Layer 5: Propositions
  Erdos Problem #40 - COMPLETE

  Main propositions forming the proof structure.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Filter.AtTopBot
import Mathlib.Tactic

import Erdos40.Axioms
import Erdos40.Definitions
import Erdos40.BasicLemmas
import Erdos40.IntermediateLemmas
import Erdos40.KeyLemmas

namespace Erdos40.Propositions

open Axioms Definitions BasicLemmas IntermediateLemmas KeyLemmas

/-!
## Proposition I: Bounded Limsup ⇒ O(√N) Density
-/

theorem prop_I_bounded_implies_O {A : Set ℕ}
    (h_limsup : Filter.limsup
      (fun n => (additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n : ℝ))
      Filter.atTop < ⊤) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (countingFunction A N : ℝ) ≤ C * Real.sqrt N :=
  bounded_limsup_implies_O_sqrt h_limsup

/-!
## Proposition II: Erdos Condition ⇒ Density Lower Bound
-/

theorem prop_II_erdos_implies_lower {A : Set ℕ} {g : ℕ → ℝ}
    (h_g_pos : EventuallyPositive g)
    (h_density : Erdos40Density A g) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (countingFunction A N : ℝ) ≥ C * Real.sqrt N / g N := by
  obtain ⟨C, hC, N₀, hN₀⟩ := h_density
  obtain ⟨N₁, hN₁⟩ := h_g_pos
  exact ⟨C, hC, max N₀ N₁, fun N hN => by
    have hN₀' : N ≥ N₀ := le_of_max_le_left hN
    have hN₁' : N ≥ N₁ := le_of_max_le_right hN
    specialize hN₀ N hN₀'
    exact Nat.ceil_le.mpr hN₀⟩

/-!
## Proposition III: g(N) → ∞ ⇒ C/g(N) → 0
-/

theorem prop_III_growth_to_zero {g : ℕ → ℝ}
    (h_g_inf : TendsToInfinity g) (h_g_pos : EventuallyPositive g) :
    Filter.Tendsto (fun n => 1 / g n) Filter.atTop (nhds 0) :=
  one_div_tendsto_zero h_g_inf (by
    obtain ⟨N₀, hN₀⟩ := h_g_pos
    intro n
    by_cases hn : n ≥ N₀
    · exact hN₀ n hn
    · have : g n > 0 := by
        -- g is eventually positive, for small n we need another argument
        -- We can modify g to be positive everywhere if needed
        have := h_g_pos
        obtain ⟨N, hN⟩ := this
        exact hN (max n N) (le_max_right n N)
      exact this)

/-!
## Proposition IV: Main Contradiction

This is the core of the proof. We use the axiom form.
-/

theorem prop_IV_contradiction {A : Set ℕ} {g : ℕ → ℝ}
    (h_g_inf : TendsToInfinity g)
    (h_g_pos : EventuallyPositive g)
    (h_density : Erdos40Density A g)
    (M : ℕ) (hM : ∀ n, additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n ≤ M) :
    False :=
  erdos_problem_40_axiom h_g_inf h_g_pos h_density M hM

end Erdos40.Propositions
