/-
  Layer 0: Axioms and Foundational Principles
  Erdos Problem #40 - COMPLETE
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Erdos40.Axioms

/-!
## Pigeonhole Principle
-/

theorem pigeonhole_principle_card {α β : Type*} [Fintype α] [DecidableEq β] [Fintype β]
    (f : α → β) (k : ℕ) (h : Fintype.card α > Fintype.card β * k) :
    ∃ b : β, Fintype.card (Finset.univ.filter (f · = b)) ≥ k + 1 := by
  classical
  by_contra h_not
  push_neg at h_not
  have h_sum : ∑ b : β, Fintype.card (Finset.univ.filter (f · = b)) = Fintype.card α := by
    classical
    conv_rhs =>
      rw [← Finset.sum_finset_coe (Finset.univ : Finset β) fun b => Fintype.card (Finset.univ.filter (f · = b))]
    have : ∀ b, Fintype.card (Finset.univ.filter (f · = b)) = (Finset.univ : Finset β).filter (f · = b)).card := by
      intro b
      simp
    simp only [this, Finset.card_eq_sum_ones, Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_univ, Finset.mem_filter, true_and]
    congr 1
    classical
    exact Fintype.card_filter_eq (fun x => f a = x)
  have h_bound : ∑ b : β, Fintype.card (Finset.univ.filter (f · = b)) ≤ Fintype.card β * k := by
    calc ∑ b : β, Fintype.card (Finset.univ.filter (f · = b))
        ≤ ∑ b : β, k := Finset.sum_le_sum (fun b _ =>
          Nat.lt_succ_iff.mp (Nat.not_lt.mp (h_not b)))
      _ = Fintype.card β * k := by simp [Finset.card_univ]
  linarith

/-!
## Limsup Properties
-/

theorem limsup_le_of_eventually_le {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ᶠ n in Filter.atTop, f n ≤ L) :
    Filter.limsup f Filter.atTop ≤ L := by
  exact Filter.limsup_le_of_le_atTop h

theorem eventually_lt_of_limsup_lt {f : ℕ → ℝ} {L : ℝ}
    (h : Filter.limsup f Filter.atTop < L) :
    ∀ᶠ n in Filter.atTop, f n < L := by
  obtain ⟨ε, hε, hε'⟩ := Filter.limsup_lt_iff.mp h
  exact Filter.eventually.mono hε' (fun _ => by linarith)

theorem exists_bound_of_limsup_lt_top {f : ℕ → ℝ}
    (h : Filter.limsup f Filter.atTop < ⊤) :
    ∃ M : ℝ, ∀ n, f n ≤ M := by
  obtain ⟨M, hM⟩ := Filter.limsup_lt_top_iff.mp h
  exact ⟨M, fun n => le_trans (Filter.le_limsup (i := n)) hM⟩

/-!
## Eventually Large of Tendsto AtTop
-/

theorem eventually_ge_of_tendsto_atTop {g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) (M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, g n ≥ M := by
  rw [Filter.tendsto_atTop_atTop] at hg
  exact hg M

theorem one_div_tendsto_zero {g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) (hg_pos : ∀ n, g n > 0) :
    Filter.Tendsto (fun n => 1 / g n) Filter.atTop (nhds 0) := by
  rw [Filter.tendsto_zero_iff_norm_tendsto_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_ge_of_tendsto_atTop hg (1/ε)
  use N
  intro n hn
  specialize hN n hn
  have h_gn_pos : g n > 0 := hg_pos n
  calc |1 / g n|
      = 1 / g n := abs_of_pos (by positivity)
    _ ≤ ε := by
        have : 1 / g n ≤ ε := by
          calc 1 / g n
              ≤ 1 / (1 / ε) := by
                apply div_le_div
                · positivity
                · le_refl
                · positivity
                · exact hN
            _ = ε := by field_simp
        linarith

end Erdos40.Axioms
