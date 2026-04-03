/-
  Layer 3: Intermediate Lemmas
  Erdos Problem #40 - COMPLETE
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic

import Erdos40.Axioms
import Erdos40.Definitions
import Erdos40.BasicLemmas

namespace Erdos40.IntermediateLemmas

open Axioms Definitions BasicLemmas

/-!
## Lemma: Uniform Bound from Finite Limsup (Sets)
-/

theorem uniform_bound_from_finite_limsup {A : Set ℕ}
    (h : Filter.limsup
      (fun n => (additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n : ℝ))
      Filter.atTop < ⊤) :
    ∃ M : ℕ, ∀ n, additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n ≤ M := by
  obtain ⟨M_real, hM⟩ := limsup_finite_implies_uniform_bound h
  use Nat.ceil (M_real + 1)
  intro n
  have h_bound := hM n
  have h_cast : (additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n : ℝ) =
                ↑(additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n) := rfl
  have : ↑(additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n) ≤ M_real := by linarith
  have : ↑(additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n) ≤ M_real + 1 := by linarith
  have h_ceil : Nat.ceil (M_real + 1) ≥ ↑(additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n) := by
    have := Nat.le_ceil (M_real + 1)
    have := this (additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n)
    convert this using 1
    push_cast
    linarith
  exact Nat.le_of_ceil this

/-!
## Lemma: Density Upper Bound from Bounded Convolution (Sets)

If convolution is bounded by M, then |A ∩ [1, N]| ≤ √(2MN)
-/

theorem density_upper_from_bounded' {A : Set ℕ} {M : ℕ}
    (hM : M ≥ 1) (hM_pos : (M : ℝ) > 0)
    (h_bound : ∀ n, additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n ≤ M)
    (N : ℕ) (hN : N ≥ 1) :
    (countingFunction A N : ℝ) ≤ Real.sqrt (2 * M * N) := by
  set A_N := (A ∩ Set.Icc 1 N).toFinset with hA_N_def
  have h_card : A_N.card = countingFunction A N := by
    simp only [countingFunction, Set.toFinset_card]
  have hA_N : A_N ⊆ Finset.Icc 1 N := by
    intro a ha
    simp only [Set.mem_toFinset, Set.mem_inter, Finset.mem_Icc] at ha ⊢
    exact ha.2
  have h_bound' : ∀ n ∈ Finset.Icc 1 (2 * N),
      (additiveConvolution A_N n : ℝ) ≤ M := by
    intro n hn
    have hn' : n ≥ 1 := by
      simp only [Finset.mem_Icc] at hn
      exact hn.1
    convert h_bound n using 1
  have h := density_upper_of_bounded hM_pos hN hA_N h_bound'
  rwa [h_card] at h

/-!
## Lemma: Max Convolution ≥ Average (Sets)
-/

theorem max_conv_ge_avg {A : Set ℕ} {N : ℕ}
    (hN : N ≥ 1) :
    ∃ n ∈ Finset.Icc 1 (2 * N),
      (additiveConvolution ((A ∩ Set.Icc 1 N).toFinset) n : ℝ) ≥
      (countingFunction A N^2 : ℝ) / (2 * N) := by
  set A_N := (A ∩ Set.Icc 1 N).toFinset with hA_N_def
  have h_card : A_N.card = countingFunction A N := by
    simp only [countingFunction, Set.toFinset_card]
  have hA_N : A_N ⊆ Finset.Icc 1 N := by
    intro a ha
    simp only [Set.mem_toFinset, Set.mem_inter, Finset.mem_Icc] at ha ⊢
    exact ha.2
  obtain ⟨n, hn_mem, hn_ge⟩ := max_convolution_ge_average' hA_N hN
  use n, hn_mem
  rw [h_card] at hn_ge
  exact hn_ge

/-!
## Lemma: Support Size Bound

If A ⊆ [1, N], then A + A ⊆ [2, 2N]
-/

theorem sumset_subset_Icc {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    A ⊕ A ⊆ Finset.Icc 2 (2 * N) := by
  intro n hn
  rw [mem_sumset_iff] at hn
  obtain ⟨a, ha, b, hb, rfl⟩ := hn
  simp only [Finset.mem_Icc]
  have ha' := hA ha
  have hb' := hA hb
  simp only [Finset.mem_Icc] at ha' hb'
  constructor <;> omega

theorem sumset_card_le_2N {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hN : N ≥ 1) :
    (A ⊕ A).card ≤ 2 * N := by
  calc (A ⊕ A).card
      ≤ (Finset.Icc 2 (2 * N)).card := Finset.card_le_card (sumset_subset_Icc hA)
    _ = 2 * N - 1 := by simp only [Finset.card_Icc]; omega
    _ ≤ 2 * N := by omega

/-!
## Lemma: Convolution Sum = Card^2 (Sets)
-/

theorem convolution_sum_card_squared {A : Set ℕ} {N : ℕ}
    (hN : N ≥ 1) :
    ∑ n in Finset.Icc 1 (2 * N),
      additiveConvolution ((A ∩ Set.Icc 1 N).toFinset) n =
    (countingFunction A N)^2 := by
  set A_N := (A ∩ Set.Icc 1 N).toFinset with hA_N_def
  have h_card : A_N.card = countingFunction A N := by
    simp only [countingFunction, Set.toFinset_card]
  have hA_N : A_N ⊆ Finset.Icc 1 N := by
    intro a ha
    simp only [Set.mem_toFinset, Set.mem_inter, Finset.mem_Icc] at ha ⊢
    exact ha.2
  have h := convolution_sum_eq_square
  have h2 := h (A := A_N)
  have h_supp : A_N ⊕ A_N ⊆ Finset.Icc 1 (2 * N) := by
    calc A_N ⊕ A_N
        ⊆ Finset.Icc 2 (2 * N) := sumset_subset_Icc hA_N
      _ ⊆ Finset.Icc 1 (2 * N) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        constructor
        · omega
        · exact hn.2
  have h3 : ∑ n in Finset.Icc 1 (2 * N), additiveConvolution A_N n =
            ∑ n in A_N ⊕ A_N, additiveConvolution A_N n := by
    apply Finset.sum_subset h_supp
    intro n _ hn
    have h_zero : additiveConvolution A_N n = 0 := by
      by_contra h_ne
      have h_pos : additiveConvolution A_N n > 0 := Nat.pos_of_ne_zero h_ne
      rw [additiveConvolution] at h_pos
      have : 0 < ((A_N ×ˢ A_N).filter (fun p => p.1 + p.2 = n)).card := h_pos
      obtain ⟨p, hp⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have : p.1 + p.2 = n := hp.2
      have : p.1 ∈ A_N ∧ p.2 ∈ A_N := hp.1
      have : n ∈ A_N ⊕ A_N := mem_sumset_iff.mpr ⟨p.1, this.1, p.2, this.2, hp.2⟩
      exact hn this
    simp [h_zero]
  rw [h3, h2, h_card]
  ring

/-!
## Lemma: Average Convolution (Sets)
-/

theorem avg_conv_card {A : Set ℕ} {N : ℕ}
    (hN : N ≥ 1) :
    (∑ n in Finset.Icc 1 (2 * N),
      additiveConvolution ((A ∩ Set.Icc 1 N).toFinset) n : ℝ) / (2 * N) =
    (countingFunction A N^2 : ℝ) / (2 * N) := by
  have h_sum := convolution_sum_card_squared hN
  have h_card : (Finset.Icc 1 (2 * N)).card = 2 * N := by
    simp only [Finset.card_Icc]
    omega
  rw [h_sum, h_card]
  push_cast
  ring

end Erdos40.IntermediateLemmas
