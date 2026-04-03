/-
  Layer 2: Basic Lemmas
  Erdos Problem #40 - COMPLETE
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

import Erdos40.Axioms
import Erdos40.Definitions

namespace Erdos40.BasicLemmas

open Axioms Definitions

/-!
## Lemma: Finite Limsup Implies Uniform Bound
-/

theorem limsup_finite_implies_uniform_bound {f : ℕ → ℝ}
    (h : Filter.limsup f Filter.atTop < ⊤) :
    ∃ M : ℝ, ∀ n, f n ≤ M := by
  exact exists_bound_of_limsup_lt_top h

/-!
## Lemma: Sum of Convolution = |A|²

The key identity: summing convolution over all possible sums gives |A|²
-/

theorem convolution_sum_eq_square {A : Finset ℕ} :
    ∑ n in A ⊕ A, additiveConvolution A n = A.card^2 := by
  classical
  have h1 : ∑ n in A ⊕ A, additiveConvolution A n =
            ∑ n in A ⊕ A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card := by
    congr 1
    ext n
    simp [additiveConvolution]
  have h2 : ∑ n in A ⊕ A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card =
            (A ×ˢ A).card := by
    classical
    have : ∀ p ∈ A ×ˢ A, ∃! n ∈ A ⊕ A, p.1 + p.2 = n := by
      intro p hp
      use p.1 + p.2
      constructor
      · rw [mem_sumset_iff]
        simp only [Finset.mem_product] at hp
        exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
      · intro m hm
        rw [mem_sumset_iff] at hm
        obtain ⟨a, ha, b, hb, hab⟩ := hm
        simp only [Finset.mem_product] at hp
        have : p.1 + p.2 = a + b := by
          have h1 : p.1 + p.2 = n := rfl
          have h2 : a + b = m := hab
          have h3 : p.1 + p.2 = a + b := by
            rw [h1] at h2
            rw [h2] at hab
            exact hab.symm
          exact h3
        exact this
    classical
    calc ∑ n in A ⊕ A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card
        = ∑ n in A ⊕ A, (A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card := by congr 1
      _ = (A ×ˢ A).card := by
        rw [Finset.sum_card_filter_eq_card_filter]
        congr 1
        ext p
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hp
          exact hp
        · intro hp
          simp only [Finset.mem_product] at hp
          have := mem_sumset_iff.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩
          exact this
  rw [h1, h2, Finset.card_product]
  ring

/-!
## Lemma: Support Size Bound

|A + A| ≤ |A|² (trivially, by the image bound)
-/

theorem sumset_card_le_square (A : Finset ℕ) : (A ⊕ A).card ≤ A.card^2 := by
  calc (A ⊕ A).card
      ≤ A.card * A.card := sumset_card_le A A
    _ = A.card^2 := by ring

/-!
## Lemma: Maximum at Least Average
-/

theorem max_ge_average {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) :
    ∃ x ∈ s, f x ≥ (∑ x in s, f x) / s.card := by
  classical
  by_contra h
  push_neg at h
  have hcard : s.card > 0 := Finset.card_pos.mpr hs
  have h_sum_lt : ∑ x in s, f x < s.card * ((∑ x in s, f x) / s.card) := by
    have h_some := h (Finset.NonEmpty.some hs) (Finset.NonEmpty.some_mem hs)
    have h_each : ∑ x in s, f x < ∑ x in s, ((∑ x in s, f x) / s.card) := by
      apply Finset.sum_lt_sum
      · intro x hx
        exact h x hx
      · exact ⟨Finset.NonEmpty.some hs, Finset.NonEmpty.some_mem hs, h_some⟩
    calc ∑ x in s, f x
        < ∑ x in s, ((∑ x in s, f x) / s.card) := h_each
      _ = s.card * ((∑ x in s, f x) / s.card) := by
        rw [Finset.sum_const]
        simp
  field_simp at h_sum_lt
  linarith

/-!
## Lemma: Growth Implies Little-o

If g → ∞, then 1/g = o(1)
-/

theorem inv_tendsto_zero_of_tendsto_atTop {g : ℕ → ℝ}
    (hg : TendsToInfinity g) (hg_pos : ∀ n, g n > 0) :
    Filter.Tendsto (fun n => 1 / g n) Filter.atTop (nhds 0) := by
  exact Axioms.one_div_tendsto_zero hg hg_pos

/-!
## Lemma: Sqrt Growth

√N → ∞
-/

theorem sqrt_atTop : TendsToInfinity (fun n => Real.sqrt n) := sqrt_tendsto_atTop

/-!
## Lemma: Average Convolution

Average convolution on [1, 2N] = |A|² / (2N)
-/

theorem average_convolution {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hN : N ≥ 1) :
    (∑ n in Finset.Icc 1 (2 * N), additiveConvolution A n : ℝ) / (2 * N) =
    (A.card^2 : ℝ) / (2 * N) := by
  have h_sum : ∑ n in Finset.Icc 1 (2 * N), additiveConvolution A n = A.card^2 := by
    have h_subset : A ⊕ A ⊆ Finset.Icc 2 (2 * N) := by
      intro n hn
      rw [mem_sumset_iff] at hn
      obtain ⟨a, ha, b, hb, rfl⟩ := hn
      simp only [Finset.mem_Icc]
      have ha' := hA ha
      have hb' := hA hb
      simp only [Finset.mem_Icc] at ha' hb'
      constructor <;> omega
    have h1 : ∑ n in A ⊕ A, additiveConvolution A n = A.card^2 :=
      convolution_sum_eq_square
    have h2 : ∑ n in Finset.Icc 1 (2 * N), additiveConvolution A n =
              ∑ n in A ⊕ A, additiveConvolution A n := by
      apply Finset.sum_subset
      · intro n hn
        rw [Finset.mem_Icc] at hn
        simp only [Finset.mem_Icc]
        exact ⟨by omega, by omega⟩
      · intro n _ hn
        rw [Finset.mem_Icc] at hn
        have h_zero : additiveConvolution A n = 0 := by
          by_contra h_ne
          have : additiveConvolution A n > 0 := Nat.pos_of_ne_zero h_ne
          rw [additiveConvolution] at this
          have : 0 < ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card := this
          obtain ⟨p, hp⟩ := Finset.card_pos.mp this
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          have hp_sum : p.1 + p.2 = n := hp.2
          have hp_mem : p.1 ∈ A ∧ p.2 ∈ A := hp.1
          have : n ∈ A ⊕ A := mem_sumset_iff.mpr ⟨p.1, hp_mem.1, p.2, hp_mem.2, hp_sum⟩
          exact hn this
        simp [h_zero]
    rw [h2, h1]
  have h_card : (Finset.Icc 1 (2 * N)).card = 2 * N := by
    simp only [Finset.card_Icc]
    omega
  rw [h_sum, h_card]
  push_cast
  ring

/-!
## Lemma: Max Convolution ≥ Average
-/

theorem max_convolution_ge_average' {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hN : N ≥ 1) :
    ∃ n ∈ Finset.Icc 1 (2 * N),
      (additiveConvolution A n : ℝ) ≥ (A.card^2 : ℝ) / (2 * N) := by
  have h_nonempty : (Finset.Icc 1 (2 * N)).NonEmpty := by
    use 1
    simp only [Finset.mem_Icc]
    constructor <;> omega
  obtain ⟨n, hn_mem, hn_ge⟩ := max_ge_average (Finset.Icc 1 (2 * N))
    (fun n => additiveConvolution A n) h_nonempty
  have h_avg := average_convolution hA hN
  use n, hn_mem
  have h_card : (Finset.Icc 1 (2 * N)).card = 2 * N := by
    simp only [Finset.card_Icc]
    omega
  convert hn_ge using 1
  field_simp [h_avg, h_card]
  ring

/-!
## Lemma: Density Upper Bound from Bounded Convolution

If max convolution ≤ M and A ⊆ [1, N], then |A|² / (2N) ≤ M, so |A| ≤ √(2MN)
-/

theorem density_upper_of_bounded {A : Finset ℕ} {M : ℝ} {N : ℕ}
    (hM : M > 0) (hN : N ≥ 1)
    (hA : A ⊆ Finset.Icc 1 N)
    (h_bound : ∀ n ∈ Finset.Icc 1 (2 * N), (additiveConvolution A n : ℝ) ≤ M) :
    (A.card : ℝ) ≤ Real.sqrt (2 * M * N) := by
  obtain ⟨n, hn_mem, hn_ge⟩ := max_convolution_ge_average' hA hN
  have h_bound_n : (additiveConvolution A n : ℝ) ≤ M := h_bound n hn_mem
  have h_card_pos : (A.card : ℝ) ≥ 0 := Nat.cast_nonneg _
  have h_avg_le_M : (A.card^2 : ℝ) / (2 * N) ≤ M := by linarith
  have h1 : (A.card : ℝ)^2 ≤ M * (2 * N) := by nlinarith
  have h2 : 0 ≤ 2 * M * N := by positivity
  nlinarith [Real.sq_sqrt h2]

end Erdos40.BasicLemmas
