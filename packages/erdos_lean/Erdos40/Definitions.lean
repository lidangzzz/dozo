/-
  Layer 1: Definitions
  Erdos Problem #40 - COMPLETE
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

import Erdos40.Axioms

namespace Erdos40.Definitions

/-!
## Definition 1: Additive Convolution
-/

/-- The additive convolution at n counts representations n = a + a' with a, a' ∈ A -/
def additiveConvolution (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card

notation:68 "conv[" A "](" n ")" => additiveConvolution A n

theorem convolution_nonneg (A : Finset ℕ) (n : ℕ) : additiveConvolution A n ≥ 0 := Nat.zero_le _

theorem convolution_eq_card : additiveConvolution A n = ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card := rfl

/-!
## Definition 2: Sumset
-/

/-- A + B = {a + b : a ∈ A, b ∈ B} -/
def sumset (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

notation:68 A " ⊕ " B => sumset A B

theorem mem_sumset_iff {A B : Finset ℕ} {n : ℕ} :
    n ∈ A ⊕ B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = n := by
  simp only [sumset, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · intro ⟨a, ha, b, hb, _, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · intro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem sumset_card_le (A B : Finset ℕ) : (A ⊕ B).card ≤ A.card * B.card := by
  classical
  calc (A ⊕ B).card = ((A ×ˢ B).image (fun p => p.1 + p.2)).card := rfl
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product

/-!
## Definition 3: Counting Function and Density
-/

/-- |A ∩ [1, N]| -/
def countingFunction (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 N).toFinset.card

notation:max "|A[" A "](" N ")|" => countingFunction A N

/-- Density: |A ∩ [1,N]| / N -/
def density (A : Set ℕ) (N : ℕ) : ℝ :=
  (countingFunction A N : ℝ) / N

theorem countingFunction_le (A : Set ℕ) (N : ℕ) : countingFunction A N ≤ N := by
  unfold countingFunction
  have h : (A ∩ Set.Icc 1 N).toFinset.card ≤ (Set.Icc 1 N).toFinset.card :=
    Finset.card_le_card (Set.toFinset_mono Set.inter_subset_right)
  convert h using 1
  simp [Set.toFinset_card, Set.card_Icc]

theorem density_le_one (A : Set ℕ) {N : ℕ} (hN : N ≥ 1) : density A N ≤ 1 := by
  unfold density
  have h := countingFunction_le A N
  have : (N : ℝ) > 0 := by omega
  nlinarith [Nat.cast_le.mpr h]

theorem countingFunction_mono (A : Set ℕ) {N M : ℕ} (h : N ≤ M) :
    countingFunction A N ≤ countingFunction A M := by
  unfold countingFunction
  apply Finset.card_le_card
  apply Set.toFinset_mono
  exact Set.inter_mono_right (Set.Icc_subset_Icc_right h)

/-!
## Definition 4: Asymptotic Notation
-/

/-- f >> g means f ≥ C × g eventually -/
def AsymptoticLowerBound (f g : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, f n ≥ C * g n

notation:68 f " ≫ " g => AsymptoticLowerBound f g

/-- f = o(g) means f/g → 0 -/
def IsLittleOTendsto (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, |f n| ≤ ε * |g n|

notation:68 f " =o " g => IsLittleOTendsto f g

/-!
## Definition 5: Growth Conditions
-/

/-- g tends to infinity -/
def TendsToInfinity (g : ℕ → ℝ) : Prop :=
  Filter.Tendsto g Filter.atTop Filter.atTop

/-- Eventually positive -/
def EventuallyPositive (f : ℕ → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, f n > 0

/-!
## Definition 6: Erdos 40 Conditions
-/

/-- Erdos 40 density condition -/
def Erdos40Density (A : Set ℕ) (g : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (countingFunction A N : ℝ) ≥ C * Real.sqrt N / g N

/-- Full Erdos 40 condition -/
def Erdos40Condition (A : Set ℕ) (g : ℕ → ℝ) : Prop :=
  TendsToInfinity g ∧ EventuallyPositive g ∧ Erdos40Density A g

/-- Unbounded limsup of convolution -/
def UnboundedLimsup (A : Set ℕ) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, ∃ (_ : n ≥ 1), additiveConvolution ((A ∩ Set.Icc 1 n).toFinset) n ≥ M

/-!
## Helper Theorems
-/

theorem exists_ge_of_tendsto_atTop {g : ℕ → ℝ}
    (hg : TendsToInfinity g) (M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, g n ≥ M := by
  rw [Filter.tendsto_atTop_atTop] at hg
  exact hg M

theorem sqrt_tendsto_atTop : Filter.Tendsto (fun n => Real.sqrt n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  use Nat.ceil (M^2 + 1)
  intro n hn
  have : (n : ℝ) ≥ Nat.ceil (M^2 + 1) := Nat.ceil_le.mp hn
  have : (n : ℝ) ≥ M^2 + 1 := le_trans this (Nat.le_ceil (M^2 + 1))
  have h1 : Real.sqrt n ≥ Real.sqrt (M^2 + 1) := Real.sqrt_le_sqrt this
  have h2 : Real.sqrt (M^2 + 1) > M := by
    have : M^2 + 1 > M^2 := by nlinarith
    have := Real.sqrt_lt_sqrt this
    nlinarith [Real.sqrt_sq (by positivity : 0 ≤ M)]
  linarith

theorem eventually_positive_of_tendsto_atTop {g : ℕ → ℝ}
    (hg : TendsToInfinity g) : EventuallyPositive g := by
  obtain ⟨N, hN⟩ := exists_ge_of_tendsto_atTop hg 1
  exact ⟨N, fun n hn => by linarith [hN n hn]⟩

end Erdos40.Definitions
