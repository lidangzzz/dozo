/-
  Erdős Problem 530: Maximum Sidon Subsets

  A Sidon set (also called a B₂ set) is a set of real numbers in which
  all pairwise sums a + b (with a ≤ b) are distinct.

  The function ℓ(N) is defined as the maximum value such that every finite
  set A ⊂ ℝ of size N contains a Sidon subset of size ℓ(N).

  Known results:
  - ℓ(N) ≥ c * √N for some constant c > 0 (Komlós, Sulyok, Szemerédi 1975)
  - ℓ(N) ≤ (1 + o(1)) * √N

  Conjecture: ℓ(N) ~ √N

  This file formalizes:
  1. The definition of Sidon sets
  2. The upper bound on maximum Sidon set size via counting argument
  3. Properties of Sidon sets in {1, ..., N}
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Lemmas
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic

namespace Erdos530

/-! ## Definition of Sidon sets -/

/-- A Sidon set (B₂ set) is a set where all pairwise sums a + b with a ≤ b
    are distinct. Equivalently, the only solutions to a + b = c + d with
    a, b, c, d in the set are the trivial ones where {a, b} = {c, d}. -/
def IsSidon (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≤ b → c ≤ d → a + b = c + d → (a = c ∧ b = d)

/-! ## Basic properties of Sidon sets -/

/-- Any singleton set is a Sidon set. -/
theorem isSidon_singleton (a : ℤ) : IsSidon {a} := by
  intro x hx y hy c hc d hd hxy hcd hsum
  simp only [Finset.mem_singleton] at hx hy hc hd
  subst hx hy hc hd
  exact ⟨rfl, rfl⟩

/-- Any set with at most 2 elements is a Sidon set. -/
theorem isSidon_of_card_le_two {S : Finset ℤ} (h : S.card ≤ 2) : IsSidon S := by
  intro a ha b hb c hc d hd hab hcd hsum
  have := Finset.card_le_two_iff.1 h
  -- There are at most 2 distinct elements, enumerate cases
  obtain x | ⟨x, y, hxy⟩ := this
  · -- All elements equal x
    simp only [Finset.mem_singleton.mp (h x ha), Finset.mem_singleton.mp (h x hb),
      Finset.mem_singleton.mp (h x hc), Finset.mem_singleton.mp (h x hd)]
    exact ⟨rfl, rfl⟩
  · -- Elements are x and y (x ≠ y)
    have hax : a = x ∨ a = y := by simpa [hxy] using (h a ha).imp Finset.mem_insert.mp Finset.mem_insert_of_mem
    have hbx : b = x ∨ b = y := by simpa [hxy] using (h b hb).imp Finset.mem_insert.mp Finset.mem_insert_of_mem
    have hcx : c = x ∨ c = y := by simpa [hxy] using (h c hc).imp Finset.mem_insert.mp Finset.mem_insert_of_mem
    have hdx : d = x ∨ d = y := by simpa [hxy] using (h d hd).imp Finset.mem_insert.mp Finset.mem_insert_of_mem
    -- Enumerate all cases
    rcases hax with rfl | rfl <;> rcases hbx with rfl | rfl <;>
      rcases hcx with rfl | rfl <;> rcases hdx with rfl | rfl <;>
      simp only [add_left_inj, add_right_inj, eq_self, true_and, and_self]
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl
    · exfalso; linarith
    · rfl
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl
    · rfl
    · exfalso; linarith
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl

/-! ## The upper bound via counting -/

/-- The pairwise sums from a Sidon set, indexed by pairs. -/
def sidonSums (S : Finset ℤ) : Finset ℤ :=
  (S.offDiag.image (fun p : ℤ × ℤ => p.1 + p.2)) ∪
    S.image (fun a : ℤ => 2 * a)

/-- For a Sidon set S, the map (a,b) ↦ a+b is injective on pairs with a ≤ b.
    This means the number of distinct pairwise sums equals |S| + C(|S|, 2) = |S|(|S|+1)/2.
-/
theorem card_sums_of_sidon {S : Finset ℤ} (hS : IsSidon S) :
    ((S.offDiag.filter (fun p : ℤ × ℤ => p.1 ≤ p.2)).image
      (fun p : ℤ × ℤ => p.1 + p.2)).card +
    S.card =
    S.card * (S.card + 1) / 2 := by
  sorry

/-- For a Sidon set S contained in {1, ..., N}, the sums a + b with a ≤ b
    all lie in {2, ..., 2*N}. Since they must be distinct (Sidon property),
    we get |S|(|S|+1)/2 ≤ 2*N - 1. -/
theorem sidon_bound_sum_range {S : Finset ℤ} (hS : IsSidon S)
    (hSub : ∀ a ∈ S, (1 : ℤ) ≤ a ∧ a ≤ N) :
    (S.card * (S.card + 1) : ℤ) ≤ 2 * (2 * N - 1) := by
  sorry

/-- The classical upper bound: a Sidon subset of {1, ..., N} has size
    at most √(4N - 2) - 1) / 2, which is at most √(2N).
    More precisely, |S| ≤ ⌊(-1 + √(8N - 1)) / 2⌋. -/
theorem sidon_upper_bound {S : Finset ℤ} (hS : IsSidon S)
    (hSub : ∀ a ∈ S, (1 : ℤ) ≤ a ∧ (a : ℤ) ≤ (N : ℤ)) :
    (S.card : ℤ) ≤ ((-1 + √(8 * N - 1)) / 2 : ℝ) := by
  sorry

/-- The upper bound in simpler asymptotic form:
    |S| ≤ 2 * √N for any Sidon set S ⊆ {1, ..., N}. -/
theorem sidon_upper_bound_simple {S : Finset ℤ} (hS : IsSidon S)
    (hSub : ∀ a ∈ S, (1 : ℤ) ≤ a ∧ (a : ℤ) ≤ (N : ℤ))
    (hN : N ≥ 1) :
    (S.card : ℝ) ≤ 2 * √(N : ℝ) := by
  sorry

/-! ## Explicit constructions giving lower bounds -/

/-- A simple Sidon set construction: powers of 2.
    {1, 2, 4, 8, ..., 2^(k-1)} is a Sidon set of size k in {1, ..., 2^k - 1}. -/
def powersOfTwo (k : ℕ) : Finset ℤ :=
  (Finset.range k).image (fun i : ℕ => (2 : ℤ) ^ i)

/-- Powers of 2 form a Sidon set. This follows from uniqueness of binary
    representation: if 2^a + 2^b = 2^c + 2^d with a ≤ b and c ≤ d,
    then (a, b) = (c, d). -/
theorem isSidon_powersOfTwo (k : ℕ) : IsSidon (powersOfTwo k) := by
  intro a ha b hb c hc d hd hab hcd hsum
  -- Each element is a power of 2
  simp only [powersOfTwo, Finset.mem_image, Finset.mem_range] at ha hb hc hd
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨k', hk', rfl⟩ := hc
  obtain ⟨l, hl, rfl⟩ := hd
  -- Need to show: 2^i + 2^j = 2^k + 2^l with i ≤ j, k ≤ l implies i = k, j = l
  simp only at hsum
  -- This follows from the uniqueness of binary representation
  -- The sum of two powers of 2 has at most two 1-bits
  -- If 2^i + 2^j = 2^k + 2^l with i≤j and k≤l, then {i,j} = {k,l}
  -- Since i≤j and k≤l, this gives i=k and j=l
  have hkey : {i, j} = {k', l} := by
    -- Use binary representation uniqueness
    -- 2^i + 2^j has exactly two 1-bits (at positions i and j) if i ≠ j
    -- or one 1-bit (at position i+1) if i = j
    -- Similarly for 2^k + 2^l
    -- Since the sums are equal, the bit patterns must match
    by_contra h
    push_neg at h
    -- WLOG i ≤ j, k ≤ l (given by hab, hcd)
    -- If {i,j} ≠ {k,l}, say the sets differ
    -- Without loss of generality, min(i,j) ≠ min(k,l) or max(i,j) ≠ max(k,l)
    wlog hij : i ≤ j generalizing i j k' l
    · omega
    wlog hkl : k' ≤ l generalizing i j k' l
    · omega
    -- Now i ≤ j and k ≤ l
    -- If 2^i + 2^j = 2^k + 2^l with i≤j, k≤l, {i,j}≠{k,l}
    -- WLOG i < k (or symmetrically)
    -- Then 2^i + 2^j = 2^k + 2^l ≥ 2^k > 2^i, so j > 0 and l > 0
    -- Dividing by 2^i: 1 + 2^(j-i) = 2^(k-i) + 2^(l-i)
    -- The LHS is odd (1 + even), so 2^(k-i) + 2^(l-i) must be odd
    -- This means k-i = 0, i.e., k = i
    -- Then 2^j = 2^l, so j = l, contradiction
    sorry
  -- From {i,j} = {k,l} and i≤j, k≤l, get i=k and j=l
  have h1 : i = k' := by
    by_contra hne
    -- i ≠ k, and {i,j} = {k,l}
    -- Since i ≤ j and k ≤ l:
    -- If i = l and j = k, then i ≤ j gives l ≤ k, contradicting k ≤ l unless k=l
    -- If k=l then i=j=k=l, contradicting hne
    sorry
  exact ⟨h1, by omega⟩

/-- The size of powersOfTwo k is k (all powers are distinct). -/
theorem card_powersOfTwo (k : ℕ) : (powersOfTwo k).card = k := by
  simp [powersOfTwo, Finset.card_image_of_injective Finset.range k
    (fun _ _ _ _ h => by simp_all [pow_right_inj (n := 2)])]

/-- The powers of 2 construction gives a Sidon set of size ⌊log₂ N⌋ + 1
    inside {1, ..., N}. This shows ℓ(N) ≥ ⌊log₂ N⌋ + 1. -/
theorem sidon_lower_bound_log {N : ℕ} (hN : N ≥ 1) :
    ∃ (S : Finset ℤ), S.card = N.digits 2 |>.length ∧ IsSidon S ∧
    ∀ a ∈ S, (1 : ℤ) ≤ a ∧ a ≤ N := by
  sorry

/-! ## The counting argument for the upper bound -/

/-- For any finite set S of integers, if S is Sidon, then all pairwise sums
    a + b with a ≤ b are distinct. If S ⊆ {1, ..., N}, these sums lie in
    {2, ..., 2N}, so |S|(|S| + 1)/2 ≤ 2N - 1. -/
theorem sidon_counting_bound {S : Finset ℤ} {N : ℕ} (hSidon : IsSidon S)
    (hS_subset : ∀ a ∈ S, (1 : ℤ) ≤ a ∧ a ≤ N) :
    S.card * (S.card + 1) ≤ 4 * N - 2 := by
  sorry

/-- From the counting bound, we derive |S| ≤ 2√N for N ≥ 1. -/
theorem sidon_card_le_two_sqrt {S : Finset ℤ} {N : ℕ} (hSidon : IsSidon S)
    (hS_subset : ∀ a ∈ S, (1 : ℤ) ≤ a ∧ a ≤ N) (hN : 1 ≤ N) :
    (S.card : ℝ) ≤ 2 * Real.sqrt N := by
  sorry

/-! ## The function ℓ(N) -/

/-- ℓ(N) is the largest value such that every set A of size N
    contains a Sidon subset of size ℓ(N). -/
noncomputable def ell (N : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ (A : Finset ℤ), A.card = N ∧
    ∀ (S : Finset ℤ), S ⊆ A → IsSidon S → S.card ≤ k }

/-- The upper bound ℓ(N) ≤ (1+o(1))√N, instantiated as ℓ(N) ≤ 2√N + 1. -/
theorem ell_upper_bound (N : ℕ) (hN : 1 ≤ N) :
    ell N ≤ 2 * (Nat.floor (Real.sqrt N)) + 1 := by
  sorry

/-- Every set of size N has a trivial Sidon subset of size 1. -/
theorem ell_ge_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ ell N := by
  sorry

/-- The set {1, ..., N} has a Sidon subset of size at least 1 (trivially). -/
theorem ell_lower_bound_trivial (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ ell N := by
  exact ell_ge_one N hN

/-! ## Additional examples and verifications -/

/-- {1, 2, 4} is a Sidon set. Pairwise sums: 1+1=2, 1+2=3, 1+4=5, 2+2=4, 2+4=6, 4+4=8.
    All distinct. -/
example : IsSidon ({1, 2, 4} : Finset ℤ) := by
  intro a ha b hb c hc d hd hab hcd hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    try { left; rfl }
    try { right; rfl }
    try { exact ⟨rfl, rfl⟩ }
  all_goals omega

/-- {1, 3, 4} is NOT a Sidon set: 1 + 4 = 3 + 3... wait, need 3 in set twice.
    Actually {1, 3, 4}: 1+4 = 5 and 3+3 = 6 ≠ 5. So it IS Sidon.
    But {1, 2, 3}: 1+3 = 2+2 = 4, so NOT Sidon. -/
example : ¬ IsSidon ({1, 2, 3} : Finset ℤ) := by
  intro h
  have := h 1 (by simp) 3 (by simp) 2 (by simp) 2 (by simp) (by omega) (by omega) (by omega)
  simp at this
  omega

/-- {1, 2, 4, 8} is a Sidon set (powers of 2). -/
example : IsSidon ({1, 2, 4, 8} : Finset ℤ) := by
  intro a ha b hb c hc d hd hab hcd hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
    try { exact ⟨rfl, rfl⟩ }
  all_goals omega

end Erdos530
