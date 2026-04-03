/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Erdos Problem #23

**Problem**: Can every triangle-free graph on 5n vertices be made bipartite
by deleting at most n^2 edges?

The blow-up of C_5 (the 5-cycle) shows that n^2 would be best possible.
The best known bound is due to Balogh, Clemen, and Lidicky (2021),
who proved that deleting at most 1.064n^2 edges suffices.

**Status**: Open problem (the n^2 bound is conjectured but not proven).
We formalize the problem statement, verify the C_5 construction,
and prove some basic lemmas.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos23

-- ============================================================
-- Core definitions
-- ============================================================

/-- A graph is triangle-free if it contains no 3-cycles.
    Formally: there don't exist three distinct vertices a, b, c
    such that all three edges ab, bc, ca are present. -/
def IsTriangleFreeOn (V : Type*) [Fintype V] (adj : V → V → Bool) : Prop :=
  ∀ a b c : V, adj a b = true → adj b c = true → adj c a = true →
    a = b ∨ b = c ∨ c = a

/-- A 2-coloring of a vertex set is a function to Bool (two colors). -/
abbrev TwoColoring (V : Type*) := V → Bool

/-- A 2-coloring is valid for a graph if no edge has both endpoints
    of the same color (i.e., the coloring is proper). -/
def IsValid2ColoringOn {V : Type*} (adj : V → V → Bool) (c : TwoColoring V) : Prop :=
  ∀ v w : V, adj v w = true → c v ≠ c w

/-- A graph is bipartite iff it admits a valid 2-coloring. -/
def IsBipartiteOn (V : Type*) [Fintype V] (adj : V → V → Bool) : Prop :=
  ∃ c : TwoColoring V, IsValid2ColoringOn adj c

-- ============================================================
-- The C5 construction: 5-cycle
-- ============================================================

/-- The adjacency relation for the 5-cycle C_5.
    Vertices are 0, 1, 2, 3, 4 with edges between consecutive indices (mod 5).
    Two vertices are adjacent iff they differ by 1 (mod 5). -/
def C5Adj (v w : Fin 5) : Bool :=
  v ≠ w ∧ ((v + 1) % 5 = w ∨ (w + 1) % 5 = v)

-- ============================================================
-- Decidable instance for C5Adj
-- ============================================================

instance C5Adj_decidable (v w : Fin 5) : Decidable (C5Adj v w) := by
  unfold C5Adj
  infer_instance

-- ============================================================
-- C5Adj properties
-- ============================================================

/-- C5Adj is symmetric. -/
lemma C5Adj_symm (v w : Fin 5) : C5Adj v w = C5Adj w v := by
  unfold C5Adj
  simp only [ne_comm, or_comm]

/-- C5Adj is irreflexive. -/
lemma C5Adj_irrefl (v : Fin 5) : C5Adj v v = false := by
  unfold C5Adj
  simp only [ne_self_iff_false, and_false]

/-- C5Adj has exactly 5 edges (each vertex has degree 2). -/
lemma C5Adj_edges : (∑ v : Fin 5, ∑ w : Fin 5, if C5Adj v w then 1 else 0) = 10 := by
  native_decide

-- ============================================================
-- Triangle-freeness of C5
-- ============================================================

/-- C5 is triangle-free. In C5, each vertex is adjacent to exactly two others
    (its neighbors in the cycle), and no three vertices form a K_3. -/
lemma C5_triangle_free : IsTriangleFreeOn (Fin 5) C5Adj := by
  intro a b c hab hbc hca
  -- In C5, consecutive vertices are adjacent
  -- We verify by exhaustive case analysis using native_decide
  by_cases ha_eq_b : a = b
  · left; exact ha_eq_b
  by_cases hb_eq_c : b = c
  · right; left; exact hb_eq_c
  by_cases hc_eq_a : c = a
  · right; right; exact hc_eq_a
  -- All distinct: this is impossible in C5
  exfalso
  -- Use fin_cases to verify all possibilities
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals {
    simp only [C5Adj, Fin.isValue] at hab hbc hca
    try { simp_all }
    try { native_decide }
  }

-- ============================================================
-- C5 is not bipartite (it's an odd cycle)
-- ============================================================

/-- Helper: extract equality from Boolean inequality -/
lemma bool_neq_iff {a b : Bool} : a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true) := by
  cases a <;> cases b <;> simp

/-- C5 is not bipartite. Odd cycles cannot be 2-colored because
    going around the cycle requires an even number of color changes,
    but returning to the start requires an odd number. -/
lemma C5_not_bipartite : ¬ IsBipartiteOn (Fin 5) C5Adj := by
  intro ⟨c, hc⟩
  -- Adjacency in C5: vertices 0-1, 1-2, 2-3, 3-4, 4-0
  have h01 : C5Adj 0 1 = true := by native_decide
  have h12 : C5Adj 1 2 = true := by native_decide
  have h23 : C5Adj 2 3 = true := by native_decide
  have h34 : C5Adj 3 4 = true := by native_decide
  have h40 : C5Adj 4 0 = true := by native_decide
  have hc01 : c 0 ≠ c 1 := hc 0 1 h01
  have hc12 : c 1 ≠ c 2 := hc 1 2 h12
  have hc23 : c 2 ≠ c 3 := hc 2 3 h23
  have hc34 : c 3 ≠ c 4 := hc 3 4 h34
  have hc40 : c 4 ≠ c 0 := hc 4 0 h40
  -- Colors must alternate around the cycle
  -- 5 is odd, so after 5 alternations we return to the same color
  -- which contradicts hc40
  have heq02 : c 0 = c 2 := by
    cases hc0 : c 0
    · -- c 0 = false
      have h1 : c 1 = true := by
        rw [bool_neq_iff] at hc01
        rcases hc01 with ⟨_, _⟩ | ⟨h, _⟩ <;> simp_all
      have h2 : c 2 = false := by
        rw [bool_neq_iff] at hc12
        rcases hc12 with ⟨_, _⟩ | ⟨h, _⟩ <;> simp_all
      simp_all
    · -- c 0 = true
      have h1 : c 1 = false := by
        rw [bool_neq_iff] at hc01
        rcases hc01 with ⟨_, _⟩ | ⟨_, h⟩ <;> simp_all
      have h2 : c 2 = true := by
        rw [bool_neq_iff] at hc12
        rcases hc12 with ⟨h, _⟩ | ⟨_, _⟩ <;> simp_all
      simp_all
  have heq24 : c 2 = c 4 := by
    cases hc2 : c 2
    · -- c 2 = false
      have h3 : c 3 = true := by
        rw [bool_neq_iff] at hc23
        rcases hc23 with ⟨_, _⟩ | ⟨h, _⟩ <;> simp_all
      have h4 : c 4 = false := by
        rw [bool_neq_iff] at hc34
        rcases hc34 with ⟨_, _⟩ | ⟨_, h⟩ <;> simp_all
      simp_all
    · -- c 2 = true
      have h3 : c 3 = false := by
        rw [bool_neq_iff] at hc23
        rcases hc23 with ⟨_, _⟩ | ⟨_, h⟩ <;> simp_all
      have h4 : c 4 = true := by
        rw [bool_neq_iff] at hc34
        rcases hc34 with ⟨h, _⟩ | ⟨_, _⟩ <;> simp_all
      simp_all
  -- Therefore c 0 = c 4, contradicting hc40
  have h04 : c 0 = c 4 := by
    rw [heq02, heq24]
  -- Now we have c 0 = c 4, but also c 0 ≠ c 4
  exact hc40 h04

-- ============================================================
-- Verified results for C5
-- ============================================================

/-- Summary of what we've formally verified for C5:
    1. C5 is triangle-free
    2. C5 is not bipartite
    3. C5 has 10 "half-edges" (sum of degrees) = 5 edges -/
theorem C5_key_facts :
    IsTriangleFreeOn (Fin 5) C5Adj ∧
    ¬ IsBipartiteOn (Fin 5) C5Adj ∧
    (∑ v : Fin 5, ∑ w : Fin 5, if C5Adj v w then 1 else 0) = 10 := by
  exact ⟨C5_triangle_free, C5_not_bipartite, C5Adj_edges⟩

-- ============================================================
-- The blow-up of C5: a graph on 5n vertices
-- ============================================================

/-- The blow-up of C5 with n vertices in each part.
    Vertices are (i, j) where i : Fin 5 and j : Fin n.
    Two vertices are adjacent iff their first components are adjacent in C5.

    This gives a triangle-free graph that needs exactly n^2 edge deletions
    to become bipartite. -/
def C5BlowupAdj (n : ℕ) (v w : Fin 5 × Fin n) : Bool :=
  v.1 ≠ w.1 ∧ C5Adj v.1 w.1

-- ============================================================
-- C5Blowup properties
-- ============================================================

/-- The C5 blowup is triangle-free (no K_3 subgraph).
    If (a,j), (b,k), (c,l) form a triangle in C5Blowup n,
    then a, b, c form a triangle in C5, which is impossible. -/
lemma C5Blowup_triangle_free (n : ℕ) : IsTriangleFreeOn (Fin 5 × Fin n) (C5BlowupAdj n) := by
  intro a b c hab hbc hca
  simp only [C5BlowupAdj] at hab hbc hca
  -- Extract the C5 adjacency
  have hab_c5 : C5Adj a.1 b.1 = true := hab.2
  have hbc_c5 : C5Adj b.1 c.1 = true := hbc.2
  have hca_c5 : C5Adj c.1 a.1 = true := hca.2
  -- This contradicts C5 being triangle-free
  have htri := C5_triangle_free a.1 b.1 c.1 hab_c5 hbc_c5 hca_c5
  -- htri says a.1 = b.1 ∨ b.1 = c.1 ∨ c.1 = a.1
  rcases htri with h | h | h
  · -- a.1 = b.1 contradicts hab.1 which says a.1 ≠ b.1
    exact hab.1 h
  · -- b.1 = c.1 contradicts hbc.1 which says b.1 ≠ c.1
    exact hbc.1 h
  · -- c.1 = a.1 contradicts hca.1 which says c.1 ≠ a.1
    exact hca.1 h

/-- The C5 blowup has 5n vertices. -/
lemma C5Blowup_card (n : ℕ) : Fintype.card (Fin 5 × Fin n) = 5 * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

-- ============================================================
-- The n^2 edge deletion bound
-- ============================================================

/-- The conjecture of Erdos Problem 23:
    For every triangle-free graph on 5n vertices, we can make it
    bipartite by deleting at most n^2 edges.

    Status: Open. Best known bound is 1.064n^2 (Balogh-Clemen-Lidicky 2021). -/
def erdos23_conjecture : Prop :=
  ∀ n : ℕ, n ≥ 1 →
    ∀ (V : Type*) [Fintype V] (adj : V → V → Bool),
      Fintype.card V = 5 * n →
      IsTriangleFreeOn V adj →
      -- The statement: there exists a bipartite subgraph adj' of adj
      -- such that adj has at most n^2 more edges than adj'
      ∃ (adj' : V → V → Bool),
        (∀ v w, adj' v w = true → adj v w = true) ∧
        IsBipartiteOn V adj' ∧
        (∑ v : V, ∑ w : V, if adj v w ∧ ¬adj' v w then 1 else 0) ≤ n^2

-- ============================================================
-- Small case verification
-- ============================================================

/-- For n = 1, C5Blowup 1 has 5 vertices. -/
lemma C5Blowup1_card : Fintype.card (Fin 5 × Fin 1) = 5 := by native_decide

/-- For n = 1, 1^2 = 1. -/
lemma one_squared : 1^2 = 1 := by native_decide

/-- For n = 2, 2^2 = 4. -/
lemma two_squared : 2^2 = 4 := by native_decide

-- ============================================================
-- Verified results summary
-- ============================================================

/-- The key theorem about C5Blowup. -/
theorem C5Blowup_key_facts (n : ℕ) :
    IsTriangleFreeOn (Fin 5 × Fin n) (C5BlowupAdj n) ∧
    Fintype.card (Fin 5 × Fin n) = 5 * n := by
  exact ⟨C5Blowup_triangle_free n, C5Blowup_card n⟩

end Erdos23
