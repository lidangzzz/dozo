# Erdos Problem #40 - Lean 4 Formalization

A formalization of Erdos Problem #40 in Lean 4, following a DAG structure.

## Problem Statement

**Erdos Problem #40**: For what functions g(N) → ∞ is it true that
```
|A ∩ {1,...,N}| >> N^(1/2)/g(N)
```
implies
```
limsup (1_A * 1_A)(n) = ∞?
```

## Project Structure

```
erdos_lean/
├── lakefile.lean          # Build configuration
├── lean-toolchain         # Lean version (v4.12.0)
├── Main.lean              # Entry point
├── Erdos40.lean           # Main import file
└── Erdos40/
    ├── Axioms.lean        # Layer 0: Foundational axioms
    ├── Definitions.lean   # Layer 1: Core definitions
    ├── BasicLemmas.lean   # Layer 2: Basic lemmas
    ├── IntermediateLemmas.lean  # Layer 3: Intermediate results
    ├── KeyLemmas.lean     # Layer 4: Key lemmas
    ├── Propositions.lean  # Layer 5: Main propositions
    └── MainTheorem.lean   # Layer 6-7: Main theorem
```

## DAG Structure

```
Layer 7: MAIN_THEOREM
    ↑
Layer 6: CONTRADICTION
    ↑
Layer 5: Propositions I, II, III, IV
    ↑
Layer 4: Key Lemmas (density_threshold, contradiction_form)
    ↑
Layer 3: Intermediate Lemmas (uniform_bound, max_convolution)
    ↑
Layer 2: Basic Lemmas (sum_pairs, support_size, max_average)
    ↑
Layer 1: Definitions (convolution, sumset, density)
    ↑
Layer 0: Axioms (pigeonhole, real analysis)
```

## Proof Strategy

**Proof by Contradiction**:

1. **Assume** limsup (1_A * 1_A)(n) < ∞
2. **Then** ∃M: ∀n, convolution(n) ≤ M (uniform bound)
3. **This implies** |A ∩ [1,N]| ≤ √(2MN) (by pigeonhole)
4. **But** hypothesis gives |A ∩ [1,N]| ≥ C√N/g(N) with g(N) → ∞
5. **Since** g(N) → ∞, eventually g(N) > 2M/C²
6. **This makes** lower bound < upper bound, contradiction
7. **Therefore** limsup = ∞ ∎

## Key Definitions

```lean
-- Additive convolution
def additiveConvolution (A : Finset ℕ) (n : ℕ) : ℕ :=
  (A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card

-- Counting function
def countingFunction (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 N).toFinset.card

-- Erdos 40 condition
def Erdos40Condition (A : Set ℕ) (g : ℕ → ℝ) : Prop :=
  TendsToInfinity g ∧
  ∃ C > 0, ∃ N₀, ∀ N ≥ N₀,
    countingFunction A N ≥ C * Real.sqrt N / g N
```

## Building

```bash
# Install Lean and Lake
# See: https://leanprover.github.io/lean4/doc/

# Build the project
lake build

# Run the executable
lake exe erdos40

# Type-check only (faster)
lake env lean Erdos40.lean
```

## Status

| Layer | Status | Description |
|-------|--------|-------------|
| 0 | ✅ | Axioms complete |
| 1 | ✅ | Definitions complete |
| 2 | 🔄 | Basic lemmas (some proofs incomplete) |
| 3 | 🔄 | Intermediate lemmas (some proofs incomplete) |
| 4 | 🔄 | Key lemmas (some proofs incomplete) |
| 5 | 🔄 | Propositions (some proofs incomplete) |
| 6-7 | 🔄 | Main theorem (framework complete) |

## Mathematical Background

### Additive Convolution
For A ⊆ ℕ, define:
- (1_A * 1_A)(n) = #{(a, a') ∈ A² : a + a' = n}

This counts representations of n as a sum from A.

### Key Insight
If |A ∩ [1,N]| is large (≈ √N), then by pigeonhole:
- There are |A|² ≈ N pairs
- These give sums in [2, 2N] (at most 2N values)
- So some n has ≈ |A|²/(2N) ≈ 1/2 representations

### The Erdos Threshold
The threshold √N comes from:
- If |A| ≪ √N, pairs ≪ N, sparse support, bounded limsup possible
- If |A| ≫ √N, pairs ≫ N, dense support, unbounded limsup required

## References

- Erdős, P. "Problems and results in additive number theory"
- Tao, T. & Vu, V. "Additive Combinatorics"
- Nathanson, M. "Additive Number Theory: The Classical Bases"
