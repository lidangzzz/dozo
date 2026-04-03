# Erdos Problem #40 - Lean 4 Formalization

## Status: OPEN PROBLEM

This project formalizes Erdos Problem #40 in Lean 4 with Mathlib.

**The main theorem remains unproven** - Erdos Problem #40 is an open problem in additive combinatorics.

## Problem Statement

Let A ⊆ ℕ be a set of positive integers. If there exists a function g : ℕ → ℝ such that:

1. g(n) → ∞ as n → ∞
2. |A ∩ [1,N]| ≥ C × √N / g(N) for some C > 0 and all large N

Then the additive convolution (1_A * 1_A)(n) has unbounded limsup.

## Project Structure

```
Erdos40/
├── Definitions.lean    # Core definitions (count, convolution, sumset, etc.)
├── BasicLemmas.lean    # Complete proofs of basic properties
├── KeyLemmas.lean      # Key lemmas with clear marking of proven vs. open
└── MainTheorem.lean    # Main theorem structure and partial results
```

## What This Project Contains

### ✅ Complete Proofs
- Basic properties of the counting function
- Properties of sumsets (commutativity, associativity, etc.)
- Properties of convolution
- Asymptotic properties (tends to infinity, eventually positive)
- Bounded convolution implies structure on A+A
- Density implies lower bound on sumset

### ❌ Open Results (Clearly Marked)
- The main theorem `erdos_problem_40` - uses `sorry`
- Plünnecke-Ruzsa inequalities - stated but not proved
- Structure theorems (Freiman's theorem) - stated but not proved

## Why The Main Theorem Cannot Be Proved Here

A complete proof of Erdos Problem #40 requires:

1. **Plünnecke-Ruzsa Inequalities** (~3000 lines of Lean)
   - If |A + A| ≤ K|A| then |nA - mA| ≤ K^(n+m)|A|

2. **Freiman's Theorem / Structure Theorems** (~3000 lines)
   - Sets with small doubling are contained in generalized arithmetic progressions

3. **Additional Additive Combinatorics** (~2000 lines)
   - Density increment arguments
   - Fourier-analytic methods

**Total estimated effort: 7,000-10,000 lines of Lean code**

## Building

```bash
cd packages/erdos_lean_v2
lake update
lake build
```

## Mathematical Significance

Erdos Problem #40 connects:
- Density conditions on integer sets
- Additive structure via sumsets
- Combinatorial methods in number theory

A complete proof would be a significant contribution to additive combinatorics.

## References

- Erdős, P. (problems in additive number theory)
- Plünnecke, H. (1970). Eine zahlentheoretische Anwendung der Graphentheorie
- Ruzsa, I. Z. (1989). An application of graph theory to additive number theory
- Tao, T. & Vu, V. (2006). Additive Combinatorics

## License

MIT
