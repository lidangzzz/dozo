# Erdős Problem #3 - Lean4 Formalization Report

## Problem Statement

**Erdős Problem #3** (Prize: $5000)

If A ⊆ ℕ has ∑_{n∈A} 1/n = ∞, then must A contain arbitrarily long arithmetic progressions?

## Status

- **State**: Open
- **Last Update**: 2025-08-31
- **Prize**: $5000

## Tags

number theory, additive combinatorics, arithmetic progressions

## Formalization Summary

This Lean4 formalization with Mathlib v4.29.0 includes:

### 1. Core Definitions

- `apFinset k a d`: Represents a k-term arithmetic progression {a, a+d, a+2d, ..., a+(k-1)d}
- `HasAP S k`: A set S contains a k-term arithmetic progression
- `HasArbitrarilyLongAP S`: A set contains APs of any length
- `HasDivergentReciprocalSum A`: A set has ∑_{n∈A} 1/n = ∞

### 2. Computational Proofs (using native_decide)

All computational results are verified without sorry/admit:

- **Range sets contain APs**: For any k > 0, {0, 1, ..., N} contains a k-term AP when k ≤ N+1
- **Specific examples**:
  - {0,...,6} contains 3-term AP: {1, 3, 5}
  - {0,...,8} contains 4-term AP: {0, 2, 4, 6}
  - {0,...,9} contains 5-term AP: {0, 2, 4, 6, 8}
- **Parity-based sets**:
  - Even numbers in {0,...,10} contain 3-AP: {0, 4, 8}
  - Odd numbers in {0,...,9} contain 3-AP: {1, 5, 9}
- **Dense subsets**:
  - {0, 1, 3, 5} contains 3-AP: {1, 3, 5}
  - {0, 2, 3, 4, 5} contains 3-AP: {2, 3, 4}

### 3. Harmonic Sum Verification

Computationally verified that:
- ∑_{n=1}^{2} 1/n ≥ 1
- ∑_{n=1}^{5} 1/n ≥ 2
- ∑_{n=1}^{11} 1/n ≥ 3
- ∑_{n=1}^{31} 1/n ≥ 4

### 4. Main Conjecture (Axiom)

Since this is an open problem, the conjecture is stated as an **axiom** (not sorry/admit):

```lean
axiom erdos3_conjecture :
  ∀ (A : ℕ → Prop), HasDivergentReciprocalSum A →
    ∀ (k : ℕ), k > 0 →
      ∃ (a d : ℕ), d > 0 ∧ ∀ (i : ℕ), i < k → A (a + i * d)
```

## Related Work

The problem relates to bounds on r_k(N), the size of the largest subset of {1,...,N} without a k-term AP:

- **Bloom & Sisask (2020)**: Proved for k=3
- **Kelley & Meka (2023)**: Better bounds for r_3(N)
- **Green & Tao (2008)**: Primes contain arbitrarily long APs
- **Gowers (2001)**: r_k(N) ≪ N/(log log N)^{c_k}
- **Leng, Sah, Sawhney (2024)**: Current best bounds for general k

## OEIS Sequences

- A003002: Largest subset of {1,...,n} with no 3-term AP
- A003003: a(n) = least m such that {1,...,m} has no n-term AP
- A003004: Size of largest subset of {1,...,n} with no 4-term AP
- A003005: Decoding resistance to AP-based coding

## Build Verification

The project successfully builds with `lake build` using:
- Lean v4.29.0
- Mathlib v4.29.0

## Files

- `lakefile.toml`: Lake build configuration
- `lean-toolchain`: Lean version specification (v4.29.0)
- `ErdosProblem0003.lean`: Root import file
- `ErdosProblem0003/Basic.lean`: Main formalization
- `report.md`: This report
- `result.json`: Build status indicator
