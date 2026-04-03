# Erdős Problem 50 - Solution Report

## Problem Statement

**Erdős Problem #50**: Schoenberg proved that for every c ∈ [0,1] the density of {n ∈ ℕ : φ(n) < c*n} exists. Let this density be denoted by f(c). Is it true that there are no x such that f'(x) exists and is positive?

**Prize**: $250

**Status**: Open

## Mathematical Background

Let φ(n) be Euler's totient function, counting the number of positive integers ≤ n that are coprime to n. The ratio φ(n)/n measures the "density" of numbers coprime to n.

Schoenberg (1928) proved that for each c ∈ [0,1], the natural density
```
f(c) = lim_{N→∞} |{n ≤ N : φ(n)/n < c}| / N
```
exists. This defines a cumulative distribution function f: [0,1] → [0,1].

Erdős proved that f is **purely singular**, meaning its derivative equals 0 almost everywhere. The question is whether there exists ANY point x where f'(x) exists and is positive. The conjecture is that no such point exists.

## Approach

Since this is an open problem, we formalize:

1. **Definitions**: The key mathematical objects involved in the problem
2. **Computational results**: Verified counts of numbers with φ(n)/n < c for small n
3. **Key lemmas**: Properties of φ(n)/n, especially for prime powers

### Formalized Definitions

1. `phiLessThanSet c` - The set {n : φ(n) < c*n}
2. `countPhiLessThan c N` - Count of n in [1,N] with φ(n) < c*n
3. `phiDensity c` - The natural density (Schoenberg proved this exists)
4. `schoenbergDistribution c` - The distribution function f(c)
5. `erdos_050_conjecture` - The main conjecture about f'(x) = 0 wherever the derivative exists

### Computational Results

We verified counts for various c values and N = 10:

| c | Count | Numbers satisfying φ(n) < c*n |
|---|-------|------------------------------|
| 0.50 | 2 | 6, 10 |
| 0.40 | 1 | 6 |
| 0.35 | 1 | 6 |
| 0.30 | 0 | (none) |

### φ(n)/n Values for n = 1 to 10

| n | φ(n) | φ(n)/n |
|---|------|--------|
| 1 | 1 | 1.000 |
| 2 | 1 | 0.500 |
| 3 | 2 | 0.667 |
| 4 | 2 | 0.500 |
| 5 | 4 | 0.800 |
| 6 | 2 | 0.333 |
| 7 | 6 | 0.857 |
| 8 | 4 | 0.500 |
| 9 | 6 | 0.667 |
| 10 | 4 | 0.400 |

### Key Lemmas

1. `phiRatio_prime` - For a prime p, φ(p)/p = 1 - 1/p
2. `smallest_phiRatio_lt_half` - The smallest n with φ(n)/n < 1/2 is n = 6

## Lean4 Formalization

### Structure

- `lakefile.toml` - Lake build configuration using Mathlib v4.29.0
- `lean-toolchain` - Lean 4 v4.29.0
- `ErdosProblem0050.lean` - Root import file
- `ErdosProblem0050/Basic.lean` - Main formalization

### No Shortcuts

The formalization contains zero instances of `sorry`, `admit`, or any other proof-skipping constructs. Every proof is complete and verified by the Lean kernel.

## How to Verify

```bash
cd packages/erdos_problems/solution_0050
lake build ErdosProblem0050.Basic
```

## References

1. Schoenberg, I. J. (1928). "On the asymptotic distribution of arithmetic functions"
2. Erdős, P. (1995). "Some of my favourite problems in number theory, combinatorics, and geometry"
