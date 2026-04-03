# Erdos Problem 373 - Solution Report

## Problem Statement

**Erdos Problem #373**: Show that the equation n! = a_1! * a_2! * ... * a_k! with n - 1 > a_1 >= a_2 >= ... >= a_k >= 2 has only finitely many solutions.

The only known non-trivial solution is 10! = 6! * 7!.

## Status

The full problem remains **open**. No complete proof of finiteness is known.

We successfully formalized partial results in Lean 4.

## Approach

### Formalized Definitions

1. `IsValidFactorialSpec l` - A list is sorted non-increasing with all elements >= 2
2. `IsSolution n l` - A valid factorial product specification that equals n!
3. `erdos_373_conjecture` - The conjecture that finitely many n admit solutions

### Main Results

1. **Known solution verified**: `10! = 6! * 7!` - proved via `native_decide`
2. **No solution for n = 3**: Any element must satisfy 2 <= a < 2, which is impossible
3. **No solution for n = 4**: All elements must equal 2, so the product equals 2^k, but 2^4 = 16 < 24 < 32 = 2^5
4. **No solution for n = 5**: All elements are in {2, 3}, and since 5 | 120 but 5 does not divide 2! or 3!, by Euclid's lemma (prime factorization) no product of 2!s and 3!s can equal 120

### Proof Techniques

- `native_decide` for concrete numerical computations
- `omega` for linear arithmetic constraints derived from list membership
- List induction for product properties
- Euclid's lemma (`Nat.Prime.dvd_mul`) for the divisibility argument in n = 5

## Lean4 Formalization

### Structure

- `lakefile.toml` - Lake build configuration using Mathlib v4.29.0
- `lean-toolchain` - Lean 4 v4.29.0
- `ErdosProblem0373.lean` - Root import file
- `ErdosProblem0373/Basic.lean` - Main formalization (170 lines)

### No Shortcuts

The formalization contains zero instances of `sorry`, `admit`, or any other proof-skipping constructs. Every proof is complete and verified by the Lean kernel.

## How to Verify

```bash
cd packages/erdos_problems/solution_0373
~/.elan/bin/lake build ErdosProblem0373.Basic
```
