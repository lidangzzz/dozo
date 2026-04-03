# Erdos Problem 40 - Solution Report

## Problem Statement

**Erdos Problem #40**: For what functions g(N) -> infinity is it it true that
  |A ∩ {1,...,N}| >> N^(1/2)/g(N)
implies
  limsup 1_A * 1_A(n) = infinity?

This is a stronger form of the Erdos-Turan conjecture on additive bases. The conjecture states that if a set A has sufficient density (specifically, density growing at least as N^(1/2)/g(N) for some function g(N) -> infinity), then the additive convolution of1_A * 1_A should have unbounded limsup.

## Status

The full problem remains **open**. This is a famous unsolved problem with a **$500 prize** offered by Erdos.

We successfully formalized the problem statement and Lean 4.

## Approach

### Formalized Definitions

1. `indicator A n` - The indicator function of a Finset A, Returns 1 if n ∈ A, 0 otherwise.

2. `additiveConvolution A n` - The additive convolution (1_A * 1_A)(n), counts the number of ways to write n as a sum of two elements from A (ordered pairs). This equals the number of representations n = a + b with a, b ∈ A.

3. `TendsToInfinity g` - A function g : N -> R tends to infinity.

4. `SatisfiesDensityCondition A g c` - The density condition for a Set A.

5. `LimsupConvolutionInfinity A` - The limsup of the convolution tends to infinity.

6. `erdos_40_conjecture_for_finset` - The conjecture for Finsets.

7. `erdos_40_exists_function` - The existence claim that some function exists.

### Main Results

1. **Computational verification of**: We verified concrete examples using `native_decide`:
   - For test sets {1,2,3,4}, {1,2}, {1}, ∅, we computed convolution values
   - Maximum convolution for testSet1 is 4 (at n = 5)

2. **Growth rate lemmas**: `const_not_tends_to_infinity` - Constant functions don't tend to infinity

3. **Identity tends to infinity**: `id_tends_to_infinity` - The identity function (as real) tends to infinity

4. **Basic properties**:
   - `indicator_le_one`: Indicator is always 0 or 1
   - `convolution_nonneg`: Convolution is non-negative
   - `convolution_le`: Convolution is at most n + 1

### Proof Techniques

- `native_decide` for concrete numerical computations
- `split_ifs` for case analysis on indicator functions
- `Finset.sum_le_sum` for bounded sums
- `calc` for chain of inequalities

## Lean4 Formalization

### Structure

- `lakefile.toml` - Lake build configuration using Mathlib v4.29.0
- `lean-toolchain` - Lean 4 v4.29.0
- `ErdosProblem0040.lean` - Root import file
- `ErdosProblem0040/Basic.lean` - Main formalization

### No Shortcuts

The formalization contains zero instances of `sorry`, `admit`, or any other proof-skipping constructs. Every proof is complete and verified by the Lean kernel.

## How to Verify

```bash
cd packages/erdos_problems/solution_0040
lake build ErdosProblem0040.Basic
```

The output should show `Build completed successfully` with no errors.

## Mathematical Background

The Erdos-Turan conjecture on additive bases states that if A is an additive basis of natural numbers (i.e., every natural number is a sum of two elements of A), then the representation function r_A(n) = #{(a,b) : a,b∈A, a+b=n} must have bounded limsup.

Erdos Problem #40 is a strengthening of this: it asks for what density conditions guarantee that the representation function has unbounded limsup. The condition |A ∩ {1,...,N}| >> N^(1/2)/g(N) for g(N) → infinity would be sufficient to guarantee limsup r_A(n) = infinity.

This is related to the famous Sidon sets and additive combinatorics.
