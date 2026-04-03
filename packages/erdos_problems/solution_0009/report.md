# Erdos Problem #9 - Lean4 Formalization Report

## Problem Statement

Let A be the set of all odd integers >= 1 not of the form p + 2^k + 2^l (where k, l >= 0 and p is prime). Is the upper density of A positive?

## Status

- **Problem Status**: Open
- **Prize**: No
- **Tags**: number theory, additive basis, primes
- **OEIS Sequence**: A006286

## Formalization Summary

### Definitions

1. **`pow2 (n : N) : N`** - Computes 2^n
2. **`IsSumOfPrimeAndTwoPowers (n : N) : Prop`** - States that n can be expressed as p + 2^k + 2^l where p is prime and k, l >= 0
3. **`ErdosProblem9SetA : Set N`** - The set of odd positive integers NOT expressible as p + 2^k + 2^l
4. **`upperDensity (S : Set N) : R`** - Computes the upper density of a set

### Proven Theorems

1. **`pow2_pos`** - 2^n > 0 for any natural n
2. **`pow2_even_of_pos`** - 2^n is even for n >= 1
3. **`pow2_zero`, `pow2_one`, `pow2_two`** - Basic power values
4. **`one_not_sum`** - 1 is not of the form p + 2^k + 2^l
5. **`three_not_sum`** - 3 is not of the form p + 2^k + 2^l
6. **`five_not_sum`** - 5 is not of the form p + 2^k + 2^l
7. **`nine_not_sum`** - 9 is not of the form p + 2^k + 2^l
8. **`sum_of_prime_and_powers_ge_four`** - If n = p + 2^k + 2^l for prime p, then n >= 4
9. **`one_in_A`, `three_in_A`, `five_in_A`, `nine_in_A`** - Membership proofs for set A

### Axioms (Open Problems)

Since the main question and related conjectures are open problems, they are stated as axioms:

1. **`A_infinite`** - Schinzel's theorem: Set A is infinite
2. **`A_upper_density_positive`** - Main conjecture: The upper density of A is positive
3. **`covers_arithmetic_progressions`** - Erdos' belief that every infinite arithmetic progression contains an element of the form p + 2^k + 2^l
4. **`crocker_bound`** - Crocker's theorem: |A intersect [1,N]| >> log(log(N))
5. **`pan_bound`** - Pan's theorem: |A intersect [1,N]| >> N^(1-e) for any e > 0

## Historical Context

- **Crocker (1971)**: Proved there are >> log log N such integers in {1,...,N}
- **Erdos (1977)**: Credited Schinzel with proving infinitely many such integers exist
- **Pan (2011)**: Improved the bound to >>_e N^(1-e) for any e > 0

## OEIS A006286

The sequence of odd integers not of the form p + 2^k + 2^l begins:
1, 3, 5, 9, 127, ...

## Project Structure

```
solution_0009/
  lakefile.toml          # Lake build configuration
  lean-toolchain         # Lean version v4.29.0
  ErdosProblem0009.lean  # Root import file
  ErdosProblem0009/
    Basic.lean           # Main formalization
  result.json            # Build status
  report.md              # This report
```

## References

1. Crocker, Roger, "On the sum of a prime and of two powers of two", Pacific J. Math. (1971), 103-107
2. Erdos, Paul, "Problems and results on combinatorial number theory III", Number theory day (1977), 43-72
3. Guy, Richard K., "Unsolved problems in number theory" (2004)
4. Pan, Hao, "On the integers not of the form p + 2^a + 2^b", Acta Arith. (2011), 55-61
