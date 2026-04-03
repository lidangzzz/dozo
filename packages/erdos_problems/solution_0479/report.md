# Erdos Problem 479 - Formalization Report

## Problem Statement
**Erdos Problem #479**: Is it true that, for all k != 1, there are infinitely many n such that 2^n ≡ k (mod n)?

## Mathematical Analysis

The problem asks whether for every integer k != 1, there exist infinitely many positive integers n satisfying the congruence 2^n ≡ k (mod n), i.e., n divides (2^n - k).

### Key Number-Theoretic Results Used

1. **Fermat's Little Theorem**: For any prime p and integer a, a^p ≡ a (mod p). This is a consequence of the fact that in the finite field Z/pZ, every element satisfies x^p = x.

2. **Euclid's Theorem on Primes**: There are infinitely many prime numbers.

3. **Divisibility of powers**: For m >= 1, 2^m divides 2^(2^m), since 2^(2^m) = 2^(m + (2^m - m)) = 2^m * 2^(2^m - m).

## Formalized Results

### Theorem 1: k = 0 case (infinite_k_zero)
**Statement**: The set {n : N | 2^n % n = 0} is infinite.

**Proof sketch**:
- For each m >= 1, let n = 2^m. Then 2^n = 2^(2^m) is divisible by 2^m = n, so 2^n ≡ 0 (mod n).
- The map m -> 2^(m+1) is injective (proven using `two_pow_injective` and cancellation).
- Since the map is injective, its range is infinite, and it is contained in the target set.

Key lemmas:
- `le_two_pow_self`: For m >= 1, m <= 2^m (by strong induction)
- `two_pow_self_dvd`: For m >= 1, 2^m | 2^(2^m)
- `two_pow_injective`: m -> 2^m is injective

### Theorem 2: k = 2 case (infinite_k_two)
**Statement**: The set {n : N | 2^n % n = 2 % n} is infinite.

**Proof sketch**:
- By Fermat's Little Theorem, for every prime p, 2^p ≡ 2 (mod p).
- The set of primes is infinite (by Euclid's theorem, as formalized in `Nat.infinite_setOf_prime`).
- Since every prime is in the target set, the target set is infinite.

Key lemmas:
- `fermat_two_prime`: For prime p, 2^p ≡ 2 (mod p), proved via `ZMod.pow_card` and conversion from ZMod to Nat modular arithmetic.

## Technical Approach

The formalization uses Lean4 with Mathlib v4.29.0. Key technical decisions:

1. **ZMod for Fermat's Little Theorem**: We use `ZMod.pow_card` which states that for a prime p, every element x of ZMod p satisfies x^p = x. Converting this to a statement about natural number modular arithmetic required careful handling of the `Nat.cast` vs `OfNat.ofNat` distinction in Lean4.

2. **Strong induction for inequality**: The lemma `le_two_pow_self` (m <= 2^m for m >= 1) is proved by strong induction with case analysis, since standard induction caused termination issues.

3. **Infinite sets via injective maps**: Both infinitude proofs use `Set.infinite_range_of_injective` and `Set.Infinite.mono` to show that infinite subsets exist.

## Build Status
- **Status**: Success (no errors, no warnings, no `sorry`)
- **Lean version**: v4.29.0
- **Mathlib version**: v4.29.0
