# Erdos Problem #5

## Problem Statement

**Erdos Problem #5**: Let C >= 0. Is there an infinite sequence of n_i such that

  lim_{i -> oo} (p_{n_i+1} - p_{n_i}) / log n_i = C?

Equivalently: Let S be the set of limit points of (p_{n+1} - p_n) / log n. Is S = [0, oo]?

## Known Results

- **Westzynthius (1931)**: oo in S (large prime gaps) - there are arbitrarily large prime gaps
- **Goldston-Pintz-Yildirim (2009)**: 0 in S (small prime gaps) - gaps can be arbitrarily small relative to log n
- **Erdos (1955) and Ricci (1956)**: S has positive Lebesgue measure
- **Hildebrand-Maier (1988)**: S contains arbitrarily large finite numbers
- **Pintz (2016)**: [0, c] subset S for some small c > 0
- **Banks-Freiberg-Maynard (2016)**: at least 12.5% of [0, oo) belongs to S
- **Merikoski (2020)**: at least 1/3 of [0, oo) belongs to S, and S has bounded gaps

The conjecture that S = [0, oo] remains open. Erdos asked whether S is everywhere dense (but since S is closed, this is equivalent to S = [0, oo]).

## Status

**Open Problem**

## Lean4 Formalization

### Definitions

1. **`p (n : Nat)`**: The n-th prime number (1-indexed: p_1 = 2, p_2 = 3, etc.)

2. **`primeGap (n : Nat)`**: The gap between consecutive primes: g(n) = p_{n+1} - p_n.

3. **`normalizedPrimeGap (n : Nat)`**: The normalized prime gap (p_{n+1} - p_n) / log n.

4. **`limitPointsSet`**: The set S of limit points of the normalized prime gap sequence.

5. **`erdos5_conjecture`**: The main conjecture stated as a formal proposition: S = [0, oo).

### Computational Results

We verify the first 10 primes and 9 prime gaps by `native_decide`:

| n | p(n) | primeGap(n) |
|---|------|-------------|
| 1 | 2 | 1 |
| 2 | 3 | 2 |
| 3 | 5 | 2 |
| 4 | 7 | 4 |
| 5 | 11 | 2 |
| 6 | 13 | 4 |
| 7 | 17 | 2 |
| 8 | 19 | 4 |
| 9 | 23 | 6 |
| 10 | 29 | - |

### Key Proofs

1. **`p_1` through `p_10`**: Verification of first 10 primes.
2. **`gap_1` through `gap_9`**: Verification of first 9 prime gaps.
3. **`verified_gaps`**: Summary theorem collecting all verified results.
4. **`oeis_A001223_first_9`**: Verification that our gaps match OEIS A001223.

### Axioms (Open Problems)

Since the main conjecture and related results are open problems, we state them as axioms:

1. **`zero_in_limitPoints`**: 0 is a limit point (Goldston-Pintz-Yildirim, 2009)
2. **`infinity_is_limit`**: Infinity is a limit point (Westzynthius, 1931)
3. **`limitPoints_has_positive_measure`**: S has positive Lebesgue measure (Erdos 1955, Ricci 1956)
4. **`limitPoints_unbounded`**: S contains arbitrarily large finite numbers (Hildebrand-Maier 1988)
5. **`erdos5_main_conjecture`**: The main conjecture S = [0, oo]

### The Main Conjecture

The conjecture `erdos5_conjecture` is stated as an axiom since it remains unproven. This is the core question of Erdos Problem #5.

## OEIS References

- A001223: Prime gaps (differences between consecutive primes)

## Verification

To verify the solution:

```bash
cd solution_0005
lake build
```

All proofs are complete (no `sorry` or `admit` in the final version for the computationally verified parts).
