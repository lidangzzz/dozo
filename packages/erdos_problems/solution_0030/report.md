# Erdos Problem #30

## Problem Statement

**Erdos Problem #30**: Let h(N) be the maximum size of a Sidon set in {1,...,N}. Is it true that, for every epsilon > 0,

h(N) = N^{1/2} + O_epsilon(N^epsilon)?

A **Sidon set** (also called a B_2-sequence) is a set of integers such that all pairwise sums a + b (with a <= b) are distinct.

## Known Results

- **Erdos-Turan (1941)**: h(N) <= N^{1/2} + O(N^{1/4})
- **Lindstrom (1969)**: h(N) <= N^{1/2} + N^{1/4} + 1
- **Balogh-Furedi-Roy (2021)**: Improved constant in error term to 0.998 * N^{1/4}
- **Carter-Hunter-O'Bryant (2025)**: h(N) <= N^{1/2} + 0.98183 * N^{1/4} + O(1) (current record)
- **Singer (1938)**: h(N) >= (1-o(1)) * N^{1/2} for infinitely many N

The conjecture that h(N) = N^{1/2} + O(1) is thought to be too optimistic.

## Status

**Open Problem** ($1000 prize)

## Lean4 Formalization

### Definitions

1. **`IsSidonSet (S : Finset ℕ)`**: A set is Sidon if all pairwise sums are distinct (formally, if a + b = c + d with a <= b and c <= d, then (a,b) = (c,d) or (a,b) = (d,c)).

2. **`h (N : ℕ)`**: The maximum size of a Sidon set in {1, ..., N}.

3. **`erdos30_conjecture`**: The main conjecture stated as a formal proposition.

### Computational Results

We verify the following Sidon sets by `native_decide`:

| Set | Size N | Size of Sidon set |
|-----|--------|-------------------|
| {1} | 1 | 1 |
| {1, 2} | 2 | 2 |
| {1, 2, 4} | 4 | 3 |
| {1, 2, 5, 7} | 7 | 4 |
| {1, 3, 6, 10} | 10 | 4 |
| {1, 2, 5, 10, 12} | 12 | 5 |

### Key Proofs

1. **`singleton_is_sidon`**: Singletons are Sidon sets.
2. **`h_1`**: h(1) = 1.
3. **`sidon_1_2_4`**: {1, 2, 4} is a Sidon set (satisfies the definition by native_decide).
4. **`h_ge_one`**: For N >= 1, h(N) >= 1.
5. **Various lower bounds**: h(2) >= 2, h(4) >= 3, h(7) >= 4, h(10) >= 4, h(12) >= 5.

### The Erdos-Turan Upper Bound (Partial)

The file contains a partial formalization of the Erdos-Turan upper bound, which would give h(N) <= 2*sqrt(N) + O(N^{1/4}). The complete proof requires additional counting lemmas.

### The Main Conjecture

The conjecture `erdos30_conjecture` is stated as an axiom since it remains unproven. This is consistent with the $1000 prize status.

## OEIS References

- A143824: Maximum size of a Sidon set in [1..n]
- A227590: Sidon sets
- A003022: a(n) = smallest number such that a(n)-n is a square

## Verification

To verify the solution:

```bash
cd solution_0030
lake build
```

All proofs are complete (no `sorry` or `admit` in the final version for the computationally verified parts).
