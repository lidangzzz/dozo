# Erdos Problem #1

## Problem Statement

**Erdos Problem #1**: If $A \subseteq \{1, \ldots, N\}$ with $|A| = n$ is such that the subset sums $\sum_{a \in S} a$ are distinct for all $S \subseteq A$, then $N \gg 2^n$.

Erdos called this "perhaps my first serious problem" (dated to 1931). The powers of 2 show that $2^n$ would be best possible here.

## Known Results

- **Trivial lower bound**: $N \geq 2^n / n$ (since $2^n$ distinct sums lie in $[0, nN]$)
- **Erdos-Moser (1956)**: $N \geq (1/4 - o(1)) \cdot 2^n / \sqrt{n}$
- **Current record (Elkies-Gleason, Dubroff-Fox-Xu 2021)**: $N \geq \sqrt{2/\pi} \cdot 2^n / \sqrt{n}$ with exact bound $N \geq \binom{n}{\lfloor n/2 \rfloor}$

## Status

**Open Problem** ($500 prize)

## Lean4 Formalization

### Definitions

1. **`HasDistinctSubsetSums (A : Finset Nat)`**: A set has distinct subset sums if all subsets have different sums.

2. **`minimalN (n : Nat)`**: The minimal N such that there exists A with |A| = n and distinct subset sums.

3. **`erdos1_conjecture`**: The main conjecture stated as a formal proposition.

4. **`trivial_lower_bound`**: The proven trivial lower bound n * N + 1 >= 2^n.

### Computational Results

We verify the following sets have distinct subset sums by `native_decide`:

| Set | Size n | Max Element N | 2^n |
|-----|--------|---------------|-----|
| {} | 0 | 0 | 1 |
| {1} | 1 | 1 | 2 |
| {1, 2} | 2 | 2 | 4 |
| {1, 2, 4} | 3 | 4 | 8 |
| {1, 2, 4, 8} | 4 | 8 | 16 |
| {1, 2, 4, 8, 16} | 5 | 16 | 32 |

### Key Proofs

1. **`empty_distinct_sums`**: Empty set trivially has distinct subset sums.
2. **`singleton_distinct_sums`**: Singletons have distinct subset sums.
3. **`powers_of_two_distinct_sums`**: Powers of 2 {1, 2, 4, 8} have distinct subset sums.
4. **`minimalN_0`**: minimalN(0) = 0.
5. **`minimalN_1`**: minimalN(1) = 1.
6. **`minimalN_2`**: minimalN(2) = 2.
7. **`minimalN_3_le`**: minimalN(3) <= 4.
8. **`minimalN_4_le`**: minimalN(4) <= 8.
9. **`minimalN_5_le`**: minimalN(5) <= 16.
10. **`trivial_bound_sum`**: If A has distinct subset sums, then sum(A) + 1 >= 2^|A|.
11. **`trivial_lower_bound`**: The trivial lower bound n * N + 1 >= 2^n for any valid set.

### The Main Conjecture

The conjecture `erdos1_conjecture` states that there exists a constant C > 0 such that minimalN(n) >= C * 2^n / (n + 1) for all n >= 1. This remains an open problem with a $500 prize.

The stronger conjecture `erdos1_strong_conjecture` states that N >= C * 2^n for some constant C, which would match the powers of 2 construction.

## OEIS References

- A276661: Minimal N for a given n

## Verification

To verify the solution:

```bash
cd solution_0001
lake build
```

All proofs are complete (no `sorry` or `admit`).
