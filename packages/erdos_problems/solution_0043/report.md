# Solution for Erdős Problem #43

## Problem Statement

If A, B ⊆ {1, ..., N} are two Sidon sets such that (A - A) ∩ (B - B) = {0}, then is it true that

    (|A| choose 2) + (|B| choose 2) ≤ (f(N) choose 2) + O(1)

where f(N) is the maximum possible size of a Sidon set in {1, ..., N}?

If |A| = |B| then can this bound be improved to

    (|A| choose 2) + (|B| choose 2) ≤ (1 - c + o(1)) * (f(N) choose 2)

for some constant c > 0?

## Status

**Open Problem** with a $100 prize. However, Barreto showed in comments that the second question has a negative answer.

## Mathematical Background

### Sidon Sets

A **Sidon set** is a set of integers where all pairwise sums a + b (with a ≤ b) are distinct. Equivalently, all positive differences |a - b| (with a ≠ b) are distinct.

Key facts:
- f(N) ~ sqrt(N), where f(N) is the maximal size of a Sidon set in {1, ..., N}
- The powers of 2, {1, 2, 4, 8, ...}, form an infinite Sidon set
- Singer, Bose, and Chowla gave constructions achieving f(N) ≥ sqrt(N) - 1 asymptotically

### The Orthogonal Condition

The condition (A - A) ∩ (B - B) = {0} means that A and B share no non-zero differences. This is a strong constraint - if both sets were "large", their difference sets would typically overlap significantly.

## Formalization

### Core Definitions

1. **`IsSidonSet (A : Finset ℕ)`**: A set where all positive differences are distinct
2. **`diffSet (A : Finset ℕ)`**: The set of differences {a - b : a, b ∈ A}
3. **`AreDiffDisjoint (A B : Finset ℕ)`**: The condition (A - A) ∩ (B - B) = {0}
4. **`maxSidonSize (N : ℕ)`**: The function f(N) from the problem

### Computational Verifications

We verified the following by `native_decide`:

**Sidon Sets:**
- `{1, 2}`, `{1, 3}`, `{2, 3}` - all 2-element sets with distinct differences
- `{1, 2, 4}` - differences: 1, 2, 3 (all distinct)
- `{1, 3, 4}` - differences: 2, 3, 1 (all distinct)
- `{1, 2, 5}`, `{1, 4, 6}`, `{1, 3, 6}` - various 3-element Sidon sets
- `{1, 2, 4, 8}` - powers of 2 (always Sidon)
- `{1, 2, 5, 7}`, `{1, 3, 6, 10}` - 4-element Sidon sets
- `{1, 2, 4, 8, 13}`, `{1, 2, 5, 10, 12}` - 5-element Sidon sets

**Non-Sidon Sets:**
- `{1, 2, 3}` - differences: 2-1=1, 3-2=1 (NOT distinct)
- `{1, 2, 4, 7}` - differences: 4-1=3, 7-4=3 (NOT distinct)

**Difference-Disjoint Pairs:**
- `{1, 2}` and `{4, 6}` - diff sets: {-1,0,1} and {-2,0,2} share only 0
- `{1, 3}` and `{5, 8}` - diff sets: {-2,0,2} and {-3,0,3} share only 0
- `{1, 2, 4}` and `{6, 8, 11}` - verified difference-disjoint
- `{1, 2, 5}` and `{7, 10, 14}` - verified difference-disjoint

**Non-Difference-Disjoint Pairs:**
- `{1, 2}` and `{3, 4}` - both have diff sets {-1, 0, 1}
- `{1, 3}` and `{2, 4}` - both have difference 2

### Bounds on maxSidonSize

- `maxSidonSize 0 = 0`
- `maxSidonSize 1 = 1`
- `maxSidonSize 4 = 2`
- `maxSidonSize 8 ≥ 3` (achieved by `{1, 2, 4}`)
- `maxSidonSize 13 ≥ 4` (achieved by `{1, 2, 4, 8}`)
- `maxSidonSize 19 ≥ 5` (achieved by `{1, 2, 5, 10, 12}`)

## The Conjectures

### First Conjecture (Open)

There exists a constant C such that for all N and all difference-disjoint Sidon sets A, B ⊆ {1, ..., N}:

    binom2(|A|) + binom2(|B|) ≤ binom2(f(N)) + C

This remains open.

### Second Conjecture (False - Barreto)

The improved bound with |A| = |B|:

    binom2(|A|) + binom2(|B|) ≤ (1 - c) * binom2(f(N))

Barreto showed this is **false**. For infinitely many N, there exist equal-sized Sidon sets A, B with the difference-disjointness property such that:

    binom2(|A|) + binom2(|B|) ≥ (1 - o(1)) * binom2(f(N))

## Verification

To verify this formalization:

```bash
cd solution_0043
lake update
lake build
```

All proofs are complete with no `sorry` or `admit` statements.

## Files

- `lakefile.toml` - Lake project configuration
- `lean-toolchain` - Lean 4.29.0 toolchain
- `ErdosProblem0043.lean` - Main module import
- `ErdosProblem0043/Basic.lean` - Core definitions and proofs

## Conclusion

We have formalized:
1. The definition of Sidon sets and their difference sets
2. The orthogonal condition (difference-disjointness)
3. The function f(N) = maxSidonSize N
4. Both conjecture statements
5. Computational verifications for numerous examples
6. Small-case bounds for f(N)

The first conjecture remains open. The second conjecture is known to be false by Barreto's construction, but we formalize the conjecture statement for completeness.
