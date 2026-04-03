# Erdos Problem #288

## Problem Statement

**Erdos Problem #288**: Is it true that there are only finitely many pairs of intervals I_1, I_2 such that sum_{n1 in I_1} 1/n_1 + sum_{n2 in I_2} 1/n_2 is a natural number?

Here an "interval" I = {a, a+1, ..., b} is a set of consecutive positive integers with a <= b.

## Computational Results

Computational search up to bound 100 finds exactly 7 unique ordered pairs (with the symmetry-breaking convention a1 <= a2):

1. [1,1] + [1,1] = 2  (i.e., 1/1 + 1/1 = 2)
2. [1,2] + [1,2] = 3  (i.e., 3/2 + 3/2 = 3)
3. [1,2] + [2,2] = 2  (i.e., 3/2 + 1/2 = 2)
4. [1,3] + [6,6] = 2  (i.e., 11/6 + 1/6 = 2)
5. [2,2] + [2,2] = 1  (i.e., 1/2 + 1/2 = 1)
6. [2,3] + [6,6] = 1  (i.e., 5/6 + 1/6 = 1)
7. [3,6] + [20,20] = 1 (i.e., 19/20 + 1/20 = 1)

## Approach

### Computational Enumeration
- For intervals [a,b], the sum of reciprocals is H_b - H_{a-1} where H_n is the n-th harmonic number
- For a pair of intervals to give an integer, (H_{b1} - H_{a1-1}) + (H_{b2} - H_{a2-1}) must be a natural number
- Used Python with exact rational arithmetic (fractions.Fraction) to enumerate all solutions for bounds up to 100
- Confirmed exactly 7 unique solutions exist within this range

### Lean4 Formalization
- Defined `intervalRecipSum a b` using `Finset.range` for computational evaluation
- Used `native_decide` to verify all 7 solutions at compile time
- Defined `IsValidIntervalPair` as the predicate for valid interval pairs
- Verified all 7 known solutions satisfy the validity predicate
- Proved positivity of interval reciprocal sums
- Stated the Erdos conjecture as an axiom (`erdos_288_finite`)
- Proved existence of at least 7 distinct valid pairs using a Finset

### Key Insights
- Most solutions involve simple intervals (singletons or short ranges)
- The most exotic solution [3,6] + [20,20] involves the identity 19/20 + 1/20 = 1
- The search up to bound 100 found no solutions beyond these 7, strongly suggesting the conjecture is true
