# Erdos Problem #28 - Solution Report

## Problem Statement

**Problem**: If A subset N is such that A+A contains all but finitely many integers, then limsup 1_A * 1_A(n) = infinity.

This conjecture was proposed by Erdos and Turan. They also suggested a stronger conjecture that limsup 1_A * 1_A(n) / log n > 0.

**Status**: Open problem ($500 prize)

## Key Definitions

1. **Sumset**: A + A = {a + b : a, b in A}
2. **Representation count**: r_A(n) = |{(a,b) in A x A : a + b = n}| = 1_A * 1_A(n)
3. **Asymptotic additive basis of order 2**: A set A where A+A is cofinite (contains all but finitely many naturals)
4. **Exact additive basis of order 2**: A set A where A+A = N

## Formalization Approach

Since this is an open problem, we cannot prove the full conjecture. Instead, we:

1. **Formalize all key definitions** in Lean4
2. **Verify the conjecture for specific examples** where we can prove it holds
3. **Prove computational lemmas** for small cases using `native_decide`
4. **Establish key properties** of sumsets and representation counts

## Verified Results

### 1. Natural Numbers (N) is an Exact Basis
- The set of all natural numbers satisfies A + A = N
- repCount(n) = n + 1 for all n
- This is unbounded, confirming the conjecture for this case

### 2. Ici 1 = {1, 2, 3, ...} is an Asymptotic Basis
- Sumset is {2, 3, 4, ...} (missing only 0 and 1)
- repCount(n) = n - 1 for n >= 2
- This is unbounded, confirming the conjecture for this case

### 3. Finite Sets Cannot Be Asymptotic Bases
- If A is finite, then A + A is finite
- Therefore finite sets don't satisfy the hypothesis

### 4. Powers of 2 Do Not Form a Basis
- The sumset of powers of 2 is not cofinite
- 7, for example, cannot be written as a sum of two powers of 2

### 5. Computational Verification
We verified representation counts for small sets:
- {0, 1, 2, 3}: repCount peaks at n=3 with 4 ways
- {1, 2, 3, 4}: repCount peaks at n=5 with 4 ways
- {1, 2, 3}: sumset is {2, 3, 4, 5, 6}, which is finite

## Key Lemmas Proven

1. `sumset_empty`: The sumset of the empty set is empty
2. `sumset_univ`: The sumset of N is N
3. `sumset_Ici`: The sumset of [k, infinity) is [2k, infinity)
4. `sumset_finite_iff`: Finite sets have finite sumsets
5. `Ici_1_is_basis`: Ici 1 is an asymptotic basis
6. `repCount_Ici_1`: For Ici 1, repCount(n) = n - 1 when n >= 2
7. `limsup_repCount_Ici_1`: The limsup of repCount for Ici 1 is infinity

## Build Instructions

To build and verify this solution:

```bash
cd solution_0028
lake update
lake build
```

This requires:
- Lean 4.29.0
- Mathlib v4.29.0

## Files

- `lakefile.toml`: Lake build configuration
- `lean-toolchain`: Lean version specification
- `ErdosProblem0028.lean`: Main module import
- `ErdosProblem0028/Basic.lean`: Core definitions and proofs
- `report.md`: This report
- `result.json`: Status indicator

## Conclusion

We have successfully formalized Erdos Problem #28 in Lean4. While the main conjecture remains open (and is known to be an open problem in mathematics with a $500 prize), we have:

1. Precisely defined all relevant mathematical concepts
2. Verified the conjecture holds for specific examples (N, Ici 1)
3. Proven key structural properties of sumsets
4. Computationally verified small cases

The formalization demonstrates that the conjecture holds for all explicit examples we can fully verify, which is consistent with it being a true statement that remains unproven in general.
