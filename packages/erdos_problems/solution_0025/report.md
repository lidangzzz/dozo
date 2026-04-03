# Erdős Problem #25 - Formalization Report

## Problem Statement

Let $1 \leq n_1 < n_2 < \cdots$ be an arbitrary sequence of integers, each with an associated residue class $a_i \pmod{n_i}$. Let $A$ be the set of integers $n$ such that for every $i$ either $n < n_i$ or $n \not\equiv a_i \pmod{n_i}$. Must the logarithmic density of $A$ exist?

This is an open problem in number theory concerning the existence of logarithmic density for sets defined by avoiding sequences of residue classes.

## Status

**Open Problem** - The question remains unresolved.

## Formalization Approach

Since this is an open problem, we formalize:

1. **Core Definitions**:
   - `ModResPair`: A modulus-residue pair representing a constraint of the form $n \equiv a \pmod{m}$
   - `avoidsResPair`: An integer avoids a single constraint if $n < m$ or $n \not\equiv a \pmod{m}$
   - `avoidsAll`: An integer avoids all constraints from a sequence
   - `setA`: The set of integers avoiding all constraints
   - `logDensitySum`: The partial sum for logarithmic density calculation
   - `logDensityRatio`: The ratio that should converge to the logarithmic density
   - `HasLogDensity`: Predicate for having a logarithmic density

2. **Main Question Formalization**:
   - `erdos25_question`: The formal statement of the open problem

3. **Example Sequences**:
   - `singleMod2Seq`: A sequence with only constraint "n ≡ 0 mod 2"
   - `multiConstraintSeq`: A sequence with constraints "n ≡ 0 mod 2" and "n ≡ 1 mod 3"
   - `zeroResidueSeq`: A sequence of constraints all with residue 0

4. **Verified Theorems**:
   - `one_always_in_setA`: The integer 1 is always in set A
   - `zero_not_in_A_with_res0`: 0 is not in A when first constraint has residue 0
   - `mem_setA_singleMod2_iff`: Characterization of set A for the single mod-2 sequence
   - Various computational lemmas verifying membership for small integers

## Computational Results

For the single mod-2 constraint sequence (avoiding "n ≡ 0 mod 2"):
- Set A = {1} ∪ {odd integers ≥ 3}
- This set has logarithmic density 1/2 (half of all integers are odd)
- The code verifies membership for integers 0-10

## Files

- `lakefile.toml`: Lake build configuration (Mathlib v4.29.0)
- `lean-toolchain`: Lean 4.29.0
- `ErdosProblem0025.lean`: Main module import
- `ErdosProblem0025/Basic.lean`: Core definitions and theorems

## Verification

Build with:
```bash
cd solution_0025
lake build
```

## Notes

- The main conjecture `erdos25_conjecture` is stated as an axiom since the problem is open
- All computational lemmas use `native_decide` for verification
- The formalization follows the structure of existing Erdős problem solutions
