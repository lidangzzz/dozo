# Erdos Problem 0046 Solution Report

## Problem Statement

Erdos Problem #46 asks: **Does every finite colouring of the integers have a monochromatic solution to $1 = \sum \frac{1}{n_i}$ with $2 \leq n_1 < \cdots < n_k$?**

## Status: SOLVED (Croot, 2003)

This problem was answered affirmatively by Ernest S. Croot III in 2003 in his paper "On a coloring conjecture about unit fractions" published in Annals of Mathematics.

## The Result

**Croot's Theorem**: Every finite coloring of the positive integers has infinitely many disjoint monochromatic solutions to the unit fraction equation $1 = \sum_{i=1}^{k} \frac{1}{n_i}$ with $n_i \geq 2$ and all $n_i$ distinct.

## Approach to Formalization

Since Croot's proof is a deep combinatorial number theory result, we formalize:

1. **Definitions**: Egyptian fraction representations of 1
2. **Coloring concepts**: Finite colorings and monochromatic sets
3. **Computational verification**: Concrete Egyptian fraction decompositions
4. **Theorem statement**: The formal statement of Croot's theorem

### Key Egyptian Fraction Representations

We verified several classic decompositions:

- $1 = \frac{1}{2} + \frac{1}{3} + \frac{1}{6}$
- $1 = \frac{1}{2} + \frac{1}{4} + \frac{1}{6} + \frac{1}{12}$
- $1 = \frac{1}{2} + \frac{1}{3} + \frac{1}{7} + \frac{1}{42}$
- $1 = \frac{1}{2} + \frac{1}{3} + \frac{1}{8} + \frac{1}{24}$
- $1 = \frac{1}{2} + \frac{1}{3} + \frac{1}{9} + \frac{1}{18}$
- $1 = \frac{1}{2} + \frac{1}{3} + \frac{1}{10} + \frac{1}{15}$
- $1 = \frac{1}{2} + \frac{1}{4} + \frac{1}{5} + \frac{1}{20}$
- $1 = \frac{1}{3} + \frac{1}{4} + \frac{1}{5} + \frac{1}{6} + \frac{1}{20}$

### The Splitting Method

The splitting method is key to generating infinite families of solutions:

$$\frac{1}{n} = \frac{1}{n+1} + \frac{1}{n(n+1)}$$

Starting from $1 = \frac{1}{2} + \frac{1}{3} + \frac{1}{6}$ and applying splitting repeatedly generates infinitely many distinct Egyptian fraction representations.

## Lean Formalization

The Lean4 formalization includes:

1. `IsEgyptianFractionOne`: Definition of valid Egyptian fraction representations
2. `IsKColoring`: Definition of finite colorings
3. `IsMonochromatic`: Definition of monochromatic sets
4. Multiple verified concrete decompositions
5. Statement of Croot's theorem (as a `sorry` for the deep proof)

## Verification

Run `lake build` in the solution directory to verify the Lean code compiles successfully.

## References

- Croot, III, Ernest S., "On a coloring conjecture about unit fractions". Ann. of Math. (2) (2003), 545-556.
- Erdos, P. and Graham, R., "Old and new problems and results in combinatorial number theory". Monographies de L'Enseignement Mathematique (1980).
