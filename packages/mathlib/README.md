# @dozo/mathlib

A comprehensive TypeScript mathematics library inspired by [mathlib4](https://github.com/leanprover-community/mathlib4), providing formal mathematical structures, proofs, and algorithms.

## Overview

`@dozo/mathlib` implements a wide range of mathematical concepts from foundational logic to advanced topics like algebraic topology, category theory, and cryptographic primitives. Each module provides:

- **Type-safe structures** with TypeScript interfaces
- **Computable functions** for practical calculations
- **Theorem verification** through test suites
- **Integration with @dozo/core** for formal environment management

## Installation

```bash
npm install @dozo/mathlib
# or
yarn add @dozo/mathlib
# or
pnpm add @dozo/mathlib
```

## Quick Start

```typescript
import { 
  // Algebra
  Group, 
  createGroup,
  
  // Analysis
  integral,
  derivative,
  
  // Number Theory
  gcd, 
  lcm,
  isPrime,
  
  // Combinatorics
  choose,
  factorial,
  
  // Linear Algebra
  Matrix,
  matrixMultiply,
  eigenvalues
} from '@dozo/mathlib'

// Use the functions
console.log(gcd(48, 18)) // 6
console.log(choose(10, 3)) // 120
console.log(isPrime(17)) // true
```

## Module Structure

The library is organized into the following main modules:

### Core Mathematics

| Module | Description |
|--------|-------------|
| **Algebra** | Groups, rings, fields, modules, algebras, Galois theory, representation theory |
| **Analysis** | Calculus, measure theory, functional analysis, PDEs, complex analysis |
| **LinearAlgebra** | Matrices, vectors, eigenvalues, SVD, dual numbers, tensor decomposition |
| **NumberTheory** | Primes, Diophantine equations, modular arithmetic, elliptic curves |
| **Combinatorics** | Graph theory, matroids, probabilistic method, Ramsey theory |

### Advanced Topics

| Module | Description |
|--------|-------------|
| **Topology** | Homotopy, homology, cohomology, algebraic topology, knot theory |
| **Category** | Categories, functors, natural transformations, limits, adjunctions |
| **Geometry** | Algebraic geometry, differential geometry, convex geometry |
| **Measure** | Radon-Nikodym derivatives, Lebesgue integration, measure theory |
| **Order** | Lattices, partial orders, Boolean algebras, domain theory |

### Applied Mathematics

| Module | Description |
|--------|-------------|
| **Probability** | Distributions, Markov chains, stochastic calculus, Bayesian inference |
| **Statistics** | Multivariate statistics, PCA, ICA, hypothesis testing |
| **Information** | Coding theory, information theory, rate-distortion, error correction |
| **GameTheory** | Nash equilibrium, cooperative games, mechanism design, auction theory |
| **Cryptography** | Commitment schemes, zero-knowledge proofs, hash functions |

### Foundations

| Module | Description |
|--------|-------------|
| **Logic** | Propositional logic, first-order logic, modal logic, proof theory |
| **SetTheory** | ZFC axioms, cardinals, ordinals, large cardinals |
| **Computability** | Turing machines, recursive functions, complexity classes |
| **RingTheory** | Polynomial rings, ideals, quotient rings, localization |

## Documentation

Detailed documentation is available in the [`docs/`](./docs/) directory:

- [Algebra Module](./docs/algebra.md) - Groups, rings, fields, and more
- [Analysis Module](./docs/analysis.md) - Calculus, measure theory, functional analysis
- [Linear Algebra Module](./docs/linear-algebra.md) - Matrices, vectors, decompositions
- [Number Theory Module](./docs/number-theory.md) - Primes, factorization, modular arithmetic
- [Combinatorics Module](./docs/combinatorics.md) - Graphs, matroids, probabilistic method
- [Topology Module](./docs/topology.md) - Homotopy, homology, algebraic topology
- [Probability Module](./docs/probability.md) - Distributions, stochastic processes
- [Game Theory Module](./docs/game-theory.md) - Equilibrium, cooperative games, auctions
- [Cryptography Module](./docs/cryptography.md) - Commitment schemes, zero-knowledge

## Examples

See the [`examples/`](./examples/) directory for complete usage examples:

- [`basic-usage.ts`](./examples/basic-usage.ts) - Getting started with mathlib
- [`algebra-examples.ts`](./examples/algebra-examples.ts) - Group and ring operations
- [`analysis-examples.ts`](./examples/analysis-examples.ts) - Calculus and integration
- [`linear-algebra-examples.ts`](./examples/linear-algebra-examples.ts) - Matrix operations
- [`number-theory-examples.ts`](./examples/number-theory-examples.ts) - Prime factorization
- [`combinatorics-examples.ts`](./examples/combinatorics-examples.ts) - Graph algorithms
- [`probability-examples.ts`](./examples/probability-examples.ts) - Random distributions
- [`cryptography-examples.ts`](./examples/cryptography-examples.ts) - Commitment schemes

## API Reference

### Common Patterns

#### Environment Creation

Every module provides an environment creation function for formal reasoning:

```typescript
import { 
  createGroupEnv,
  createRingEnv,
  createFieldEnv 
} from '@dozo/mathlib'

const groupEnv = createGroupEnv()
console.log(groupEnv.has('Group')) // true
console.log(groupEnv.has('Associativity')) // true
```

#### Theorem Verification

Modules include theorem verification functions:

```typescript
import { runGroupTheorems } from '@dozo/mathlib'

const results = runGroupTheorems()
for (const { name, result } of results) {
  console.log(`${name}: ${result ? 'PASS' : 'FAIL'}`)
}
```

#### Type Definitions

All modules export TypeScript interfaces:

```typescript
import type { 
  Group<T>, 
  Ring<T>, 
  Field<T>,
  Vector,
  Matrix 
} from '@dozo/mathlib'
```

## Testing

Run the test suite:

```bash
npm test
# or with coverage
npm test -- --coverage
```

The test suite includes over 7,000 tests covering all modules.

## Contributing

Contributions are welcome! Please ensure:

1. All new functions have corresponding tests
2. Type definitions are complete and accurate
3. Theorem verification functions are included
4. Documentation is updated

## License

MIT License - see [LICENSE](../../LICENSE) for details.

## Acknowledgments

- Inspired by [mathlib4](https://github.com/leanprover-community/mathlib4) - The Lean mathematical library
- Built on [vitest](https://vitest.dev/) for testing
- Uses [TypeScript](https://www.typescriptlang.org/) for type safety
