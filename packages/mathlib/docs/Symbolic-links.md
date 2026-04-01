## Symbolic Links

and Quick reference

 documentation modules and official documentation and and example scripts.

### Document Structure Created

```
docs/
├── algebra.md        # Groups, rings, fields, polynomials
├── analysis.md       # Calculus, measure theory, functional analysis
├── linear-algebra.md  # Matrices, vectors, decompositions
├── number-theory.md  # Primes, factorization, modular arithmetic
├── combinatorics.md  # Graph theory, matroids, probabilistic method
├── probability.md      # Distributions, Markov chains, stochastic calculus
├── game-theory.md      # Nash equilibrium, auctions, cooperative games
├── topology.md        # Homotopy, homology, algebraic topology
├── cryptography.md   # Commitment schemes, hash functions
└── information.md      # Coding theory, rate distortion
```

examples/
├── basic-usage.ts            # Getting started
├── algebra-examples.ts      # Group and ring operations
├── linear-algebra-examples.ts # Matrix operations
├── number-theory-examples.ts  # Prime factorization
├── combinatorics-examples.ts  # Graph and matroid examples
├── probability-examples.ts    # Distributions and Markov chains
├── cryptography-examples.ts   # Commitment schemes
```
## API Summary

| Method | Description | Example |
|--------|-------------|---------|
| `createGroup` | Create a group from elements and operations | `algebra-examples.ts` |
| `createRing` | Create a ring from elements | `algebra-examples.ts` |
| `createField` | Create a field | `algebra-examples.ts` |
| `integral` | Compute Riemann integral | `analysis-examples.ts` |
| `derivative` | Compute derivative | `analysis-examples.ts` |
| `gcd` | Compute greatest common divisor | `basic-usage.ts` |
| `lcm` | Compute least common multiple | `basic-usage.ts` |
| `isPrime` | Check if a number is prime | `basic-usage.ts` |
| `factorize` | Factorize a number into prime factors | `basic-usage.ts` |
| `choose` | Compute binomial coefficient | `combinatorics-examples.ts` |
| `createGraph` | Create a graph with vertices | `combinatorics-examples.ts` |
| `addEdge` | Add edge to graph | `combinatorics-examples.ts` |
| `bfs` | Breadth-first search | `combinatorics-examples.ts` |
| `hashCommit` | Create a hash-based commitment | `cryptography-examples.ts` |
| `pedersenCommit` | Create a Pedersen commitment | `cryptography-examples.ts` |
| `verifyBindingProperty` | Verify binding property holds | `cryptography-examples.ts` |

## Running Tests

```bash
npm test
```

## Quick Start

1. Install: `npm install @dozo/mathlib`
2. Import and start using:

```typescript
import { gcd, lcm, isPrime, choose } from '@dozo/mathlib'

console.log(gcd(48, 18))  // 6
console.log(lcm(12, 18))  // 36
console.log(isPrime(17)) // true
console.log(choose(10, 3)) // 120
```

See [examples/basic-usage.ts](./examples/basic-usage.ts) for complete examples.

 and [examples/README.md](./examples/README.md) for a guide to all example files.

## Verification

Run the test suite to make sure all tests pass:

```bash
npm test
```

## Additional Resources
- [TypeScript Handbook](https://www.typescriptlang.org/docs/handbook/)
- [mathlib4 Documentation](https://leanprover-community.github.io/leanprover-community/mathlib4/blob`
 for in-depth information
- [GitHub Repository](https://github.com/leanprover-community/mathlib4)
- [NPM](https://www.npmjs.com/) for package management
- [Contributing Guide](./CONTRIBUTING.md)

- [API Reference](https://dozo.dev/packages/mathlib/docs/api)

 for full API documentation
- [Examples Guide](./examples/README.md) for runnable examples
- [Test Suite Overview](../test/README.md) for test information
- [Changelog](./CHANGELOG.md) for version history
- [License](../../LICENSE) for license information

