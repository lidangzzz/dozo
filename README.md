# Dozo

A theorem prover implemented in TypeScript, inspired by [Lean 4](https://lean-lang.org/).

## Overview

Dozo is a dependently typed theorem prover built with the following architecture:

- **Core Kernel** (`@dozo/core`): The trusted kernel implementing Calculus of Constructions
- **Parser** (`@dozo/parser`): Lexer, parser, and pretty printer
- **Elaborator** (`@dozo/elaborator`): Metavariables and unification
- **Tactics** (`@dozo/tactics`): Interactive proof engine
- **SDK** (`@dozo/sdk`): High-level API for users

## Features

- Dependent types with de Bruijn indices
- Type checking for Calculus of Constructions
- Built-in tactics: `intro`, `apply`, `exact`, `rfl`
- Standard prelude with `Nat`, `Eq`, `And`, `Or`, `Not`
- Parser and pretty printer

## Installation

```bash
# Clone the repository
git clone https://github.com/your-org/dozo.git
cd dozo

# Install dependencies
pnpm install

# Build all packages
pnpm build

# Run tests
pnpm test
```

## Quick Start

```typescript
import { eSort, ePi, eLam, eVar, lvlZero } from '@dozo/core'
import { Theorem, prelude } from '@dozo/sdk'

// Prove: forall A : Prop, A -> A
const statement = ePi(
  eSort(lvlZero),           // A : Prop
  ePi(eVar(0), eVar(1))    // A -> A
)

const proof = eLam(
  eSort(lvlZero),
  eLam(eVar(0), eVar(0))
)

const theorem = Theorem.check(statement, proof, prelude)
console.log(theorem instanceof Theorem ? 'Proved!' : 'Failed')
```

## Using Tactics

```typescript
import { goalEmpty, intro, exact } from '@dozo/tactics'
import { MetavarContext } from '@dozo/elaborator'

const metas = new MetavarContext()

// Goal: forall A : Prop, A -> A
const g = goalEmpty(ePi(eSort(lvlZero), ePi(eVar(0), eVar(1))))

// Apply tactics
const r1 = intro(g, prelude, metas)      // introduce A
const r2 = intro(r1.goals[0], prelude, metas) // introduce a
const r3 = exact(eVar(0))(r2.goals[0], prelude, metas) // goal solved!
```

## Project Structure

```
dozo/
├── packages/
│   ├── core/         # Kernel (syntax, substitution, reduction, type checking)
│   ├── parser/       # Lexer, parser, pretty printer
│   ├── elaborator/   # Metavariables, unification
│   ├── tactics/      # Goal management, built-in tactics
│   └── sdk/          # Public API, Theorem type, Prelude
├── docs/             # Documentation
├── examples/         # Example proofs
└── test/             # Test suite
```

## Documentation

- [Getting Started](./docs/getting-started.md)
- [Type Theory Guide](./docs/type-theory.md)
- [API Reference](./docs/api/core.md)

## Examples

- [Basic Proofs](./examples/basic.ts)
- [Propositional Logic](./examples/propositional.ts)
- [Peano Arithmetic](./examples/peano.ts)

## Development

```bash
# Build all packages
pnpm build

# Run tests
pnpm test

# Run tests in watch mode
pnpm test:watch

# Run examples
pnpm example
```

## Architecture

### Core Kernel

The kernel implements a dependently typed lambda calculus with:

- De Bruijn indices for variable binding
- Pi types (dependent functions)
- Universe hierarchy (Prop, Type, ...)
- β-reduction and conversion checking

### LCF-Style Design

Following the LCF architecture (used by HOL, Coq, Lean):

- Small, trusted kernel
- Opaque `Theorem` type - can only be created by the kernel
- All proof-checking happens in the kernel

## Roadmap

- [x] Core type checker
- [x] Parser and pretty printer
- [x] Basic tactics
- [ ] Inductive types
- [ ] Universe polymorphism
- [ ] More tactics (simp, rewrite, etc.)
- [ ] Proof state serialization
- [ ] VSCode extension

## Contributing

Contributions are welcome! Please open an issue or PR.

## License

MIT
