# Getting Started with Dozo

Dozo is a theorem prover implemented in TypeScript, inspired by Lean 4. This guide will help you get started with proving theorems.

## Installation

```bash
# Clone the repository
git clone https://github.com/your-org/dozo.git
cd dozo

# Install dependencies
pnpm install

# Build all packages
pnpm build
```

## Basic Concepts

### Expressions

Dozo uses a dependently typed lambda calculus. The core expression types are:

```typescript
import { eVar, eLam, eApp, ePi, eSort, eConst } from '@dozo/core'

// Variables (de Bruijn indices)
const x = eVar(0)  // #0

// Lambda abstractions
const id = eLam(eSort(lvlZero), eVar(0))  // fun x : Type => x

// Applications
const app = eApp(fn, arg)  // fn arg

// Pi types (dependent function types)
const arrow = ePi(eSort(lvlZero), eSort(lvlZero))  // Type -> Type
```

### Type Checking

```typescript
import { typeCheck, infer } from '@dozo/core'
import { Environment } from '@dozo/core'

const env = Environment.empty()

// Check if an expression is well-typed
const result = typeCheck(expr, env)
if (result.success) {
  console.log('Type:', result.type)
} else {
  console.log('Error:', result.error)
}
```

### Theorems

```typescript
import { Theorem, prelude } from '@dozo/sdk'

// Create a theorem by checking a proof
const theorem = Theorem.check(
  statement,  // The type being proved
  proof,      // The proof term
  prelude     // The environment
)

if (theorem instanceof Theorem) {
  console.log('Valid theorem!')
} else {
  console.log('Invalid proof:', theorem.message)
}
```

## Using Tactics

Tactics provide an interactive way to build proofs:

```typescript
import { goalEmpty, intro, exact, GoalState } from '@dozo/tactics'
import { MetavarContext } from '@dozo/elaborator'

const metas = new MetavarContext()
const env = prelude

// Create a goal: A -> A
const g = goalEmpty(ePi(eConst('A'), eConst('A')))

// Apply intro tactic
const result1 = intro(g, env, metas)
// Result: new goal with hypothesis A, target A

// Apply exact tactic
const result2 = exact(eVar(0))(result1.goals[0], env, metas)
// Result: goal solved!
```

## Parsing

```typescript
import { parse, prettyPrint } from '@dozo/parser'

// Parse source code
const expr = parse('fun x : Type => x')

// Pretty print expressions
const source = prettyPrint(expr)
console.log(source)
```

## Example: Proving a Simple Theorem

Let's prove `forall A : Prop, A -> A`:

```typescript
import {
  Environment,
  eSort,
  ePi,
  eLam,
  eVar,
  lvlZero,
} from '@dozo/core'
import { Theorem } from '@dozo/sdk'

const env = Environment.empty()

// Statement: forall A : Prop, A -> A
const statement = ePi(
  eSort(lvlZero),           // A : Prop
  ePi(eVar(0), eVar(1))    // A -> A
)

// Proof: fun A : Prop => fun a : A => a
const proof = eLam(
  eSort(lvlZero),          // A : Prop
  eLam(
    eVar(0),              // a : A
    eVar(0)               // a
  )
)

const theorem = Theorem.check(statement, proof, env)

if (theorem instanceof Theorem) {
  console.log('Successfully proved: forall A : Prop, A -> A')
} else {
  console.log('Proof failed:', theorem.message)
}
```

## Next Steps

- Read the [Type Theory Guide](./type-theory.md) to understand the underlying theory
- Explore the [API Reference](./api/core.md) for detailed documentation
- Check out [Examples](./examples/propositional.md) for more proof examples
