# SDK API Reference

The `@dozo/sdk` package provides the high-level API for using Dozo.

## Installation

```bash
pnpm add @dozo/sdk
```

## Theorem

```typescript
import { Theorem } from '@dozo/sdk'

// Check a proof and create a theorem
const theorem = Theorem.check(statement, proof, env)

if (theorem instanceof Theorem) {
  console.log('Valid theorem!')

  // Add to environment
  theorem.addTo(env, 'myTheorem')
} else {
  console.log('Invalid:', theorem.message)
}
```

## Axiom

```typescript
import { Axiom } from '@dozo/sdk'

// Declare an axiom
const ax = Axiom.declare('Nat', type, env)

// Get a reference to the axiom
const ref = ax.ref()  // Const('Nat')
```

## Definition

```typescript
import { Definition } from '@dozo/sdk'

// Define a value
const def = Definition.define('id', type, value, env)

if (def instanceof Definition) {
  console.log('Valid definition!')
  const ref = def.ref()  // Const('id')
}
```

## Proof Builder

```typescript
import { ProofBuilder, Proofs } from '@dozo/sdk'

// Start with a variable
const p1 = ProofBuilder.var(0)

// Start with a constant
const p2 = ProofBuilder.const('rfl')

// Apply to argument
const p3 = p1.apply(ProofBuilder.const('x'))

// Build final expression
const expr = p3.build()
```

## Type Builder

```typescript
import { TypeBuilder, Types } from '@dozo/sdk'

// Prop type
const prop = TypeBuilder.prop()

// Type type
const type = TypeBuilder.type()

// Pi type
const pi = TypeBuilder.pi(
  TypeBuilder.prop(),
  TypeBuilder.prop()
)

// Arrow type (non-dependent)
const arrow = TypeBuilder.arrow(
  TypeBuilder.prop(),
  TypeBuilder.prop()
)

// Build final expression
const expr = arrow.build()
```

## Prelude

```typescript
import { prelude, createPrelude } from '@dozo/sdk'

// Use the default prelude
const env = prelude

// Or create a fresh prelude
const env = createPrelude()
```

The prelude includes:

- `Prop` - The type of propositions
- `Empty` - The empty type (false)
- `Unit` - The unit type (true)
- `Eq` - Propositional equality
- `rfl` - Reflexivity proof
- `Nat`, `zero`, `succ` - Natural numbers
- `And`, `Or`, `Not` - Logical connectives

## Re-exports

The SDK re-exports commonly used items from other packages:

```typescript
// From @dozo/core
export { eVar, eLam, eApp, ePi, eSort, ... }

// From @dozo/parser
export { parse, prettyPrint }

// From @dozo/tactics
export { goal, intro, exact, rfl, ... }
```
