# Core API Reference

The `@dozo/core` package provides the kernel of the theorem prover.

## Installation

```bash
pnpm add @dozo/core
```

## Expressions

### Types

```typescript
import type { Expr, Level } from '@dozo/core'
```

### Constructors

```typescript
import {
  eVar,      // Variable (de Bruijn index)
  eSort,     // Universe/sort
  ePi,       // Dependent function type
  eLam,      // Lambda abstraction
  eApp,      // Application
  eConst,    // Constant reference
  eLet,      // Let binding
} from '@dozo/core'

// Variable: #0, #1, etc.
const x = eVar(0)

// Sort: Prop, Type, etc.
const prop = eSort(lvlZero)
const type = eSort(lvlSucc(lvlZero))

// Pi type: (x : A) -> B
const fn = ePi(domType, bodyType)

// Lambda: fun (x : A) => body
const lam = eLam(domType, body)

// Application: f a
const app = eApp(fn, arg)

// Constant reference
const c = eConst('nat')

// Let binding: let x : T := v; body
const let_ = eLet(type, value, body)
```

## Universe Levels

```typescript
import {
  lvlZero,    // Level 0
  lvlSucc,    // Successor
  lvlMax,     // Maximum
  lvlParam,   // Level parameter
  levelEq,    // Equality check
  levelLe,    // Less-or-equal check
} from '@dozo/core'

const level0 = lvlZero
const level1 = lvlSucc(level0)
const level2 = lvlMax(level0, level1)
```

## Environment

```typescript
import { Environment } from '@dozo/core'

const env = Environment.empty()

// Add a definition
env.define('id', type, value)

// Add an axiom
env.axiom('Nat', type)

// Look up a definition
const def = env.getDefinition('id')

// Check if defined
env.has('Nat')
```

## Type Checking

```typescript
import { typeCheck, infer, check } from '@dozo/core'

// Type check an expression
const result = typeCheck(expr, env)
if (result.success) {
  console.log('Type:', result.type)
}

// Infer the type of an expression
const type = infer(expr, context, env)

// Check an expression against a type
check(expr, expectedType, context, env)
```

## Substitution

```typescript
import { lift, subst, subst0 } from '@dozo/core'

// Lift free variables
const lifted = lift(expr, 0)

// Substitute expression for variable
const result = subst(idx, replacement, expr)

// Substitute innermost variable
const result = subst0(replacement, expr)
```

## Reduction

```typescript
import { whnf, normalize, isConvertible } from '@dozo/core'

// Reduce to weak head normal form
const reduced = whnf(expr, env)

// Full normalization
const normal = normalize(expr, env)

// Check definitional equality
if (isConvertible(expr1, expr2, env)) {
  console.log('Terms are equal')
}
```

## Context

```typescript
import { Context, emptyContext, extend, lookup } from '@dozo/core'

let ctx = emptyContext()

// Add a hypothesis
ctx = extend(ctx, 'x', type)

// Look up a variable
const entry = lookup(ctx, 0)
console.log(entry.name, entry.type)
```

## Error Types

```typescript
import { TypeError } from '@dozo/core'

try {
  check(expr, type, ctx, env)
} catch (e) {
  if (e instanceof TypeError) {
    console.log('Type error:', e.message)
  }
}
```
