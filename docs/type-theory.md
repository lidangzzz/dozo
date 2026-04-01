# Type Theory in Dozo

This document explains the type-theoretic foundations of Dozo.

## Calculus of Constructions

Dozo is based on the **Calculus of Constructions (CoC)**, a dependently typed lambda calculus. The key features are:

### Universes

Dozo has a hierarchy of universes:

- `Prop` (Sort 0) - the type of propositions
- `Type 0` (Sort 1) - the type of small types
- `Type 1` (Sort 2) - the type of large types
- And so on...

```typescript
import { eSort, lvlZero, lvlSucc } from '@dozo/core'

const prop = eSort(lvlZero)        // Prop
const type = eSort(lvlSucc(lvlZero))  // Type 0
const type1 = eSort(lvlSucc(lvlSucc(lvlZero)))  // Type 1
```

### Dependent Function Types (Pi Types)

A Pi type `(x : A) -> B` represents a function that takes an argument of type `A` and returns a result of type `B`, where `B` can depend on the value of `x`.

```typescript
// Non-dependent: A -> B (B doesn't use x)
const arrow = ePi(a, b)

// Dependent: (x : A) -> P x (P x uses x)
const dependent = ePi(a, eApp(p, eVar(0)))
```

### Lambda Abstractions

```typescript
// fun x : A => body
const lam = eLam(a, body)
```

### Application

```typescript
// f a
const app = eApp(f, a)
```

## Definitional Equality

Two terms are definitionally equal if they reduce to the same normal form:

1. **β-reduction**: `(λx. b) a` reduces to `b[a/x]`
2. **δ-reduction**: Unfold definitions
3. **η-reduction**: `λx. f x` reduces to `f` (if x not free in f)

## De Bruijn Indices

Dozo uses de Bruijn indices internally to avoid variable capture:

```
Named:      λx. λy. x
De Bruijn:  λ. λ. 1
```

The index represents how many binders to skip:

- `0` refers to the innermost bound variable
- `1` refers to the next outer binder
- And so on...

## Type Checking Rules

### Variable
```
Γ ⊢ x : A    (if (x : A) ∈ Γ)
```

### Sort
```
Γ ⊢ Sort u : Sort (u + 1)
```

### Pi
```
Γ ⊢ A : Sort u
Γ, x : A ⊢ B : Sort v
──────────────────────
Γ ⊢ (x : A) -> B : Sort (max u v)
```

### Lambda
```
Γ ⊢ A : Sort u
Γ, x : A ⊢ b : B
──────────────────────
Γ ⊢ λx : A. b : (x : A) -> B
```

### Application
```
Γ ⊢ f : (x : A) -> B
Γ ⊢ a : A
──────────────────────
Γ ⊢ f a : B[a/x]
```

## Conversion Rule

```
Γ ⊢ t : A
Γ ⊢ A ≡ B
──────────────────────
Γ ⊢ t : B
```

Terms can be converted between definitionally equal types.

## Inductive Types (Basic)

Dozo supports basic inductive types:

### Natural Numbers
```
Nat : Type
zero : Nat
succ : Nat -> Nat
```

### Equality
```
Eq : (A : Type) -> A -> A -> Prop
rfl : (A : Type) -> (x : A) -> Eq A x x
```

### Empty and Unit
```
Empty : Prop
Unit : Prop
trivial : Unit
```

## Next Steps

- [API Reference](./api/core.md) for implementation details
- [Examples](./examples/propositional.md) for proof examples
