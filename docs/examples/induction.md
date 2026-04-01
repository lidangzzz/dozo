# Induction Examples

This example demonstrates proofs about natural numbers using induction.

## Natural Numbers in Dozo

The prelude includes:

```
Nat : Type
zero : Nat
succ : Nat -> Nat
nat_rec : (P : Nat -> Prop) ->
          P zero ->
          ((n : Nat) -> P n -> P (succ n)) ->
          (n : Nat) -> P n
```

## Addition is Commutative (Outline)

Proving `forall n m : Nat, n + m = m + n` requires:

1. Define addition
2. Prove lemmas about `n + 0 = n` and `n + succ m = succ (n + m)`
3. Use induction

```typescript
import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

const env = prelude.clone()

// Define addition: add : Nat -> Nat -> Nat
// add n m = nat_rec (fun _ => Nat) m (fun _ _ => succ) n
env.define(
  'add',
  ePi(eConst('Nat'), ePi(eConst('Nat'), eConst('Nat'))),
  eLam(
    eConst('Nat'),  // n
    eLam(
      eConst('Nat'),  // m
      eApp(
        eApp(
          eApp(
            eApp(eConst('nat_rec'), eLam(eConst('Nat'), eConst('Nat'))),  // P = fun _ => Nat
            eVar(0)  // P zero = m
          ),
          eLam(eConst('Nat'), eLam(eConst('Nat'), eConst('succ')))  // P (succ n) = succ
        ),
        eVar(3)  // n
      )
    )
  )
)

// Now we can state theorems about add
```

## n + 0 = n

Proving this requires induction:

```typescript
// Statement: forall n : Nat, add n zero = n
const addZeroStatement = ePi(
  eConst('Nat'),  // n : Nat
  eApp(
    eApp(
      eApp(eConst('Eq'), eConst('Nat')),  // Eq Nat
      eApp(eApp(eConst('add'), eVar(0)), eConst('zero'))  // add n zero
    ),
    eVar(0)  // n
  )
)

// Proof uses nat_rec with:
// - Base case: add zero zero = zero (by rfl)
// - Inductive case: add (succ n) zero = succ (add n zero) = succ n (by IH)
```

## Induction Principle

The general induction principle in Dozo:

```typescript
// nat_rec : (P : Nat -> Prop) ->
//           P zero ->
//           ((n : Nat) -> P n -> P (succ n)) ->
//           (n : Nat) -> P n

const natRecType = ePi(
  ePi(eConst('Nat'), eConst('Prop')),  // P : Nat -> Prop
  ePi(
    eApp(eVar(0), eConst('zero')),  // P zero
    ePi(
      ePi(
        eConst('Nat'),  // n : Nat
        ePi(
          eApp(eVar(1), eVar(0)),  // P n
          eApp(eVar(2), eApp(eConst('succ'), eVar(1)))  // P (succ n)
        )
      ),
      ePi(
        eConst('Nat'),  // n : Nat
        eApp(eVar(3), eVar(0))  // P n
      )
    )
  )
)
```

## Using Tactics for Induction

```typescript
import { goalEmpty, apply, exact, intro } from '@dozo/tactics'
import { MetavarContext } from '@dozo/elaborator'

// Goal: forall n : Nat, add n zero = n
const target = ePi(
  eConst('Nat'),
  eApp(
    eApp(
      eApp(eConst('Eq'), eConst('Nat')),
      eApp(eApp(eConst('add'), eVar(0)), eConst('zero'))
    ),
    eVar(0)
  )
)

const g = goalEmpty(target)
const metas = new MetavarContext()

// intro n
const r1 = introNamed('n')(g, env, metas)

// apply nat_rec
const r2 = apply(eConst('nat_rec'))(r1.goals[0], env, metas)
// Produces subgoals for P, base case, and inductive case
```

## Summary

Induction in Dozo follows the standard pattern:

1. State the property `P : Nat -> Prop`
2. Prove `P zero` (base case)
3. Prove `forall n, P n -> P (succ n)` (inductive step)
4. Apply `nat_rec P baseStep inductiveStep n`

The key insight is that `nat_rec` is the eliminator for `Nat`, and any proof by induction corresponds to an application of this eliminator.
