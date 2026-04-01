# Propositional Logic Examples

This example shows how to prove basic propositional logic theorems in Dozo.

## Identity Function

Proving `forall A : Prop, A -> A`:

```typescript
import { eSort, ePi, eLam, eVar, lvlZero } from '@dozo/core'
import { Theorem, prelude } from '@dozo/sdk'

// Statement: forall A : Prop, A -> A
const statement = ePi(
  eSort(lvlZero),           // A : Prop
  ePi(eVar(0), eVar(1))    // A -> A
)

// Proof: fun A => fun a => a
const proof = eLam(
  eSort(lvlZero),
  eLam(eVar(0), eVar(0))
)

const theorem = Theorem.check(statement, proof, prelude)
console.log(theorem instanceof Theorem ? 'Proved!' : 'Failed')
```

## Transitivity of Implication

Proving `forall A B C : Prop, (A -> B) -> (B -> C) -> (A -> C)`:

```typescript
import { eSort, ePi, eLam, eApp, eVar, lvlZero } from '@dozo/core'
import { Theorem } from '@dozo/sdk'

const env = prelude

const statement = ePi(
  eSort(lvlZero),  // A : Prop
  ePi(
    eSort(lvlZero),  // B : Prop
    ePi(
      eSort(lvlZero),  // C : Prop
      ePi(
        ePi(eVar(2), eVar(2)),  // A -> B
        ePi(
          ePi(eVar(2), eVar(2)),  // B -> C
          ePi(eVar(4), eApp(eVar(1), eApp(eVar(2), eVar(0))))  // A -> C
        )
      )
    )
  )
)

const proof = eLam(
  eSort(lvlZero),  // A
  eLam(
    eSort(lvlZero),  // B
    eLam(
      eSort(lvlZero),  // C
      eLam(
        ePi(eVar(2), eVar(2)),  // f : A -> B
        eLam(
          ePi(eVar(2), eVar(2)),  // g : B -> C
          eLam(
            eVar(4),  // a : A
            eApp(eVar(1), eApp(eVar(2), eVar(0)))  // g (f a)
          )
        )
      )
    )
  )
)

const theorem = Theorem.check(statement, proof, env)
```

## Conjunction Introduction

Proving `forall A B : Prop, A -> B -> And A B`:

```typescript
import { eSort, ePi, eLam, eApp, eVar, eConst, lvlZero } from '@dozo/core'
import { Theorem, prelude } from '@dozo/sdk'

const statement = ePi(
  eSort(lvlZero),  // A : Prop
  ePi(
    eSort(lvlZero),  // B : Prop
    ePi(
      eVar(1),  // A
      ePi(
        eVar(1),  // B
        eApp(eApp(eConst('And'), eVar(3)), eVar(2))  // And A B
      )
    )
  )
)

const proof = eLam(
  eSort(lvlZero),  // A
  eLam(
    eSort(lvlZero),  // B
    eLam(
      eVar(1),  // a : A
      eLam(
        eVar(1),  // b : B
        eApp(
          eApp(eConst('and_intro'), eVar(3)),  // and_intro A
          eVar(2)  // b -> And A B
        )
        // Note: Full proof would need more structure
      )
    )
  )
)
```

## Using Tactics

The same proofs can be built using tactics:

```typescript
import { goalEmpty, intro, intros, exact, GoalState } from '@dozo/tactics'
import { MetavarContext } from '@dozo/elaborator'
import { eSort, ePi, eVar, eConst, lvlZero } from '@dozo/core'

const metas = new MetavarContext()
const env = prelude

// Goal: forall A : Prop, A -> A
const target = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))
const g = goalEmpty(target)

// Apply intro twice
const r1 = intros(['A', 'a'])(g, env, metas)
// Goal: A (in context A : Prop, a : A)

// Exact a
const r2 = exact(eVar(0))(r1.goals[0], env, metas)
// Goal solved!

console.log(r2.goals.length === 0 ? 'Proved!' : 'Failed')
```
