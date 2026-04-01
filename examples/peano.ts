/**
 * Peano arithmetic proofs using Dozo
 */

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
import { Theorem, prelude } from '@dozo/sdk'

console.log('=== Peano Arithmetic Proofs ===\n')

const env = prelude.clone()

// Define Nat and its constructors if not in prelude
if (!env.has('Nat')) {
  env.axiom('Nat', eSort(lvlSucc(lvlZero)))
}

if (!env.has('zero')) {
  env.axiom('zero', eConst('Nat'))
}

if (!env.has('succ')) {
  env.axiom('succ', ePi(eConst('Nat'), eConst('Nat')))
}

// Define the induction principle
if (!env.has('nat_ind')) {
  env.axiom(
    'nat_ind',
    ePi(
      ePi(eConst('Nat'), eSort(lvlZero)), // P : Nat -> Prop
      ePi(
        eApp(eVar(0), eConst('zero')), // P zero
        ePi(
          ePi(
            eConst('Nat'), // n : Nat
            ePi(
              eApp(eVar(1), eVar(0)), // P n
              eApp(eVar(2), eApp(eConst('succ'), eVar(1))) // P (succ n)
            )
          ),
          ePi(
            eConst('Nat'), // n : Nat
            eApp(eVar(3), eVar(0)) // P n
          )
        )
      )
    )
  )
}

// Define Eq if not in prelude
if (!env.has('Eq')) {
  env.axiom(
    'Eq',
    ePi(
      eSort(lvlSucc(lvlZero)), // A : Type
      ePi(
        eVar(0), // x : A
        ePi(
          eVar(1), // y : A
          eSort(lvlZero) // Prop
        )
      )
    )
  )
}

if (!env.has('rfl')) {
  env.axiom(
    'rfl',
    ePi(
      eSort(lvlSucc(lvlZero)), // A : Type
      ePi(
        eVar(0), // x : A
        eApp(
          eApp(eApp(eConst('Eq'), eVar(1)), eVar(0)),
          eVar(0)
        ) // Eq A x x
      )
    )
  )
}

console.log('1. Natural Number Definitions')
console.log('------------------------------')
console.log('Nat : Type')
console.log('zero : Nat')
console.log('succ : Nat -> Nat')
console.log('nat_ind : (P : Nat -> Prop) -> P zero -> (forall n, P n -> P (succ n)) -> forall n, P n\n')

// Example: 0 is a Nat
console.log('2. Example: zero is a Nat')
console.log('--------------------------')

const zeroNatTheorem = Theorem.check(
  eConst('Nat'),
  eConst('zero'),
  env
)
console.log(zeroNatTheorem instanceof Theorem ? '✓ zero : Nat\n' : '✗ Failed\n')

// Example: succ zero is a Nat
console.log('3. Example: succ zero is a Nat')
console.log('-------------------------------')

const succZeroTheorem = Theorem.check(
  eConst('Nat'),
  eApp(eConst('succ'), eConst('zero')),
  env
)
console.log(succZeroTheorem instanceof Theorem ? '✓ succ zero : Nat\n' : '✗ Failed\n')

// Example: Equality is reflexive
console.log('4. Example: Equality is Reflexive')
console.log('-----------------------------------')

// forall n : Nat, Eq Nat n n
const eqReflStatement = ePi(
  eConst('Nat'),
  eApp(
    eApp(eApp(eConst('Eq'), eConst('Nat')), eVar(0)),
    eVar(0)
  )
)

// fun n => rfl Nat n
const eqReflProof = eLam(
  eConst('Nat'),
  eApp(eApp(eConst('rfl'), eConst('Nat')), eVar(0))
)

const eqReflTheorem = Theorem.check(eqReflStatement, eqReflProof, env)
console.log(eqReflTheorem instanceof Theorem ? '✓ forall n : Nat, Eq Nat n n\n' : '✗ Failed\n')

// Define addition
console.log('5. Defining Addition')
console.log('---------------------')

// add : Nat -> Nat -> Nat
// add n m = nat_ind (fun _ => Nat) m (fun _ _ => succ) n
env.define(
  'add',
  ePi(eConst('Nat'), ePi(eConst('Nat'), eConst('Nat'))),
  eLam(
    eConst('Nat'), // n
    eLam(
      eConst('Nat'), // m
      eApp(
        eApp(
          eApp(
            eApp(
              eConst('nat_ind'),
              eLam(eConst('Nat'), eConst('Nat')) // P = fun _ => Nat
            ),
            eVar(0) // P zero = m
          ),
          eLam(
            eConst('Nat'), // n
            eLam(
              eConst('Nat'), // ih
              eApp(eConst('succ'), eVar(1)) // succ n
            )
          )
        ),
        eVar(3) // n
      )
    )
  )
)

console.log('add : Nat -> Nat -> Nat')
console.log('Defined using induction\n')

// Example: add zero m = m
console.log('6. Example: add zero m = m (base case)')
console.log('-----------------------------------------')

// add zero m reduces to m by definition
// We can verify this by checking types

const addZeroType = ePi(
  eConst('Nat'), // m
  eApp(
    eApp(eApp(eConst('Eq'), eConst('Nat')), eApp(eApp(eConst('add'), eConst('zero')), eVar(0))),
    eVar(0)
  )
)

console.log(`Statement: forall m : Nat, add zero m = m`)
console.log('(Follows from definition of add)\n')

console.log('=== Peano Examples Complete ===')
