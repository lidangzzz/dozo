/**
 * Prelude - built-in definitions and axioms.
 *
 * This module provides common definitions that are automatically
 * available in the Dozo environment.
 */

import {
  type Expr,
  eSort,
  ePi,
  eLam,
  eApp,
  eConst,
  eVar,
  lvlZero,
  lvlSucc,
  Environment,
} from '@dozo/core'

/**
 * Create the prelude environment with built-in definitions.
 */
export function createPrelude(): Environment {
  const env = Environment.empty()

  // === Type Universes ===

  // Prop : Sort 1
  // The type of propositions
  env.axiom('Prop', eSort(lvlSucc(lvlZero)))

  // === Logic ===

  // Empty : Prop
  // The empty type (false)
  env.axiom('Empty', eSort(lvlZero))

  // empty_rec : (P : Prop) -> Empty -> P
  // Eliminator for Empty (ex falso)
  env.axiom(
    'empty_rec',
    ePi(eSort(lvlZero), ePi(eConst('Empty'), eVar(1)))
  )

  // Unit : Prop
  // The unit type (true)
  env.define(
    'Unit',
    eSort(lvlZero),
    eSort(lvlZero) // Unit is a type with one element
  )

  // trivial : Unit
  // The unique element of Unit
  env.axiom('trivial', eConst('Unit'))

  // === Equality ===

  // Eq : (A : Type) -> A -> A -> Prop
  // Propositional equality
  env.axiom(
    'Eq',
    ePi(
      eSort(lvlSucc(lvlZero)), // A : Type
      ePi(eVar(0), ePi(eVar(1), eConst('Prop'))) // x : A -> y : A -> Prop
    )
  )

  // rfl : (A : Type) -> (x : A) -> Eq A x x
  // Reflexivity of equality
  env.axiom(
    'rfl',
    ePi(
      eSort(lvlSucc(lvlZero)), // A : Type
      ePi(
        eVar(0), // x : A
        eApp(eApp(eApp(eConst('Eq'), eVar(1)), eVar(0)), eVar(0)) // Eq A x x
      )
    )
  )

  // eq_rec : (A : Type) -> (P : A -> Prop) -> (x y : A) -> Eq A x y -> P x -> P y
  // Eliminator for equality
  env.axiom(
    'eq_rec',
    ePi(
      eSort(lvlSucc(lvlZero)), // A : Type
      ePi(
        ePi(eVar(0), eConst('Prop')), // P : A -> Prop
        ePi(
          eVar(1), // x : A
          ePi(
            eVar(2), // y : A
            ePi(
              eApp(eApp(eApp(eConst('Eq'), eVar(3)), eVar(2)), eVar(1)), // Eq A x y
              ePi(
                eApp(eVar(3), eVar(2)), // P x
                eApp(eVar(4), eVar(2)) // P y
              )
            )
          )
        )
      )
    )
  )

  // === Natural Numbers ===

  // Nat : Type
  env.axiom('Nat', eSort(lvlSucc(lvlZero)))

  // zero : Nat
  env.axiom('zero', eConst('Nat'))

  // succ : Nat -> Nat
  env.axiom(
    'succ',
    ePi(eConst('Nat'), eConst('Nat'))
  )

  // nat_rec : (P : Nat -> Prop) -> P zero -> ((n : Nat) -> P n -> P (succ n)) -> (n : Nat) -> P n
  // Eliminator for Nat
  env.axiom(
    'nat_rec',
    ePi(
      ePi(eConst('Nat'), eConst('Prop')), // P : Nat -> Prop
      ePi(
        eApp(eVar(0), eConst('zero')), // P zero
        ePi(
          ePi(
            eConst('Nat'), // n : Nat
            ePi(
              eApp(eVar(2), eVar(0)), // P n
              eApp(eVar(3), eApp(eConst('succ'), eVar(1))) // P (succ n)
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

  // === Logical Connectives ===

  // And : Prop -> Prop -> Prop
  env.axiom(
    'And',
    ePi(eConst('Prop'), ePi(eConst('Prop'), eConst('Prop')))
  )

  // and_intro : (A B : Prop) -> A -> B -> And A B
  env.axiom(
    'and_intro',
    ePi(
      eConst('Prop'), // A : Prop
      ePi(
        eConst('Prop'), // B : Prop
        ePi(
          eVar(1), // A
          ePi(
            eVar(1), // B
            eApp(eApp(eConst('And'), eVar(3)), eVar(2)) // And A B
          )
        )
      )
    )
  )

  // Or : Prop -> Prop -> Prop
  env.axiom(
    'Or',
    ePi(eConst('Prop'), ePi(eConst('Prop'), eConst('Prop')))
  )

  // or_intro_left : (A B : Prop) -> A -> Or A B
  env.axiom(
    'or_intro_left',
    ePi(
      eConst('Prop'), // A : Prop
      ePi(
        eConst('Prop'), // B : Prop
        ePi(
          eVar(1), // A
          eApp(eApp(eConst('Or'), eVar(2)), eVar(1)) // Or A B
        )
      )
    )
  )

  // Not : Prop -> Prop
  env.define(
    'Not',
    ePi(eConst('Prop'), eConst('Prop')),
    eLam(eConst('Prop'), ePi(eVar(0), eConst('Empty'))) // A -> Empty
  )

  // === Universal and Existential ===

  // Forall is just Pi types with Prop domain

  // Exists : (A : Type) -> (A -> Prop) -> Prop
  env.axiom(
    'Exists',
    ePi(
      eSort(lvlSucc(lvlZero)), // A : Type
      ePi(
        ePi(eVar(0), eConst('Prop')), // P : A -> Prop
        eConst('Prop') // Prop
      )
    )
  )

  return env
}

/**
 * The default prelude environment.
 */
export const prelude = createPrelude()
