/**
 * Propositional logic proofs using Dozo
 */

import {
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
} from '@dozo/core'
import { Theorem, prelude } from '@dozo/sdk'
import { goalEmpty, intro, intros, exact, GoalState } from '@dozo/tactics'
import { MetavarContext } from '@dozo/elaborator'

console.log('=== Propositional Logic Proofs ===\n')

// Ensure prelude has necessary definitions
const env = prelude.clone()

// Add missing definitions for these examples
env.axiom('And', ePi(eSort(lvlZero), ePi(eSort(lvlZero), eSort(lvlZero))))
env.axiom('and_intro', ePi(
  eSort(lvlZero), // A : Prop
  ePi(
    eSort(lvlZero), // B : Prop
    ePi(
      eVar(1), // A
      ePi(
        eVar(1), // B
        eApp(eApp(eConst('And'), eVar(3)), eVar(2)) // And A B
      )
    )
  )
))

env.axiom('Or', ePi(eSort(lvlZero), ePi(eSort(lvlZero), eSort(lvlZero))))
env.axiom('or_intro_left', ePi(
  eSort(lvlZero), // A : Prop
  ePi(
    eSort(lvlZero), // B : Prop
    ePi(
      eVar(1), // A
      eApp(eApp(eConst('Or'), eVar(2)), eVar(1)) // Or A B
    )
  )
))

// Proof 1: A -> A
console.log('1. Identity: A -> A')
console.log('---------------------')

const idStatement = ePi(
  eSort(lvlZero),
  ePi(eVar(0), eVar(1))
)

const idProof = eLam(
  eSort(lvlZero),
  eLam(eVar(0), eVar(0))
)

const idTheorem = Theorem.check(idStatement, idProof, env)
console.log(idTheorem instanceof Theorem ? '✓ Proved using proof terms\n' : '✗ Failed\n')

// Proof 2: A -> B -> A (using tactics)
console.log('2. Constant: A -> B -> A')
console.log('---------------------------')

const constStatement = ePi(
  eSort(lvlZero), // A
  ePi(
    eSort(lvlZero), // B
    ePi(eVar(1), ePi(eVar(1), eVar(3)))
  )
)

const constProof = eLam(
  eSort(lvlZero),
  eLam(
    eSort(lvlZero),
    eLam(eVar(1), eLam(eVar(1), eVar(2)))
  )
)

const constTheorem = Theorem.check(constStatement, constProof, env)
console.log(constTheorem instanceof Theorem ? '✓ Proved using proof terms\n' : '✗ Failed\n')

// Proof 3: A -> A -> A
console.log('3. Contraction: A -> A -> A')
console.log('-----------------------------')

const contractStatement = ePi(
  eSort(lvlZero),
  ePi(eVar(0), ePi(eVar(1), eVar(2)))
)

const contractProof = eLam(
  eSort(lvlZero),
  eLam(eVar(0), eLam(eVar(1), eVar(1)))
)

const contractTheorem = Theorem.check(contractStatement, contractProof, env)
console.log(contractTheorem instanceof Theorem ? '✓ Proved\n' : '✗ Failed\n')

// Proof 4: Transitivity of implication
console.log('4. Transitivity: (A -> B) -> (B -> C) -> A -> C')
console.log('-------------------------------------------------')

const transStatement = ePi(
  eSort(lvlZero), // A
  ePi(
    eSort(lvlZero), // B
    ePi(
      eSort(lvlZero), // C
      ePi(
        ePi(eVar(2), eVar(2)), // A -> B
        ePi(
          ePi(eVar(2), eVar(2)), // B -> C
          ePi(eVar(4), eApp(eVar(1), eApp(eVar(2), eVar(0)))) // A -> C
        )
      )
    )
  )
)

const transProof = eLam(
  eSort(lvlZero), // A
  eLam(
    eSort(lvlZero), // B
    eLam(
      eSort(lvlZero), // C
      eLam(
        ePi(eVar(2), eVar(2)), // f : A -> B
        eLam(
          ePi(eVar(2), eVar(2)), // g : B -> C
          eLam(
            eVar(4), // a : A
            eApp(eVar(1), eApp(eVar(2), eVar(0))) // g (f a)
          )
        )
      )
    )
  )
)

const transTheorem = Theorem.check(transStatement, transProof, env)
console.log(transTheorem instanceof Theorem ? '✓ Proved\n' : '✗ Failed\n')

// Proof 5: And introduction
console.log('5. And Introduction: A -> B -> And A B')
console.log('-----------------------------------------')

const andIntroStatement = ePi(
  eSort(lvlZero), // A
  ePi(
    eSort(lvlZero), // B
    ePi(
      eVar(1), // A
      ePi(
        eVar(1), // B
        eApp(eApp(eConst('And'), eVar(3)), eVar(2)) // And A B
      )
    )
  )
)

const andIntroProof = eLam(
  eSort(lvlZero), // A
  eLam(
    eSort(lvlZero), // B
    eLam(
      eVar(1), // a : A
      eLam(
        eVar(1), // b : B
        eApp(
          eApp(
            eApp(
              eApp(eConst('and_intro'), eVar(3)), // and_intro A
              eVar(2) // B
            ),
            eVar(1) // a
          ),
          eVar(0) // b
        )
      )
    )
  )
)

const andIntroTheorem = Theorem.check(andIntroStatement, andIntroProof, env)
console.log(andIntroTheorem instanceof Theorem ? '✓ Proved\n' : '✗ Failed\n')

console.log('=== All Proofs Complete ===')
