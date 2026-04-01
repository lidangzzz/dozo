/**
 * Basic example: proving simple theorems in Dozo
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
import { parse, prettyPrint } from '@dozo/parser'
import { Theorem, prelude } from '@dozo/sdk'

console.log('=== Dozo Theorem Prover - Basic Examples ===\n')

// Example 1: Parse and print
console.log('1. Parsing and Pretty Printing')
console.log('-----------------------------')

const source = 'fun x : Type => x'
const parsed = parse(source)
console.log(`Parsed: ${source}`)
console.log(`Result: ${prettyPrint(parsed)}\n`)

// Example 2: Type checking
console.log('2. Type Checking')
console.log('----------------')

const env = Environment.empty()

// Define a simple type
const typeA = eSort(lvlSucc(lvlZero)) // Type

// Statement: Type -> Type
const statement = ePi(typeA, typeA)

// Proof: fun x : Type => x
const proof = eLam(typeA, eVar(0))

console.log(`Statement: ${prettyPrint(statement)}`)
console.log(`Proof: ${prettyPrint(proof)}`)

const theorem = Theorem.check(statement, proof, env)
if (theorem instanceof Theorem) {
  console.log('✓ Valid theorem!\n')
} else {
  console.log(`✗ Invalid: ${theorem.message}\n`)
}

// Example 3: Using the prelude
console.log('3. Using the Prelude')
console.log('--------------------')

console.log('Available in prelude:')
for (const name of prelude.names().slice(0, 10)) {
  console.log(`  - ${name}`)
}
console.log('  ... and more\n')

// Example 4: Identity function
console.log('4. Identity Function')
console.log('--------------------')

// forall A : Prop, A -> A
const idStatement = ePi(
  eSort(lvlZero), // A : Prop
  ePi(eVar(0), eVar(1)) // A -> A
)

// fun A => fun a => a
const idProof = eLam(
  eSort(lvlZero),
  eLam(eVar(0), eVar(0))
)

console.log(`Statement: forall A : Prop, A -> A`)
const idTheorem = Theorem.check(idStatement, idProof, prelude)
if (idTheorem instanceof Theorem) {
  console.log('✓ Identity theorem proved!\n')
} else {
  console.log(`✗ Failed: ${idTheorem.message}\n`)
}

// Example 5: Constant function
console.log('5. Constant Function')
console.log('---------------------')

// forall A B : Prop, A -> B -> A
const constStatement = ePi(
  eSort(lvlZero), // A : Prop
  ePi(
    eSort(lvlZero), // B : Prop
    ePi(
      eVar(1), // A
      ePi(eVar(1), eVar(3)) // B -> A
    )
  )
)

// fun A B a b => a
const constProof = eLam(
  eSort(lvlZero),
  eLam(
    eSort(lvlZero),
    eLam(eVar(1), eLam(eVar(1), eVar(2)))
  )
)

console.log(`Statement: forall A B : Prop, A -> B -> A`)
const constTheorem = Theorem.check(constStatement, constProof, prelude)
if (constTheorem instanceof Theorem) {
  console.log('✓ Constant function theorem proved!\n')
} else {
  console.log(`✗ Failed: ${constTheorem.message}\n`)
}

console.log('=== Examples Complete ===')
