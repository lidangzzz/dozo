/**
 * @dozo/sdk - SDK for Dozo theorem prover
 *
 * This package provides the public API for:
 * - Creating theorems, axioms, and definitions
 * - Building proofs programmatically
 * - The standard prelude
 */

export { Theorem, Axiom, Definition } from './theorem.js'
export { ProofBuilder, TypeBuilder, Proofs, Types } from './proof.js'
export { createPrelude, prelude } from './Prelude.js'

// Re-export commonly used items from core
export {
  type Expr,
  type Context,
  type Environment,
  emptyContext,
  eVar,
  eConst,
  eLam,
  eApp,
  ePi,
  eSort,
  eLet,
  lvlZero,
  lvlSucc,
  lvlMax,
  lvlParam,
  type Level,
} from '@dozo/core'

// Re-export from parser
export { parse, prettyPrint } from '@dozo/parser'

// Re-export tactics
export {
  goal,
  goalEmpty,
  GoalState,
  type Tactic,
  type TacticResult,
  intro,
  intros,
  apply,
  exact,
  rfl,
} from '@dozo/tactics'
