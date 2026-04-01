/**
 * @dozo/elaborator - Elaboration for Dozo theorem prover
 *
 * This package provides:
 * - Metavariable management
 * - Unification algorithm
 * - Elaboration from surface syntax to kernel terms
 */

export { MetavarContext, type Metavar, type MetavarId } from './metavar.js'
export { unify, UnificationError, type UnifyResult } from './unification.js'
export { Elaborator, elaborate, type ElaborationResult } from './elaborator.js'
