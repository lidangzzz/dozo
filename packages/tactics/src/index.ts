/**
 * @dozo/tactics - Tactics for Dozo theorem prover
 *
 * This package provides:
 * - Goal management
 * - Tactic definitions
 * - Built-in tactics (intro, apply, exact, rfl, rw, simp, cases, induction, have)
 */

// Goal management
export { goal, goalEmpty, type Goal, GoalState, extendGoal } from './goal.js'

// Tactic types
export { type Tactic, type TacticResult, tacticSuccess, tacticFailure, seq, orElse, applyAll, TacticError } from './tactic.js'

// Built-in tactics
export {
  // Core tactics
  intro,
  introNamed,
  intros,
  apply,
  applyHyp,
  exact,
  exactHyp,
  rfl,
  rw,
  rwBack,
  rwAt,
  type RewriteDirection,
  simp,
  simpOnly,
  type SimpRule,
  cases,
  induction,
  inductionAuto,
  have,
  haveInfer,
  assert,
  let_,
} from './builtins/index.js'
