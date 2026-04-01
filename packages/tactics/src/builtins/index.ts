/**
 * Built-in tactics.
 */

// Core tactics
export { intro, introNamed, intros } from './intro.js'
export { apply, applyHyp } from './apply.js'
export { exact, exactHyp } from './exact.js'
export { rfl } from './rfl.js'

// Advanced tactics
export { rw, rwBack, rwAt, type RewriteDirection } from './rewrite.js'
export { simp, simpOnly, type SimpRule } from './simp.js'
export { cases } from './cases.js'
export { induction, inductionAuto } from './induction.js'
export { have, haveInfer, assert, let_ } from './have.js'

// Re-export commonly used
export { intro as assumption } from './intro.js'
