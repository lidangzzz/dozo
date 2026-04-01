/**
 * Logic operations, inspired by mathlib4's Logic module
 * Includes propositional and predicate logic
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
  type Expr
} from '@dozo/core'

// ============================================================================
// Proposition type
// ============================================================================

export function createLogicEnv(): Environment {
  const env = Environment.empty()

  // Prop : Type
  env.axiom('Prop', eSort(lvlZero))

  // True : Prop
  env.define('True', eConst('Prop'), eConst('True.intro'))

  // False : Prop
  env.axiom('False', eConst('Prop'))

  // Not : Prop -> Prop
  env.define('Not', ePi(eConst('Prop'), eConst('Prop')),
    eLam(eConst('Prop'), eVar(0))
  )

  // And : Prop -> Prop -> Prop
  env.define('And', ePi(eConst('Prop'), ePi(eConst('Prop'), eConst('Prop'))),
    eLam(eConst('Prop'), eLam(eConst('Prop'), eVar(0)))
  )

  // Or : Prop -> Prop -> Prop
  env.define('Or', ePi(eConst('Prop'), ePi(eConst('Prop'), eConst('Prop'))),
    eLam(eConst('Prop'), eLam(eConst('Prop'), eVar(0)))
  )

  // Iff : Prop -> Prop -> Prop
  env.define('Iff', ePi(eConst('Prop'), ePi(eConst('Prop'), eConst('Prop'))),
    eLam(eConst('Prop'), eLam(eConst('Prop'), eVar(0)))
  )

  // Exists : (A -> Prop) -> Prop
  env.axiom('Exists', ePi(ePi(eSort(lvlSucc(lvlZero)), eConst('Prop')), eConst('Prop')))

  // Forall : (A -> Prop) -> Prop
  env.define('Forall', ePi(ePi(eSort(lvlSucc(lvlZero)), eConst('Prop')), eConst('Prop')),
    eLam(ePi(eSort(lvlSucc(lvlZero)), eConst('Prop')), eVar(0))
  )

  // Eq : A -> A -> Prop
  env.define('Eq', ePi(eSort(lvlSucc(lvlZero)),
    ePi(eVar(0), ePi(eVar(1), eConst('Prop')))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eVar(0), eLam(eVar(0), eConst('True'))))
  )

  return env
}

// ============================================================================
// Runtime Logic Operations
// ============================================================================

export type Prop = boolean

export const True: Prop = true
export const False: Prop = false

export function Not(p: Prop): Prop {
  return !p
}

export function And(p: Prop, q: Prop): Prop {
  return p && q
}

export function Or(p: Prop, q: Prop): Prop {
  return p || q
}

export function Implies(p: Prop, q: Prop): Prop {
  return !p || q
}

export function Iff(p: Prop, q: Prop): Prop {
  return p === q
}

export function Exists<A>(p: (a: A) => Prop, xs: A[]): Prop {
  return xs.some(p)
}

export function Forall<A>(p: (a: A) => Prop, xs: A[]): Prop {
  return xs.every(p)
}

export function Eq<A>(a: A, b: A): Prop {
  return a === b
}

// ============================================================================
// Classical logic
// ============================================================================

export function em(p: Prop): Prop {
  // Excluded middle: p ∨ ¬p is a tautology
  return Or(p, Not(p))
}

export function dne(p: Prop): Prop {
  // Double negation elimination: !!p -> p is a tautology in classical logic
  return Implies(Not(Not(p)), p)
}

export function contrapositive(p: Prop, q: Prop): Prop {
  // Contrapositive: (p -> q) -> (¬q -> ¬p) is a tautology
  return Implies(Implies(p, q), Implies(Not(q), Not(p)))
}

export function dni(p: Prop): Prop {
  // Double negation introduction: p -> !!p is a tautology
  return Implies(p, Not(Not(p)))
}

// ============================================================================
// De Morgan's laws
// ============================================================================

export function demorgan_and_or(p: Prop, q: Prop): Prop {
  return Not(And(p, q)) === Or(Not(p), Not(q))
}

export function demorgan_or_and(p: Prop, q: Prop): Prop {
  return Not(Or(p, q)) === And(Not(p), Not(q))
}

// ============================================================================
// Logical equivalences
// ============================================================================

export function and_comm(p: Prop, q: Prop): Prop {
  return And(p, q) === And(q, p)
}

export function and_assoc(p: Prop, q: Prop, r: Prop): Prop {
  return And(And(p, q), r) === And(p, And(q, r))
}

export function or_comm(p: Prop, q: Prop): Prop {
  return Or(p, q) === Or(q, p)
}

export function or_assoc(p: Prop, q: Prop, r: Prop): Prop {
  return Or(Or(p, q), r) === Or(p, Or(q, r))
}

export function iff_refl(p: Prop): Prop {
  return Iff(p, p)
}

export function iff_symm(p: Prop, q: Prop): Prop {
  return Iff(Iff(p, q), Iff(q, p))
}

export function iff_trans(p: Prop, q: Prop, r: Prop): Prop {
  return Iff(Iff(p, q), Iff(Iff(q, r), Iff(p, r)))
}

export function implies_refl(p: Prop): Prop {
  return Implies(p, p)
}

export function implies_trans(p: Prop, q: Prop, r: Prop): Prop {
  return Implies(Implies(p, q), Implies(Implies(q, r), Implies(p, r)))
}

// ============================================================================
// Theorems
// ============================================================================

export function not_not(p: Prop): Prop {
  return Not(Not(p)) === p
}

export function not_true(): Prop {
  return Not(True) === False
}

export function not_false(): Prop {
  return Not(False) === True
}

export function and_self(p: Prop): Prop {
  return And(p, p) === p
}

export function or_self(p: Prop): Prop {
  return Or(p, p) === p
}

export function and_true_left(p: Prop): Prop {
  return And(True, p) === p
}

export function and_true_right(p: Prop): Prop {
  return And(p, True) === p
}

export function and_false_left(p: Prop): Prop {
  return And(False, p) === False
}

export function and_false_right(p: Prop): Prop {
  return And(p, False) === False
}

export function or_true_left(p: Prop): Prop {
  return Or(True, p) === True
}

export function or_true_right(p: Prop): Prop {
  return Or(p, True) === True
}

export function or_false_left(p: Prop): Prop {
  return Or(False, p) === p
}

export function or_false_right(p: Prop): Prop {
  return Or(p, False) === p
}

export function implies_true(p: Prop): Prop {
  return Implies(True, p) === p
}

export function true_implies(p: Prop): Prop {
  return Implies(p, True) === True
}

export function false_implies(p: Prop): Prop {
  return Implies(False, p) === True
}

export function implies_false(p: Prop): Prop {
  return Implies(p, False) === Not(p)
}

export function runLogicTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Test with all combinations of True/False
  const props: Prop[] = [true, false]

  for (const p of props) {
    results.push({ name: `not_not(${p})`, result: not_not(p) })
    results.push({ name: `and_self(${p})`, result: and_self(p) })
    results.push({ name: `or_self(${p})`, result: or_self(p) })
    results.push({ name: `and_true_left(${p})`, result: and_true_left(p) })
    results.push({ name: `and_true_right(${p})`, result: and_true_right(p) })
    results.push({ name: `and_false_left(${p})`, result: and_false_left(p) })
    results.push({ name: `and_false_right(${p})`, result: and_false_right(p) })
    results.push({ name: `or_true_left(${p})`, result: or_true_left(p) })
    results.push({ name: `or_true_right(${p})`, result: or_true_right(p) })
    results.push({ name: `or_false_left(${p})`, result: or_false_left(p) })
    results.push({ name: `or_false_right(${p})`, result: or_false_right(p) })
    results.push({ name: `implies_true(${p})`, result: implies_true(p) })
    results.push({ name: `true_implies(${p})`, result: true_implies(p) })
    results.push({ name: `false_implies(${p})`, result: false_implies(p) })
    results.push({ name: `implies_false(${p})`, result: implies_false(p) })
    results.push({ name: `em(${p})`, result: em(p) })
    results.push({ name: `dni(${p})`, result: dni(p) })
    results.push({ name: `dne(${p})`, result: dne(p) })
  }

  for (const p of props) {
    for (const q of props) {
      results.push({ name: `and_comm(${p},${q})`, result: and_comm(p, q) })
      results.push({ name: `or_comm(${p},${q})`, result: or_comm(p, q) })
      results.push({ name: `demorgan_and_or(${p},${q})`, result: demorgan_and_or(p, q) })
      results.push({ name: `demorgan_or_and(${p},${q})`, result: demorgan_or_and(p, q) })
      results.push({ name: `contrapositive(${p},${q})`, result: contrapositive(p, q) })
      results.push({ name: `iff_symm(${p},${q})`, result: iff_symm(p, q) })
    }
  }

  for (const p of props) {
    for (const q of props) {
      for (const r of props) {
        results.push({ name: `and_assoc(${p},${q},${r})`, result: and_assoc(p, q, r) })
        results.push({ name: `or_assoc(${p},${q},${r})`, result: or_assoc(p, q, r) })
        results.push({ name: `iff_trans(${p},${q},${r})`, result: iff_trans(p, q, r) })
        results.push({ name: `implies_trans(${p},${q},${r})`, result: implies_trans(p, q, r) })
      }
    }
  }

  results.push({ name: 'not_true', result: not_true() })
  results.push({ name: 'not_false', result: not_false() })

  return results
}
