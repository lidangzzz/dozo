/**
 * Fin type (finite naturals), inspired by mathlib4's Data.Fin.Basic
 * Fin n is the type of natural numbers less than n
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

export function createFinEnv(): Environment {
  const env = Environment.empty()

  // Fin : Nat -> Type
  env.axiom('Fin', ePi(eConst('Nat'), eSort(lvlSucc(lvlZero))))

  // Fin.mk : (n : Nat) -> (i : Nat) -> i < n -> Fin n
  env.define('Fin.mk',
    ePi(eConst('Nat'),
      ePi(eConst('Nat'),
        ePi(eApp(eApp(eConst('LT'), eVar(0)), eVar(1)), eApp(eConst('Fin'), eVar(2))))),
    eLam(eConst('Nat'),
      eLam(eConst('Nat'),
        eLam(eApp(eApp(eConst('LT'), eVar(0)), eVar(1)), eVar(1))))
  )

  // Fin.val : Fin n -> Nat
  env.define('Fin.val',
    ePi(eConst('Nat'),
      ePi(eApp(eConst('Fin'), eVar(0)), eConst('Nat'))),
    eLam(eConst('Nat'),
      eLam(eApp(eConst('Fin'), eVar(0)), eVar(0)))
  )

  return env
}

// ============================================================================
// Fin Operations (Runtime)
// ============================================================================

export type Fin = { val: number; bound: number }

export function finMk(n: number, i: number): Fin {
  if (i < 0 || i >= n) {
    throw new Error(`Fin.mk: ${i} is not less than ${n}`)
  }
  return { val: i, bound: n }
}

export function finVal(f: Fin): number {
  return f.val
}

export function finBound(f: Fin): number {
  return f.bound
}

export function finAdd(f1: Fin, f2: Fin): Fin {
  if (f1.bound !== f2.bound) {
    throw new Error('Fin.add: bounds must be equal')
  }
  const newVal = (f1.val + f2.val) % f1.bound
  return { val: newVal, bound: f1.bound }
}

export function finSub(f1: Fin, f2: Fin): Fin {
  if (f1.bound !== f2.bound) {
    throw new Error('Fin.sub: bounds must be equal')
  }
  const newVal = (f1.val - f2.val + f1.bound) % f1.bound
  return { val: newVal, bound: f1.bound }
}

export function finMul(f1: Fin, f2: Fin): Fin {
  if (f1.bound !== f2.bound) {
    throw new Error('Fin.mul: bounds must be equal')
  }
  const newVal = (f1.val * f2.val) % f1.bound
  return { val: newVal, bound: f1.bound }
}

export function finNeg(f: Fin): Fin {
  const newVal = f.val === 0 ? 0 : f.bound - f.val
  return { val: newVal, bound: f.bound }
}

export function finCompare(f1: Fin, f2: Fin): -1 | 0 | 1 {
  if (f1.val < f2.val) return -1
  if (f1.val > f2.val) return 1
  return 0
}

export function finEq(f1: Fin, f2: Fin): boolean {
  return f1.val === f2.val && f1.bound === f2.bound
}

export function finLe(f1: Fin, f2: Fin): boolean {
  return f1.val <= f2.val
}

export function finLt(f1: Fin, f2: Fin): boolean {
  return f1.val < f2.val
}

export function finMod(n: number, f: Fin): Fin {
  if (n <= 0) throw new Error('Fin.mod: modulus must be positive')
  const newVal = f.val % n
  return { val: newVal, bound: n }
}

export function finCastLT(f: Fin, newBound: number): Fin | null {
  if (f.val < newBound) {
    return { val: f.val, bound: newBound }
  }
  return null
}

export function finSucc(f: Fin): Fin {
  if (f.val + 1 >= f.bound) {
    throw new Error('Fin.succ: overflow')
  }
  return { val: f.val + 1, bound: f.bound }
}

export function finPred(f: Fin): Fin {
  if (f.val === 0) {
    throw new Error('Fin.pred: underflow')
  }
  return { val: f.val - 1, bound: f.bound }
}

export function finLast(n: number): Fin {
  if (n <= 0) throw new Error('Fin.last: n must be positive')
  return { val: n - 1, bound: n }
}

export function finRange(n: number): Fin[] {
  const result: Fin[] = []
  for (let i = 0; i < n; i++) {
    result.push({ val: i, bound: n })
  }
  return result
}

// ============================================================================
// Theorems
// ============================================================================

export function val_mk(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true // skip invalid
  return finVal(finMk(n, i)) === i
}

export function add_comm(n: number, i: number, j: number): boolean {
  if (i < 0 || i >= n || j < 0 || j >= n) return true
  const f1 = finMk(n, i)
  const f2 = finMk(n, j)
  return finEq(finAdd(f1, f2), finAdd(f2, f1))
}

export function add_zero(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  const zero = finMk(n, 0)
  return finEq(finAdd(f, zero), f)
}

export function zero_add(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  const zero = finMk(n, 0)
  return finEq(finAdd(zero, f), f)
}

export function add_neg_cancel(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  const zero = finMk(n, 0)
  return finEq(finAdd(f, finNeg(f)), zero)
}

export function neg_neg(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  return finEq(finNeg(finNeg(f)), f)
}

export function mul_comm(n: number, i: number, j: number): boolean {
  if (i < 0 || i >= n || j < 0 || j >= n) return true
  const f1 = finMk(n, i)
  const f2 = finMk(n, j)
  return finEq(finMul(f1, f2), finMul(f2, f1))
}

export function mul_one(n: number, i: number): boolean {
  if (i < 0 || i >= n || n < 2) return true
  const f = finMk(n, i)
  const one = finMk(n, 1)
  return finEq(finMul(f, one), f)
}

export function one_mul(n: number, i: number): boolean {
  if (i < 0 || i >= n || n < 2) return true
  const f = finMk(n, i)
  const one = finMk(n, 1)
  return finEq(finMul(one, f), f)
}

export function mul_zero(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  const zero = finMk(n, 0)
  return finEq(finMul(f, zero), zero)
}

export function zero_mul(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  const zero = finMk(n, 0)
  return finEq(finMul(zero, f), zero)
}

export function le_refl(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  return finLe(f, f)
}

export function lt_irrefl(n: number, i: number): boolean {
  if (i < 0 || i >= n) return true
  const f = finMk(n, i)
  return !finLt(f, f)
}

export function lt_trans(n: number, i: number, j: number, k: number): boolean {
  if (i < 0 || i >= n || j < 0 || j >= n || k < 0 || k >= n) return true
  const fi = finMk(n, i)
  const fj = finMk(n, j)
  const fk = finMk(n, k)
  if (finLt(fi, fj) && finLt(fj, fk)) {
    return finLt(fi, fk)
  }
  return true
}

export function range_len(n: number): boolean {
  return finRange(n).length === n
}

export function range_vals(n: number): boolean {
  const range = finRange(n)
  for (let i = 0; i < n; i++) {
    if (range[i].val !== i) return false
  }
  return true
}

export function last_val(n: number): boolean {
  if (n <= 0) return true
  return finVal(finLast(n)) === n - 1
}

export function runFinTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Test with Fin 5
  const n = 5

  for (let i = 0; i < n; i++) {
    results.push({ name: `val_mk(${i})`, result: val_mk(n, i) })
    results.push({ name: `add_zero(${i})`, result: add_zero(n, i) })
    results.push({ name: `zero_add(${i})`, result: zero_add(n, i) })
    results.push({ name: `add_neg_cancel(${i})`, result: add_neg_cancel(n, i) })
    results.push({ name: `neg_neg(${i})`, result: neg_neg(n, i) })
    results.push({ name: `mul_zero(${i})`, result: mul_zero(n, i) })
    results.push({ name: `zero_mul(${i})`, result: zero_mul(n, i) })
    results.push({ name: `le_refl(${i})`, result: le_refl(n, i) })
    results.push({ name: `lt_irrefl(${i})`, result: lt_irrefl(n, i) })
    if (n >= 2) {
      results.push({ name: `mul_one(${i})`, result: mul_one(n, i) })
      results.push({ name: `one_mul(${i})`, result: one_mul(n, i) })
    }
  }

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      results.push({ name: `add_comm(${i},${j})`, result: add_comm(n, i, j) })
      results.push({ name: `mul_comm(${i},${j})`, result: mul_comm(n, i, j) })
      for (let k = 0; k < n; k++) {
        results.push({ name: `lt_trans(${i},${j},${k})`, result: lt_trans(n, i, j, k) })
      }
    }
  }

  results.push({ name: `range_len(${n})`, result: range_len(n) })
  results.push({ name: `range_vals(${n})`, result: range_vals(n) })
  results.push({ name: `last_val(${n})`, result: last_val(n) })

  return results
}
