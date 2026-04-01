/**
 * Algebra structures, inspired by mathlib4's Algebra.Group.Basic and Algebra.Ring.Basic
 * Includes: Magma, Semigroup, Monoid, Group, Ring, Field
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
// Environment Setup
// ============================================================================

export function createAlgebraEnv(): Environment {
  const env = Environment.empty()

  // Type constructor for carrier type
  env.axiom('Carrier', eSort(lvlSucc(lvlZero)))

  // Binary operation
  env.define('op', ePi(eConst('Carrier'), ePi(eConst('Carrier'), eConst('Carrier'))),
    eLam(eConst('Carrier'), eLam(eConst('Carrier'), eVar(0)))
  )

  // Identity element
  env.define('e', eConst('Carrier'), eConst('Carrier.e'))

  // Inverse
  env.define('inv', ePi(eConst('Carrier'), eConst('Carrier')),
    eLam(eConst('Carrier'), eVar(0))
  )

  return env
}

// ============================================================================
// Magma (just a binary operation)
// ============================================================================

export interface Magma<A> {
  op: (a: A, b: A) => A
}

export function magma<A>(op: (a: A, b: A) => A): Magma<A> {
  return { op }
}

// ============================================================================
// Semigroup (associative operation)
// ============================================================================

export interface Semigroup<A> extends Magma<A> {
  // op is associative: (a · b) · c = a · (b · c)
}

export function semigroup<A>(op: (a: A, b: A) => A): Semigroup<A> {
  return { op }
}

export function assoc<A>(sg: Semigroup<A>, a: A, b: A, c: A): boolean {
  return sg.op(sg.op(a, b), c) === sg.op(a, sg.op(b, c))
}

// ============================================================================
// Monoid (semigroup with identity)
// ============================================================================

export interface Monoid<A> extends Semigroup<A> {
  e: A
  // left_identity: e · a = a
  // right_identity: a · e = a
}

export function monoid<A>(op: (a: A, b: A) => A, e: A): Monoid<A> {
  return { op, e }
}

export function leftIdentity<A>(m: Monoid<A>, a: A): boolean {
  return m.op(m.e, a) === a
}

export function rightIdentity<A>(m: Monoid<A>, a: A): boolean {
  return m.op(a, m.e) === a
}

export function identity<A>(m: Monoid<A>, a: A): boolean {
  return leftIdentity(m, a) && rightIdentity(m, a)
}

// ============================================================================
// CommutativeMonoid (monoid with commutative operation)
// ============================================================================

export interface CommutativeMonoid<A> extends Monoid<A> {
  // op is commutative: a · b = b · a
}

export function commutativeMonoid<A>(op: (a: A, b: A) => A, e: A): CommutativeMonoid<A> {
  return { op, e }
}

export function comm<A>(m: CommutativeMonoid<A>, a: A, b: A): boolean {
  return m.op(a, b) === m.op(b, a)
}

// ============================================================================
// Group (monoid with inverses)
// ============================================================================

export interface Group<A> extends Monoid<A> {
  inv: (a: A) => A
  // left_inverse: inv(a) · a = e
  // right_inverse: a · inv(a) = e
}

export function group<A>(op: (a: A, b: A) => A, e: A, inv: (a: A) => A): Group<A> {
  return { op, e, inv }
}

export function leftInverse<A>(g: Group<A>, a: A): boolean {
  return g.op(g.inv(a), a) === g.e
}

export function rightInverse<A>(g: Group<A>, a: A): boolean {
  return g.op(a, g.inv(a)) === g.e
}

export function inverse<A>(g: Group<A>, a: A): boolean {
  return leftInverse(g, a) && rightInverse(g, a)
}

export function invInv<A>(g: Group<A>, a: A): boolean {
  return g.inv(g.inv(a)) === a
}

export function invIdentity<A>(g: Group<A>): boolean {
  return g.inv(g.e) === g.e
}

// ============================================================================
// AbelianGroup (commutative group)
// ============================================================================

export interface AbelianGroup<A> extends Group<A> {
  // op is commutative
}

export function abelianGroup<A>(op: (a: A, b: A) => A, e: A, inv: (a: A) => A): AbelianGroup<A> {
  return { op, e, inv }
}

// ============================================================================
// Ring (two operations: + with additive group, * with multiplicative monoid)
// ============================================================================

export interface Ring<A> {
  add: (a: A, b: A) => A
  zero: A
  neg: (a: A) => A
  mul: (a: A, b: A) => A
  one: A
  // distributivity: a * (b + c) = a * b + a * c
  //                 (a + b) * c = a * c + b * c
}

export function ring<A>(
  add: (a: A, b: A) => A,
  zero: A,
  neg: (a: A) => A,
  mul: (a: A, b: A) => A,
  one: A
): Ring<A> {
  return { add, zero, neg, mul, one }
}

export function addAssoc<A>(r: Ring<A>, a: A, b: A, c: A): boolean {
  return r.add(r.add(a, b), c) === r.add(a, r.add(b, c))
}

export function addComm<A>(r: Ring<A>, a: A, b: A): boolean {
  return r.add(a, b) === r.add(b, a)
}

export function addZero<A>(r: Ring<A>, a: A): boolean {
  return r.add(r.zero, a) === a && r.add(a, r.zero) === a
}

export function addNeg<A>(r: Ring<A>, a: A): boolean {
  return r.add(a, r.neg(a)) === r.zero && r.add(r.neg(a), a) === r.zero
}

export function mulAssoc<A>(r: Ring<A>, a: A, b: A, c: A): boolean {
  return r.mul(r.mul(a, b), c) === r.mul(a, r.mul(b, c))
}

export function mulOne<A>(r: Ring<A>, a: A): boolean {
  return r.mul(r.one, a) === a && r.mul(a, r.one) === a
}

export function leftDistrib<A>(r: Ring<A>, a: A, b: A, c: A): boolean {
  return r.mul(a, r.add(b, c)) === r.add(r.mul(a, b), r.mul(a, c))
}

export function rightDistrib<A>(r: Ring<A>, a: A, b: A, c: A): boolean {
  return r.mul(r.add(a, b), c) === r.add(r.mul(a, c), r.mul(b, c))
}

export function distrib<A>(r: Ring<A>, a: A, b: A, c: A): boolean {
  return leftDistrib(r, a, b, c) && rightDistrib(r, a, b, c)
}

export function mulZero<A>(r: Ring<A>, a: A): boolean {
  return r.mul(a, r.zero) === r.zero && r.mul(r.zero, a) === r.zero
}

export function negOne<A>(r: Ring<A>, a: A): boolean {
  return r.neg(a) === r.mul(r.neg(r.one), a)
}

// ============================================================================
// CommutativeRing (ring with commutative multiplication)
// ============================================================================

export interface CommutativeRing<A> extends Ring<A> {
  // mul is commutative
}

export function commutativeRing<A>(
  add: (a: A, b: A) => A,
  zero: A,
  neg: (a: A) => A,
  mul: (a: A, b: A) => A,
  one: A
): CommutativeRing<A> {
  return { add, zero, neg, mul, one }
}

export function mulComm<A>(r: CommutativeRing<A>, a: A, b: A): boolean {
  return r.mul(a, b) === r.mul(b, a)
}

// ============================================================================
// Field (commutative ring with multiplicative inverses for non-zero elements)
// ============================================================================

export interface Field<A> extends CommutativeRing<A> {
  inv: (a: A) => A
  // For a ≠ 0: a * inv(a) = 1
}

export function field<A>(
  add: (a: A, b: A) => A,
  zero: A,
  neg: (a: A) => A,
  mul: (a: A, b: A) => A,
  one: A,
  inv: (a: A) => A
): Field<A> {
  return { add, zero, neg, mul, one, inv }
}

export function mulInv<A>(f: Field<A>, a: A, isZero: (a: A) => boolean): boolean {
  if (isZero(a)) return true // Skip zero
  return f.mul(a, f.inv(a)) === f.one && f.mul(f.inv(a), a) === f.one
}

export function fieldInvInv<A>(f: Field<A>, a: A, isZero: (a: A) => boolean): boolean {
  if (isZero(a)) return true
  return f.inv(f.inv(a)) === a
}

export function invOne<A>(f: Field<A>): boolean {
  return f.inv(f.one) === f.one
}

export function divMul<A>(f: Field<A>, a: A, b: A, isZero: (a: A) => boolean): boolean {
  if (isZero(b)) return true
  return f.mul(f.mul(a, f.inv(b)), b) === a
}

// ============================================================================
// Concrete Instances
// ============================================================================

// Natural numbers under addition form a CommutativeMonoid
export const natAddMonoid: CommutativeMonoid<number> = commutativeMonoid(
  (a, b) => a + b,
  0
)

// Integers under addition form an AbelianGroup
export const intAddGroup: AbelianGroup<number> = abelianGroup(
  (a, b) => a + b,
  0,
  (a) => -a
)

// Integers under addition and multiplication form a CommutativeRing
export const intRing: CommutativeRing<number> = commutativeRing(
  (a, b) => a + b,
  0,
  (a) => -a,
  (a, b) => a * b,
  1
)

// Rationals under addition and multiplication form a Field
export const rationalField: Field<number> = field(
  (a, b) => a + b,
  0,
  (a) => -a,
  (a, b) => a * b,
  1,
  (a) => 1 / a
)

// ============================================================================
// Theorems
// ============================================================================

export function runAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Test natAddMonoid
  results.push({ name: 'nat_assoc(1,2,3)', result: assoc(natAddMonoid, 1, 2, 3) })
  results.push({ name: 'nat_comm(2,3)', result: comm(natAddMonoid, 2, 3) })
  results.push({ name: 'nat_left_id(5)', result: leftIdentity(natAddMonoid, 5) })
  results.push({ name: 'nat_right_id(5)', result: rightIdentity(natAddMonoid, 5) })

  // Test intAddGroup
  results.push({ name: 'int_assoc(1,2,3)', result: assoc(intAddGroup, 1, 2, 3) })
  results.push({ name: 'int_comm(2,3)', result: comm(intAddGroup, 2, 3) })
  results.push({ name: 'int_left_id(5)', result: leftIdentity(intAddGroup, 5) })
  results.push({ name: 'int_right_id(5)', result: rightIdentity(intAddGroup, 5) })
  results.push({ name: 'int_left_inv(5)', result: leftInverse(intAddGroup, 5) })
  results.push({ name: 'int_right_inv(5)', result: rightInverse(intAddGroup, 5) })
  results.push({ name: 'int_inv_inv(5)', result: invInv(intAddGroup, 5) })
  results.push({ name: 'int_inv_id', result: invIdentity(intAddGroup) })

  // Test intRing
  results.push({ name: 'ring_add_assoc(1,2,3)', result: addAssoc(intRing, 1, 2, 3) })
  results.push({ name: 'ring_add_comm(2,3)', result: addComm(intRing, 2, 3) })
  results.push({ name: 'ring_add_zero(5)', result: addZero(intRing, 5) })
  results.push({ name: 'ring_add_neg(5)', result: addNeg(intRing, 5) })
  results.push({ name: 'ring_mul_assoc(2,3,4)', result: mulAssoc(intRing, 2, 3, 4) })
  results.push({ name: 'ring_mul_one(5)', result: mulOne(intRing, 5) })
  results.push({ name: 'ring_left_distrib(2,3,4)', result: leftDistrib(intRing, 2, 3, 4) })
  results.push({ name: 'ring_right_distrib(2,3,4)', result: rightDistrib(intRing, 2, 3, 4) })
  results.push({ name: 'ring_mul_zero(5)', result: mulZero(intRing, 5) })

  // Test rationalField
  const isZero = (a: number) => a === 0
  results.push({ name: 'field_mul_inv(2)', result: mulInv(rationalField, 2, isZero) })
  results.push({ name: 'field_mul_inv(3)', result: mulInv(rationalField, 3, isZero) })
  results.push({ name: 'field_inv_inv(2)', result: fieldInvInv(rationalField, 2, isZero) })
  results.push({ name: 'field_inv_one', result: invOne(rationalField) })

  return results
}
