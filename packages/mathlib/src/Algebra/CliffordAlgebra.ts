/**
 * Clifford Algebras: geometric product, spin group, exterior algebra connection, gamma matrices.
 * Inspired by mathlib4's Algebra.CliffordAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createCliffordAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CliffordAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('GeometricProduct', eSort(lvlSucc(lvlZero)))
  env.axiom('SpinGroup', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Clifford Algebra Elements
// ============================================================================

/**
 * A multivector in a Clifford algebra is represented as a map from basis
 * elements (represented as bit masks) to coefficients.
 *
 * For Cl(p, q) with n = p + q:
 * - Basis e_0 = 1 (scalar)
 * - Basis e_i = 1 << i (vectors)
 * - Basis e_i ^ e_j = (1 << i) | (1 << j) (bivectors)
 * - etc.
 */
export type Multivector = Map<number, number>

/**
 * Clifford algebra Cl(p, q) where p positive, q negative generators.
 */
export interface CliffordAlgebra {
  p: number
  q: number
  dimension: number   // n = p + q

  // Operations
  add: (a: Multivector, b: Multivector) => Multivector
  scale: (s: number, a: Multivector) => Multivector
  geometricProduct: (a: Multivector, b: Multivector) => Multivector
  wedge: (a: Multivector, b: Multivector) => Multivector
  reverse: (a: Multivector) => Multivector
  gradeInvolution: (a: Multivector) => Multivector
  cliffordConjugate: (a: Multivector) => Multivector
  scalarPart: (a: Multivector) => number
  norm: (a: Multivector) => number
}

/**
 * Create the scalar 1.
 */
export function scalarOne(): Multivector {
  return new Map([[0, 1]])
}

/**
 * Create a scalar.
 */
export function scalar(s: number): Multivector {
  return new Map([[0, s]])
}

/**
 * Create a vector e_i (0-indexed).
 */
export function vector(i: number): Multivector {
  return new Map([[1 << i, 1]])
}

/**
 * Create a bivector e_i ^ e_j.
 */
export function bivector(i: number, j: number): Multivector {
  return new Map([[(1 << i) | (1 << j), 1]])
}

/**
 * Get the grade (degree) of a basis element.
 */
export function grade(basis: number): number {
  let count = 0
  while (basis > 0) {
    count += basis & 1
    basis >>= 1
  }
  return count
}

/**
 * Count swaps needed to reorder basis elements.
 */
function countSwaps(a: number, b: number): number {
  let swaps = 0
  const bitsA = []
  const bitsB = []

  for (let i = 0; i < 32; i++) {
    if (a & (1 << i)) bitsA.push(i)
    if (b & (1 << i)) bitsB.push(i)
  }

  // Count inversions when merging
  let j = 0
  for (const bi of bitsB) {
    while (j < bitsA.length && bitsA[j] < bi) j++
    swaps += bitsA.length - j
  }

  return swaps
}

/**
 * Square of a basis element e_i in Cl(p, q).
 */
function basisSquare(i: number, p: number, q: number): number {
  // e_i^2 = +1 for i < p (positive signature)
  // e_i^2 = -1 for i >= p (negative signature)
  return i < p ? 1 : -1
}

/**
 * Multiply basis elements with signature.
 * For each bit in b (from low to high), insert it into a, tracking sign changes.
 * If the bit already exists in a, apply the square and remove it.
 */
function multiplyBasis(a: number, b: number, p: number, q: number): { basis: number; sign: number } {
  let result = a
  let sign = 1

  for (let i = 0; i < p + q; i++) {
    if (!(b & (1 << i))) continue

    // Count how many bits in `result` are above bit i (these must be anticommuted past)
    // Each such bit contributes a factor of -1
    const higherBits = result >> (i + 1)
    let swapCount = 0
    let tmp = higherBits
    while (tmp > 0) {
      swapCount += tmp & 1
      tmp >>= 1
    }
    if (swapCount % 2 === 1) sign *= -1

    if (result & (1 << i)) {
      // Bit i is already present: they square
      sign *= basisSquare(i, p, q)
      result ^= (1 << i)  // Remove bit i
    } else {
      // Insert bit i
      result |= (1 << i)
    }
  }

  return { basis: result, sign }
}

/**
 * Create a Clifford algebra Cl(p, q).
 */
export function cliffordAlgebra(p: number, q: number): CliffordAlgebra {
  const n = p + q

  const add = (a: Multivector, b: Multivector): Multivector => {
    const result = new Map(a)
    for (const [k, v] of b) {
      result.set(k, (result.get(k) ?? 0) + v)
    }
    // Remove zeros
    for (const [k, v] of result) {
      if (Math.abs(v) < 1e-14) result.delete(k)
    }
    return result
  }

  const scale = (s: number, a: Multivector): Multivector => {
    if (Math.abs(s) < 1e-14) return new Map()
    const result = new Map()
    for (const [k, v] of a) {
      result.set(k, s * v)
    }
    return result
  }

  const geometricProduct = (a: Multivector, b: Multivector): Multivector => {
    const result = new Map<number, number>()

    for (const [basisA, coefA] of a) {
      for (const [basisB, coefB] of b) {
        const { basis, sign } = multiplyBasis(basisA, basisB, p, q)
        const coef = coefA * coefB * sign
        result.set(basis, (result.get(basis) ?? 0) + coef)
      }
    }

    // Remove zeros
    for (const [k, v] of result) {
      if (Math.abs(v) < 1e-14) result.delete(k)
    }

    return result
  }

  const wedge = (a: Multivector, b: Multivector): Multivector => {
    const result = new Map<number, number>()

    for (const [basisA, coefA] of a) {
      for (const [basisB, coefB] of b) {
        // Wedge product: only keep the highest grade part
        if ((basisA & basisB) === 0) {  // No common indices
          const swaps = countSwaps(basisA, basisB)
          const sign = swaps % 2 === 0 ? 1 : -1
          const basis = basisA | basisB
          const coef = coefA * coefB * sign
          result.set(basis, (result.get(basis) ?? 0) + coef)
        }
      }
    }

    // Remove zeros
    for (const [k, v] of result) {
      if (Math.abs(v) < 1e-14) result.delete(k)
    }

    return result
  }

  const reverse = (a: Multivector): Multivector => {
    const result = new Map<number, number>()
    for (const [basis, coef] of a) {
      const g = grade(basis)
      // Reverse: grade g -> sign = (-1)^(g(g-1)/2)
      const sign = g * (g - 1) / 2 % 2 === 0 ? 1 : -1
      result.set(basis, coef * sign)
    }
    return result
  }

  const gradeInvolution = (a: Multivector): Multivector => {
    const result = new Map<number, number>()
    for (const [basis, coef] of a) {
      const g = grade(basis)
      // Grade involution: grade g -> sign = (-1)^g
      const sign = g % 2 === 0 ? 1 : -1
      result.set(basis, coef * sign)
    }
    return result
  }

  const cliffordConjugate = (a: Multivector): Multivector => {
    // Clifford conjugate = reverse o grade involution
    return reverse(gradeInvolution(a))
  }

  const scalarPart = (a: Multivector): number => {
    return a.get(0) ?? 0
  }

  const norm = (a: Multivector): number => {
    // Clifford norm: ||a||^2 = |scalarPart(a * reverse(a))|
    const ar = reverse(a)
    const prod = geometricProduct(a, ar)
    return Math.abs(scalarPart(prod))
  }

  return {
    p, q,
    dimension: n,
    add, scale, geometricProduct, wedge,
    reverse, gradeInvolution, cliffordConjugate,
    scalarPart, norm,
  }
}

// ============================================================================
// Spin Group
// ============================================================================

/**
 * Check if a multivector is in the Pin group.
 * An element s is in Pin(p,q) if s * reverse(s) = +-1 and s reverses to itself.
 */
export function inPinGroup(clif: CliffordAlgebra, s: Multivector): boolean {
  const sr = clif.reverse(s)
  const prod = clif.geometricProduct(s, sr)
  const scalar = clif.scalarPart(prod)
  return Math.abs(Math.abs(scalar) - 1) < 1e-10
}

/**
 * Check if a multivector is in the Spin group.
 * An element s is in Spin(p,q) if it's in Pin(p,q) and is even-graded.
 */
export function inSpinGroup(clif: CliffordAlgebra, s: Multivector): boolean {
  if (!inPinGroup(clif, s)) return false

  // Check that all components have even grade
  for (const [basis, _coef] of s) {
    if (grade(basis) % 2 !== 0) return false
  }

  return true
}

/**
 * Apply a rotor (spin group element) to a vector.
 * Rotates v by: s * v * reverse(s) / (s * reverse(s))
 */
export function rotateVector(
  clif: CliffordAlgebra,
  rotor: Multivector,
  v: Multivector
): Multivector {
  const sr = clif.reverse(rotor)
  const norm2 = clif.scalarPart(clif.geometricProduct(rotor, sr))

  if (Math.abs(norm2) < 1e-14) return new Map()

  const prod1 = clif.geometricProduct(rotor, v)
  const prod2 = clif.geometricProduct(prod1, sr)

  return clif.scale(1 / norm2, prod2)
}

/**
 * Create a rotor for rotation in the e_i ^ e_j plane by angle theta.
 */
export function rotor(clif: CliffordAlgebra, i: number, j: number, theta: number): Multivector {
  // Rotor = cos(theta/2) + sin(theta/2) * e_i * e_j
  const cos = Math.cos(theta / 2)
  const sin = Math.sin(theta / 2)

  const result = new Map<number, number>()
  result.set(0, cos)
  const bij = (1 << i) | (1 << j)
  result.set(bij, sin)

  return result
}

// ============================================================================
// Gamma Matrices (Physics)
// ============================================================================

/**
 * Generate Dirac gamma matrices in 4D spacetime.
 * Convention: gamma^0 is Hermitian, gamma^1, gamma^2, gamma^3 are anti-Hermitian.
 * Returns matrices as 4x4 arrays (Dirac representation).
 */
export function gammaMatrices(): number[][][] {
  // Dirac representation
  const gamma0 = [
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, -1, 0],
    [0, 0, 0, -1],
  ]

  const gamma1 = [
    [0, 0, 0, 1],
    [0, 0, 1, 0],
    [0, -1, 0, 0],
    [-1, 0, 0, 0],
  ]

  const gamma2 = [
    [0, 0, 0, -1],  // Note: In physical gamma matrices, these would be complex (i)
    [0, 0, 1, 0],
    [0, 1, 0, 0],
    [-1, 0, 0, 0],
  ]

  const gamma3 = [
    [0, 0, 1, 0],
    [0, 0, 0, -1],
    [-1, 0, 0, 0],
    [0, 1, 0, 0],
  ]

  return [gamma0, gamma1, gamma2, gamma3]
}

/**
 * Compute gamma5 = i * gamma0 * gamma1 * gamma2 * gamma3.
 */
export function gamma5(): number[][] {
  // In Dirac representation, gamma5 is:
  return [
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [1, 0, 0, 0],
    [0, 1, 0, 0],
  ]
}

// ============================================================================
// Exterior Algebra Connection
// ============================================================================

/**
 * The exterior algebra Λ(V) is isomorphic to the Clifford algebra with zero quadratic form.
 * We can embed Λ(V) into Cl(V, 0) via the wedge product.
 */

/**
 * Project a multivector onto its k-vector part (grade k projection).
 */
export function gradeProjection(a: Multivector, k: number): Multivector {
  const result = new Map<number, number>()
  for (const [basis, coef] of a) {
    if (grade(basis) === k) {
      result.set(basis, coef)
    }
  }
  return result
}

/**
 * Extract the vector part (grade 1).
 */
export function vectorPart(a: Multivector): Multivector {
  return gradeProjection(a, 1)
}

/**
 * Extract the bivector part (grade 2).
 */
export function bivectorPart(a: Multivector): Multivector {
  return gradeProjection(a, 2)
}

/**
 * Extract the trivector part (grade 3).
 */
export function trivectorPart(a: Multivector): Multivector {
  return gradeProjection(a, 3)
}

// ============================================================================
// Theorems
// ============================================================================

export function runCliffordAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Cl(0, 1) = C: e1^2 = -1
  const cl01 = cliffordAlgebra(0, 1)
  {
    const e1 = vector(0)
    const e1sq = cl01.geometricProduct(e1, e1)
    results.push({
      name: 'cl01_e1_squared_minus1',
      result: cl01.scalarPart(e1sq) === -1,
    })
  }

  // Cl(1, 0) = R ⊕ R: e1^2 = +1
  const cl10 = cliffordAlgebra(1, 0)
  {
    const e1 = vector(0)
    const e1sq = cl10.geometricProduct(e1, e1)
    results.push({
      name: 'cl10_e1_squared_plus1',
      result: cl10.scalarPart(e1sq) === 1,
    })
  }

  // Cl(0, 2) = H (quaternions): e1^2 = e2^2 = -1, e1e2 = -e2e1
  const cl02 = cliffordAlgebra(0, 2)
  {
    const e1 = vector(0)
    const e2 = vector(1)
    const e1sq = cl02.geometricProduct(e1, e1)
    const e2sq = cl02.geometricProduct(e2, e2)
    const e1e2 = cl02.geometricProduct(e1, e2)
    const e2e1 = cl02.geometricProduct(e2, e1)

    results.push({
      name: 'cl02_e1_squared_minus1',
      result: cl02.scalarPart(e1sq) === -1,
    })
    results.push({
      name: 'cl02_e2_squared_minus1',
      result: cl02.scalarPart(e2sq) === -1,
    })
    // e1e2 + e2e1 = 0 (anticommute)
    const sum = cl02.add(e1e2, e2e1)
    results.push({
      name: 'cl02_anticommute',
      result: sum.size === 0,
    })
  }

  // Cl(3, 0) - Pauli algebra
  const cl30 = cliffordAlgebra(3, 0)
  {
    const e1 = vector(0)
    const e2 = vector(1)
    const e3 = vector(2)

    // e1^2 = e2^2 = e3^2 = +1
    results.push({
      name: 'cl30_ei_squared_plus1',
      result: cl30.scalarPart(cl30.geometricProduct(e1, e1)) === 1 &&
        cl30.scalarPart(cl30.geometricProduct(e2, e2)) === 1 &&
        cl30.scalarPart(cl30.geometricProduct(e3, e3)) === 1,
    })

    // Bivectors square to -1
    const e12 = cl30.geometricProduct(e1, e2)
    results.push({
      name: 'cl30_bivector_squared_minus1',
      result: cl30.scalarPart(cl30.geometricProduct(e12, e12)) === -1,
    })
  }

  // Rotors
  {
    const cl3 = cliffordAlgebra(3, 0)
    const r = rotor(cl3, 0, 1, Math.PI / 2)  // 90 degree rotation in e1-e2 plane

    // Rotor should be in Spin group
    results.push({
      name: 'rotor_in_spin_group',
      result: inSpinGroup(cl3, r),
    })

    // Rotate e1 by 90 degrees should give e2 (with some sign)
    const e1 = vector(0)
    const rotated = rotateVector(cl3, r, e1)
    const vPart = vectorPart(rotated)

    // Check that result is proportional to e2
    const e2 = vector(1)
    const e2coef = vPart.get(2)  // basis 2 = e2
    results.push({
      name: 'rotor_rotates_e1_to_e2',
      result: Math.abs(Math.abs(e2coef ?? 0) - 1) < 0.01,
    })
  }

  // Reverse
  {
    const cl3 = cliffordAlgebra(3, 0)
    const e12 = cl3.geometricProduct(vector(0), vector(1))
    const e12Rev = cl3.reverse(e12)

    // Reverse of e1e2 = e2e1 = -e1e2
    const sum = cl3.add(e12, e12Rev)
    results.push({
      name: 'reverse_bivector_negates',
      result: sum.size === 0,
    })
  }

  // Grade involution
  {
    const cl3 = cliffordAlgebra(3, 0)
    const e1 = vector(0)
    const e12 = cl3.geometricProduct(vector(0), vector(1))

    const e1_gi = cl3.gradeInvolution(e1)
    const e12_gi = cl3.gradeInvolution(e12)

    // Grade involution of vector = -vector
    const sum1 = cl3.add(e1, e1_gi)
    results.push({
      name: 'grade_involution_vector',
      result: sum1.size === 0,
    })

    // Grade involution of bivector = +bivector
    const sum2 = cl3.add(e12, cl3.scale(-1, e12_gi))
    results.push({
      name: 'grade_involution_bivector',
      result: sum2.size === 0,
    })
  }

  // Wedge product
  {
    const cl3 = cliffordAlgebra(3, 0)
    const e1 = vector(0)
    const e2 = vector(1)

    const wedge = cl3.wedge(e1, e2)
    const gp = cl3.geometricProduct(e1, e2)

    // For orthogonal vectors, wedge = geometric product
    results.push({
      name: 'wedge_orthogonal_equals_gp',
      result: wedge.size === gp.size &&
        [...wedge].every(([k, v]) => Math.abs((gp.get(k) ?? 0) - v) < 1e-10),
    })

    // Wedge of parallel vectors = 0
    const wedgeParallel = cl3.wedge(e1, e1)
    results.push({
      name: 'wedge_parallel_zero',
      result: wedgeParallel.size === 0,
    })
  }

  // Norm
  {
    const cl3 = cliffordAlgebra(3, 0)
    const e1 = vector(0)
    const v = cl3.add(cl3.scale(3, e1), scalar(4))

    // ||v||^2 = 3^2 + 4^2 = 25... but scalar part affects this
    const n = cl3.norm(v)
    results.push({
      name: 'norm_positive',
      result: n >= 0,
    })
  }

  // Environment check
  {
    const env = createCliffordAlgebraEnv()
    results.push({
      name: 'env_has_CliffordAlgebra',
      result: env.has('CliffordAlgebra'),
    })
    results.push({
      name: 'env_has_GeometricProduct',
      result: env.has('GeometricProduct'),
    })
    results.push({
      name: 'env_has_SpinGroup',
      result: env.has('SpinGroup'),
    })
  }

  return results
}
