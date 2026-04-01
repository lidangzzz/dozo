/**
 * Semilinear Maps: Conjugate-linear maps, sesquilinear forms
 * Inspired by mathlib4's Analysis.Semilinear*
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

export function createSemilinearMapsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SemilinearMap', eSort(lvlSucc(lvlZero)))
  env.axiom('SesquilinearForm', eSort(lvlSucc(lvlZero)))
  env.axiom('HermitianForm', eSort(lvlSucc(lvlZero)))
  env.axiom('ConjugateLinear', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Complex Conjugate Operations
// ============================================================================

/**
 * Complex conjugate
 */
export function conj(z: { re: number; im: number }): { re: number; im: number } {
  return { re: z.re, im: -z.im }
}

/**
 * Complex multiplication
 */
export function complexMul(
  a: { re: number; im: number },
  b: { re: number; im: number }
): { re: number; im: number } {
  return {
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re
  }
}

/**
 * Complex addition
 */
export function complexAdd(
  a: { re: number; im: number },
  b: { re: number; im: number }
): { re: number; im: number } {
  return { re: a.re + b.re, im: a.im + b.im }
}

/**
 * Complex scalar multiplication
 */
export function complexScale(
  r: number,
  z: { re: number; im: number }
): { re: number; im: number } {
  return { re: r * z.re, im: r * z.im }
}

/**
 * Complex absolute value
 */
export function complexAbs(z: { re: number; im: number }): number {
  return Math.sqrt(z.re * z.re + z.im * z.im)
}

/**
 * Complex inner product (conjugate-linear in first argument)
 */
export function complexInner(
  a: { re: number; im: number },
  b: { re: number; im: number }
): { re: number; im: number } {
  return complexMul(conj(a), b)
}

// ============================================================================
// Conjugate-Linear Maps
// ============================================================================

/**
 * A conjugate-linear map T satisfies:
 * T(αx + βy) = conj(α)T(x) + conj(β)T(y)
 */
export interface ConjugateLinearMap {
  domain: number
  codomain: number
  apply: (v: { re: number; im: number }[]) => { re: number; im: number }[]
}

/**
 * Create a conjugate-linear map from a matrix
 */
export function conjugateLinearMap(
  matrix: { re: number; im: number }[][]
): ConjugateLinearMap {
  const m = matrix.length
  const n = matrix[0]?.length ?? 0

  return {
    domain: n,
    codomain: m,
    apply: (v: { re: number; im: number }[]) => {
      if (v.length !== n) throw new Error('Dimension mismatch')

      const result: { re: number; im: number }[] = []
      for (let i = 0; i < m; i++) {
        let sum = { re: 0, im: 0 }
        for (let j = 0; j < n; j++) {
          // Apply conjugate to input component, then multiply
          const term = complexMul(matrix[i][j], conj(v[j]))
          sum = complexAdd(sum, term)
        }
        result.push(sum)
      }
      return result
    }
  }
}

/**
 * Check if a map is conjugate-linear
 */
export function isConjugateLinear(
  map: (v: { re: number; im: number }[]) => { re: number; im: number }[],
  dim: number,
  tolerance: number = 1e-10
): boolean {
  // Test T(αx + βy) = conj(α)T(x) + conj(β)T(y)
  const generateComplex = () => ({
    re: Math.random() * 2 - 1,
    im: Math.random() * 2 - 1
  })

  const x: { re: number; im: number }[] = Array(dim).fill(null).map(generateComplex)
  const y: { re: number; im: number }[] = Array(dim).fill(null).map(generateComplex)
  const alpha = generateComplex()
  const beta = generateComplex()

  // Compute αx + βy
  const linearCombo = x.map((xi, i) =>
    complexAdd(complexMul(alpha, xi), complexMul(beta, y[i]))
  )

  // T(αx + βy)
  const lhs = map(linearCombo)

  // conj(α)T(x) + conj(β)T(y)
  const tx = map(x)
  const ty = map(y)
  const rhs = tx.map((txi, i) =>
    complexAdd(complexMul(conj(alpha), txi), complexMul(conj(beta), ty[i]))
  )

  // Check equality
  for (let i = 0; i < lhs.length; i++) {
    if (complexAbs(complexAdd(lhs[i], complexScale(-1, rhs[i]))) > tolerance) {
      return false
    }
  }

  return true
}

// ============================================================================
// Sesquilinear Forms
// ============================================================================

/**
 * A sesquilinear form B satisfies:
 * B(αx + βy, z) = conj(α)B(x, z) + conj(β)B(y, z)  (conjugate-linear in first)
 * B(x, αy + βz) = αB(x, y) + βB(x, z)              (linear in second)
 */
export interface SesquilinearForm {
  dim: number
  matrix: { re: number; im: number }[][]
  apply: (v: { re: number; im: number }[], w: { re: number; im: number }[]) => { re: number; im: number }
}

/**
 * Create a sesquilinear form from a matrix
 */
export function sesquilinearForm(
  matrix: { re: number; im: number }[][]
): SesquilinearForm {
  const n = matrix.length

  return {
    dim: n,
    matrix,
    apply: (v: { re: number; im: number }[], w: { re: number; im: number }[]) => {
      if (v.length !== n || w.length !== n) throw new Error('Dimension mismatch')

      // B(v, w) = v* A w (where v* is conjugate transpose)
      let result = { re: 0, im: 0 }
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          const term = complexMul(complexMul(conj(v[i]), matrix[i][j]), w[j])
          result = complexAdd(result, term)
        }
      }
      return result
    }
  }
}

/**
 * Standard complex inner product (sesquilinear form with identity matrix)
 */
export function standardInnerProduct(
  v: { re: number; im: number }[],
  w: { re: number; im: number }[]
): { re: number; im: number } {
  let result = { re: 0, im: 0 }
  for (let i = 0; i < v.length; i++) {
    result = complexAdd(result, complexMul(conj(v[i]), w[i]))
  }
  return result
}

// ============================================================================
// Hermitian Forms
// ============================================================================

/**
 * A Hermitian form satisfies B(x, y) = conj(B(y, x))
 */
export interface HermitianForm extends SesquilinearForm {
  isHermitian: boolean
}

/**
 * Create a Hermitian form (matrix must be Hermitian: A = A*)
 */
export function hermitianForm(
  matrix: { re: number; im: number }[][]
): HermitianForm {
  const n = matrix.length

  // Check if matrix is Hermitian
  let isHermitian = true
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const diff = complexAbs(complexAdd(matrix[i][j], complexScale(-1, conj(matrix[j][i]))))
      if (diff > 1e-10) {
        isHermitian = false
        break
      }
    }
  }

  return {
    dim: n,
    matrix,
    isHermitian,
    apply: (v: { re: number; im: number }[], w: { re: number; im: number }[]) => {
      if (v.length !== n || w.length !== n) throw new Error('Dimension mismatch')

      let result = { re: 0, im: 0 }
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          const term = complexMul(complexMul(conj(v[i]), matrix[i][j]), w[j])
          result = complexAdd(result, term)
        }
      }
      return result
    }
  }
}

/**
 * Check if a form is Hermitian: B(x, y) = conj(B(y, x))
 */
export function isHermitianForm(
  form: SesquilinearForm,
  tolerance: number = 1e-10
): boolean {
  const n = form.dim
  const generateComplex = () => ({
    re: Math.random() * 2 - 1,
    im: Math.random() * 2 - 1
  })

  for (let trial = 0; trial < 10; trial++) {
    const x = Array(n).fill(null).map(generateComplex)
    const y = Array(n).fill(null).map(generateComplex)

    const bxy = form.apply(x, y)
    const byx = form.apply(y, x)
    const conjByx = conj(byx)

    if (complexAbs(complexAdd(bxy, complexScale(-1, conjByx))) > tolerance) {
      return false
    }
  }

  return true
}

/**
 * Check if a Hermitian form is positive definite
 */
export function isPositiveDefinite(
  form: SesquilinearForm,
  tolerance: number = 1e-10
): boolean {
  const n = form.dim
  const generateComplex = () => ({
    re: Math.random() * 2 - 1,
    im: Math.random() * 2 - 1
  })

  for (let trial = 0; trial < 20; trial++) {
    const x = Array(n).fill(null).map(generateComplex)

    // Check if all zeros
    const allZero = x.every(xi => Math.abs(xi.re) < tolerance && Math.abs(xi.im) < tolerance)
    if (allZero) continue

    const bxx = form.apply(x, x)
    if (bxx.re <= tolerance || Math.abs(bxx.im) > tolerance) {
      return false
    }
  }

  return true
}

// ============================================================================
// Adjoint Operators
// ============================================================================

/**
 * Compute the adjoint of a linear operator with respect to an inner product
 * T* satisfies <Tx, y> = <x, T*y>
 */
export function adjointMatrix(
  matrix: { re: number; im: number }[][]
): { re: number; im: number }[][] {
  const m = matrix.length
  const n = matrix[0]?.length ?? 0

  // Adjoint is conjugate transpose
  const adjoint: { re: number; im: number }[][] = []
  for (let j = 0; j < n; j++) {
    adjoint[j] = []
    for (let i = 0; i < m; i++) {
      adjoint[j][i] = conj(matrix[i][j])
    }
  }

  return adjoint
}

/**
 * Check if a matrix is self-adjoint (Hermitian)
 */
export function isSelfAdjoint(
  matrix: { re: number; im: number }[][],
  tolerance: number = 1e-10
): boolean {
  const adj = adjointMatrix(matrix)
  const n = matrix.length

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (complexAbs(complexAdd(matrix[i][j], complexScale(-1, adj[i][j]))) > tolerance) {
        return false
      }
    }
  }

  return true
}

/**
 * Check if a matrix is unitary
 */
export function isUnitary(
  matrix: { re: number; im: number }[][],
  tolerance: number = 1e-10
): boolean {
  const n = matrix.length
  const adj = adjointMatrix(matrix)

  // U* U = I
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      let sum = { re: 0, im: 0 }
      for (let k = 0; k < n; k++) {
        sum = complexAdd(sum, complexMul(adj[i][k], matrix[k][j]))
      }
      const expected = i === j ? { re: 1, im: 0 } : { re: 0, im: 0 }
      if (complexAbs(complexAdd(sum, complexScale(-1, expected))) > tolerance) {
        return false
      }
    }
  }

  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runSemilinearMapsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Conjugate of conjugate is identity
  {
    const z = { re: 3, im: -4 }
    const conjConj = conj(conj(z))
    results.push({
      name: 'conj_conj_identity',
      result: Math.abs(conjConj.re - z.re) < 1e-10 && Math.abs(conjConj.im - z.im) < 1e-10
    })
  }

  // 2. Standard inner product is conjugate-linear in first argument
  {
    const v = [{ re: 1, im: 2 }]
    const w = [{ re: 3, im: 4 }]
    const alpha = { re: 2, im: 0 }

    // <αv, w> = conj(α)<v, w>
    const lhs = standardInnerProduct([complexMul(alpha, v[0])], w)
    const rhs = complexMul(conj(alpha), standardInnerProduct(v, w))

    results.push({
      name: 'inner_conj_linear_first',
      result: complexAbs(complexAdd(lhs, complexScale(-1, rhs))) < 1e-10
    })
  }

  // 3. Standard inner product is linear in second argument
  {
    const v = [{ re: 1, im: 2 }]
    const w = [{ re: 3, im: 4 }]
    const alpha = { re: 2, im: 0 }

    // <v, αw> = α<v, w>
    const lhs = standardInnerProduct(v, [complexMul(alpha, w[0])])
    const rhs = complexMul(alpha, standardInnerProduct(v, w))

    results.push({
      name: 'inner_linear_second',
      result: complexAbs(complexAdd(lhs, complexScale(-1, rhs))) < 1e-10
    })
  }

  // 4. Inner product of vector with itself is real
  {
    const v = [{ re: 1, im: 2 }, { re: 3, im: 4 }]
    const vv = standardInnerProduct(v, v)
    results.push({
      name: 'inner_self_real',
      result: Math.abs(vv.im) < 1e-10 && vv.re > 0
    })
  }

  // 5. Inner product is positive definite
  {
    const v = [{ re: 1, im: 2 }, { re: 3, im: 4 }]
    const vv = standardInnerProduct(v, v)
    const norm = complexAbs({ re: 0, im: 0 }) +
                 Math.sqrt(v[0].re * v[0].re + v[0].im * v[0].im) +
                 Math.sqrt(v[1].re * v[1].re + v[1].im * v[1].im)
    results.push({
      name: 'inner_positive',
      result: vv.re > 0
    })
  }

  // 6. Adjoint of adjoint is original
  {
    const matrix = [
      [{ re: 1, im: 2 }, { re: 3, im: -1 }],
      [{ re: 0, im: 1 }, { re: 2, im: 0 }]
    ]
    const adjAdj = adjointMatrix(adjointMatrix(matrix))
    let same = true
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        if (complexAbs(complexAdd(matrix[i][j], complexScale(-1, adjAdj[i][j]))) > 1e-10) {
          same = false
        }
      }
    }
    results.push({
      name: 'adjoint_adjoint_identity',
      result: same
    })
  }

  // 7. Identity matrix is self-adjoint
  {
    const identity = [
      [{ re: 1, im: 0 }, { re: 0, im: 0 }],
      [{ re: 0, im: 0 }, { re: 1, im: 0 }]
    ]
    results.push({
      name: 'identity_self_adjoint',
      result: isSelfAdjoint(identity)
    })
  }

  // 8. Self-adjoint matrix forms Hermitian form
  {
    const hermitianMatrix = [
      [{ re: 2, im: 0 }, { re: 1, im: 1 }],
      [{ re: 1, im: -1 }, { re: 3, im: 0 }]
    ]
    const form = sesquilinearForm(hermitianMatrix)
    results.push({
      name: 'self_adjoint_hermitian_form',
      result: isHermitianForm(form)
    })
  }

  // 9. Unitary matrix check
  {
    // Rotation by 90 degrees in complex plane
    const unitary = [
      [{ re: 0, im: 1 }, { re: 0, im: 0 }],
      [{ re: 0, im: 0 }, { re: 0, im: 1 }]
    ]
    results.push({
      name: 'unitary_check',
      result: isUnitary(unitary)
    })
  }

  // 10. Hermitian form produces real values for x = y
  {
    const hermitianMatrix = [
      [{ re: 2, im: 0 }, { re: 1, im: 1 }],
      [{ re: 1, im: -1 }, { re: 3, im: 0 }]
    ]
    const form = sesquilinearForm(hermitianMatrix)
    const x = [{ re: 1, im: 0 }, { re: 0, im: 1 }]
    const bxx = form.apply(x, x)
    results.push({
      name: 'hermitian_real_diagonal',
      result: Math.abs(bxx.im) < 1e-10
    })
  }

  // 11. Cauchy-Schwarz inequality
  {
    const v = [{ re: 1, im: 2 }, { re: 3, im: 4 }]
    const w = [{ re: 5, im: 6 }, { re: 7, im: 8 }]

    const vw = standardInnerProduct(v, w)
    const vv = standardInnerProduct(v, v)
    const ww = standardInnerProduct(w, w)

    const lhs = complexAbs(vw) * complexAbs(vw)
    const rhs = vv.re * ww.re

    results.push({
      name: 'cauchy_schwarz',
      result: lhs <= rhs + 1e-10
    })
  }

  // 12. Environment check
  {
    const env = createSemilinearMapsEnv()
    results.push({
      name: 'env_has_SemilinearMap',
      result: env.has('SemilinearMap') && env.has('SesquilinearForm') && env.has('HermitianForm')
    })
  }

  return results
}
