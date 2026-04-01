/**
 * Linear Algebra: Iterative Methods
 * Jacobi, Gauss-Seidel, SOR, Conjugate Gradient, GMRES, BiCGSTAB,
 * Richardson iteration, Steepest Descent, Preconditioned CG
 * Inspired by mathlib4's LinearAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createIterativeMethodsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('IterativeSolver', eSort(lvlSucc(lvlZero)))
  env.axiom('ConvergenceCriterion', eSort(lvlSucc(lvlZero)))
  env.axiom('Preconditioner', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types and helpers
// ---------------------------------------------------------------------------

export type Matrix = number[][]
export type Vec = number[]

const EPS = 1e-10

function vecNorm(v: Vec): number {
  return Math.sqrt(v.reduce((s, x) => s + x * x, 0))
}

function vecDot(a: Vec, b: Vec): number {
  return a.reduce((s, x, i) => s + x * b[i], 0)
}

function vecAdd(a: Vec, b: Vec): Vec {
  return a.map((x, i) => x + b[i])
}

function vecSub(a: Vec, b: Vec): Vec {
  return a.map((x, i) => x - b[i])
}

function vecScale(s: number, v: Vec): Vec {
  return v.map(x => s * x)
}

function matVecMul(A: Matrix, v: Vec): Vec {
  return A.map(row => row.reduce((s, x, j) => s + x * v[j], 0))
}

function matMul(A: Matrix, B: Matrix): Matrix {
  const m = A.length
  const n = B[0].length
  const p = B.length
  const C: Matrix = Array.from({ length: m }, () => Array(n).fill(0))
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      for (let k = 0; k < p; k++)
        C[i][j] += A[i][k] * B[k][j]
  return C
}

function matTranspose(A: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const T: Matrix = Array.from({ length: n }, () => Array(m).fill(0))
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      T[j][i] = A[i][j]
  return T
}

export interface IterativeResult {
  x: Vec
  iterations: number
  converged: boolean
  residual: number
}

// ---------------------------------------------------------------------------
// Iterative solvers
// ---------------------------------------------------------------------------

/**
 * Jacobi iterative method for solving Ax = b.
 * Requires A to be strictly diagonally dominant or symmetric positive definite.
 */
export function jacobiMethod(
  A: Matrix,
  b: Vec,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)

  for (let iter = 0; iter < maxIter; iter++) {
    const xNew: Vec = Array(n).fill(0)
    for (let i = 0; i < n; i++) {
      let sum = b[i]
      for (let j = 0; j < n; j++) {
        if (j !== i) sum -= A[i][j] * x[j]
      }
      xNew[i] = sum / A[i][i]
    }
    const residual = vecNorm(vecSub(matVecMul(A, xNew), b))
    x = xNew
    if (residual < tol) {
      return { x, iterations: iter + 1, converged: true, residual }
    }
  }
  const residual = vecNorm(vecSub(matVecMul(A, x), b))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * Gauss-Seidel iterative method for solving Ax = b.
 */
export function gaussSeidelMethod(
  A: Matrix,
  b: Vec,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)

  for (let iter = 0; iter < maxIter; iter++) {
    for (let i = 0; i < n; i++) {
      let sum = b[i]
      for (let j = 0; j < n; j++) {
        if (j !== i) sum -= A[i][j] * x[j]
      }
      x[i] = sum / A[i][i]
    }
    const residual = vecNorm(vecSub(matVecMul(A, x), b))
    if (residual < tol) {
      return { x, iterations: iter + 1, converged: true, residual }
    }
  }
  const residual = vecNorm(vecSub(matVecMul(A, x), b))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * Successive Over-Relaxation (SOR) method for solving Ax = b.
 * omega should be in (0, 2) for convergence.
 */
export function sorMethod(
  A: Matrix,
  b: Vec,
  omega: number = 1.5,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)

  for (let iter = 0; iter < maxIter; iter++) {
    for (let i = 0; i < n; i++) {
      let sum = b[i]
      for (let j = 0; j < n; j++) {
        if (j !== i) sum -= A[i][j] * x[j]
      }
      const gaussSeidelVal = sum / A[i][i]
      x[i] = (1 - omega) * x[i] + omega * gaussSeidelVal
    }
    const residual = vecNorm(vecSub(matVecMul(A, x), b))
    if (residual < tol) {
      return { x, iterations: iter + 1, converged: true, residual }
    }
  }
  const residual = vecNorm(vecSub(matVecMul(A, x), b))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * Conjugate Gradient method for solving Ax = b where A is symmetric positive definite.
 */
export function conjugateGradient(
  A: Matrix,
  b: Vec,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)
  let r = vecSub(b, matVecMul(A, x))
  let p = [...r]
  let rsOld = vecDot(r, r)

  for (let iter = 0; iter < maxIter; iter++) {
    const Ap = matVecMul(A, p)
    const pAp = vecDot(p, Ap)
    if (Math.abs(pAp) < EPS) break
    const alpha = rsOld / pAp
    x = vecAdd(x, vecScale(alpha, p))
    r = vecSub(r, vecScale(alpha, Ap))
    const rsNew = vecDot(r, r)
    if (Math.sqrt(rsNew) < tol) {
      return { x, iterations: iter + 1, converged: true, residual: Math.sqrt(rsNew) }
    }
    const beta = rsNew / rsOld
    p = vecAdd(r, vecScale(beta, p))
    rsOld = rsNew
  }
  const residual = vecNorm(vecSub(matVecMul(A, x), b))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * GMRES (Generalized Minimal Residual) method for solving Ax = b.
 * Simplified implementation using Arnoldi iteration for small systems.
 */
export function gmres(
  A: Matrix,
  b: Vec,
  maxIter: number = 100,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)
  const bNorm = vecNorm(b)
  if (bNorm < EPS) return { x, iterations: 0, converged: true, residual: 0 }

  // Restarted GMRES: restart after n iterations
  const restart = Math.min(n, maxIter)

  for (let restartIter = 0; restartIter < Math.ceil(maxIter / n); restartIter++) {
    const r = vecSub(b, matVecMul(A, x))
    const beta = vecNorm(r)

    if (beta < tol) {
      return { x, iterations: restartIter * n, converged: true, residual: beta }
    }

    // V stores orthonormal basis of Krylov subspace
    const V: Vec[] = [vecScale(1 / beta, r)]
    // Hessenberg matrix stored column by column
    // H_bar is (k+1) x k, stored as full dense
    const Hbar: number[][] = [] // Each element is a column (k+1 entries)

    // Givens rotation accumulators
    const cs: number[] = []
    const sn: number[] = []
    // Transformed RHS: start with [beta, 0, 0, ...]
    const g: number[] = [beta]

    let converged = false
    let finalK = 0

    for (let k = 0; k < restart; k++) {
      // Arnoldi step: w = A * V[k]
      const w = matVecMul(A, V[k])

      // Modified Gram-Schmidt
      const h: number[] = Array(k + 2).fill(0)
      for (let j = 0; j <= k; j++) {
        h[j] = vecDot(w, V[j])
        for (let i = 0; i < n; i++) w[i] -= h[j] * V[j][i]
      }
      h[k + 1] = vecNorm(w)

      if (h[k + 1] > EPS) {
        V.push(vecScale(1 / h[k + 1], w))
      }

      // Apply previous Givens rotations to the new column h
      for (let i = 0; i < k; i++) {
        const temp = cs[i] * h[i] + sn[i] * h[i + 1]
        h[i + 1] = -sn[i] * h[i] + cs[i] * h[i + 1]
        h[i] = temp
      }

      // Compute new Givens rotation
      const a = h[k]
      const bVal = h[k + 1]
      const r = Math.sqrt(a * a + bVal * bVal)

      if (r < EPS) {
        cs.push(1)
        sn.push(0)
      } else {
        cs.push(a / r)
        sn.push(bVal / r)
      }

      h[k] = cs[k] * h[k] + sn[k] * h[k + 1]
      // h[k+1] is now 0

      Hbar.push(h.slice(0, k + 1)) // Store the R factor column (k+1 entries, but only k+1 needed)
      g.push(0)

      // Apply Givens to g
      const gNew = -sn[k] * g[k] + cs[k] * g[k + 1]
      g[k] = cs[k] * g[k] + sn[k] * g[k + 1]
      g[k + 1] = gNew

      // Check convergence: |g[k+1]| is the residual norm
      if (Math.abs(g[k + 1]) < tol) {
        finalK = k + 1
        converged = true
        break
      }
      finalK = k + 1
    }

    // Solve R * y = g[0..finalK-1] where R is upper triangular from Hbar
    const y: Vec = Array(finalK).fill(0)
    for (let i = finalK - 1; i >= 0; i--) {
      let sum = g[i]
      for (let j = i + 1; j < finalK; j++) {
        sum -= Hbar[j][i] * y[j]
      }
      y[i] = Math.abs(Hbar[i][i]) > EPS ? sum / Hbar[i][i] : 0
    }

    // x = x0 + V * y
    for (let j = 0; j < finalK; j++) {
      x = vecAdd(x, vecScale(y[j], V[j]))
    }

    const residual = vecNorm(vecSub(b, matVecMul(A, x)))
    if (converged || residual < tol) {
      return { x, iterations: finalK, converged: true, residual }
    }
  }

  const residual = vecNorm(vecSub(b, matVecMul(A, x)))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * BiCGSTAB (Biconjugate Gradient Stabilized) method.
 */
export function bicgstab(
  A: Matrix,
  b: Vec,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)
  let r = vecSub(b, matVecMul(A, x))
  const r0hat = [...r] // Choose r0hat = r0

  let rho = vecDot(r, r0hat)
  let p = [...r]
  let v = Array(n).fill(0)
  let omega = 1
  let alpha = 1

  for (let iter = 0; iter < maxIter; iter++) {
    const rhoNew = vecDot(r, r0hat)
    if (Math.abs(rhoNew) < EPS * EPS) break

    const beta = (rhoNew / rho) * (alpha / omega)
    p = vecAdd(r, vecScale(beta, vecSub(p, vecScale(omega, v))))
    v = matVecMul(A, p)

    alpha = rhoNew / vecDot(r0hat, v)
    const s = vecSub(r, vecScale(alpha, v))
    const t = matVecMul(A, s)

    omega = vecDot(t, s) / vecDot(t, t)
    if (Math.abs(omega) < EPS) omega = 0

    x = vecAdd(x, vecAdd(vecScale(alpha, p), vecScale(omega, s)))
    r = vecSub(s, vecScale(omega, t))

    rho = rhoNew

    const residual = vecNorm(r)
    if (residual < tol) {
      return { x, iterations: iter + 1, converged: true, residual }
    }
  }

  const residual = vecNorm(vecSub(b, matVecMul(A, x)))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * Richardson iteration: x_{k+1} = x_k + omega * (b - A*x_k)
 */
export function richardsonIteration(
  A: Matrix,
  b: Vec,
  omega: number = 0.1,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)

  for (let iter = 0; iter < maxIter; iter++) {
    const r = vecSub(b, matVecMul(A, x))
    x = vecAdd(x, vecScale(omega, r))
    const residual = vecNorm(vecSub(b, matVecMul(A, x)))
    if (residual < tol) {
      return { x, iterations: iter + 1, converged: true, residual }
    }
  }
  const residual = vecNorm(vecSub(b, matVecMul(A, x)))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * Steepest Descent method for solving Ax = b where A is SPD.
 */
export function steepestDescent(
  A: Matrix,
  b: Vec,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)
  let r = vecSub(b, matVecMul(A, x))

  for (let iter = 0; iter < maxIter; iter++) {
    const Ar = matVecMul(A, r)
    const rAr = vecDot(r, Ar)
    const rNorm = vecNorm(r)
    if (rNorm < tol) {
      return { x, iterations: iter + 1, converged: true, residual: rNorm }
    }
    if (Math.abs(rAr) < EPS * rNorm * rNorm) {
      // rAr is negligible relative to ||r||^2; can't make progress
      return { x, iterations: iter + 1, converged: rNorm < tol, residual: rNorm }
    }
    const alpha = vecDot(r, r) / rAr
    x = vecAdd(x, vecScale(alpha, r))
    r = vecSub(r, vecScale(alpha, Ar))
    const residual = vecNorm(r)
    if (residual < tol) {
      return { x, iterations: iter + 1, converged: true, residual }
    }
  }
  const residual = vecNorm(vecSub(b, matVecMul(A, x)))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * Preconditioned Conjugate Gradient method.
 * The preconditioner M should approximate A^{-1}.
 * preconditioner is a function that applies M^{-1} to a vector.
 */
export function preconditionedCG(
  A: Matrix,
  b: Vec,
  preconditioner: (v: Vec) => Vec,
  maxIter: number = 1000,
  tol: number = 1e-8
): IterativeResult {
  const n = A.length
  let x: Vec = Array(n).fill(0)
  let r = vecSub(b, matVecMul(A, x))
  let z = preconditioner(r)
  let p = [...z]
  let rzOld = vecDot(r, z)

  for (let iter = 0; iter < maxIter; iter++) {
    const Ap = matVecMul(A, p)
    const pAp = vecDot(p, Ap)
    if (Math.abs(pAp) < EPS) break
    const alpha = rzOld / pAp
    x = vecAdd(x, vecScale(alpha, p))
    r = vecSub(r, vecScale(alpha, Ap))

    const residual = vecNorm(r)
    if (residual < tol) {
      return { x, iterations: iter + 1, converged: true, residual }
    }

    z = preconditioner(r)
    const rzNew = vecDot(r, z)
    const beta = rzNew / rzOld
    p = vecAdd(z, vecScale(beta, p))
    rzOld = rzNew
  }
  const residual = vecNorm(vecSub(b, matVecMul(A, x)))
  return { x, iterations: maxIter, converged: residual < tol, residual }
}

/**
 * Check convergence: returns true if ||b - Ax|| / ||b|| < tol
 */
export function checkConvergence(
  A: Matrix,
  x: Vec,
  b: Vec,
  tol: number = 1e-8
): boolean {
  const residual = vecNorm(vecSub(b, matVecMul(A, x)))
  const bNorm = vecNorm(b)
  if (bNorm < EPS) return residual < tol
  return residual / bNorm < tol
}

/**
 * Estimate spectral condition number: max|eigenvalue| / min|eigenvalue| for SPD matrices.
 * Uses power iteration and inverse iteration.
 */
export function spectralConditionNumber(A: Matrix): number {
  const n = A.length

  // Power iteration for largest eigenvalue
  let v = Array(n).fill(1)
  let norm = vecNorm(v)
  v = vecScale(1 / norm, v)
  let lambdaMax = 0

  for (let iter = 0; iter < 200; iter++) {
    const Av = matVecMul(A, v)
    norm = vecNorm(Av)
    if (norm < EPS) return 0
    v = vecScale(1 / norm, Av)
    lambdaMax = vecDot(v, matVecMul(A, v))
  }

  // Inverse iteration for smallest eigenvalue
  // Solve A * x = v iteratively using CG
  let lambdaMin = lambdaMax
  let w = Array(n).fill(1)
  norm = vecNorm(w)
  w = vecScale(1 / norm, w)

  // Simple inverse iteration: approximate by solving Ax=w using CG
  for (let iter = 0; iter < 100; iter++) {
    const cgResult = conjugateGradient(A, w, 200, 1e-12)
    const xInv = cgResult.x
    const AxInv = matVecMul(A, xInv)
    const xNorm = vecNorm(xInv)
    if (xNorm < EPS) break
    w = vecScale(1 / xNorm, xInv)
    // Rayleigh quotient for inverse: w^T A w
    const rq = vecDot(w, matVecMul(A, w))
    lambdaMin = rq
  }

  if (Math.abs(lambdaMin) < EPS) return Infinity
  return lambdaMax / lambdaMin
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runIterativeMethodsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // SPD matrix for testing: [[4, 1], [1, 3]]
  const A: Matrix = [[4, 1], [1, 3]]
  const b: Vec = [5, 4]
  // Exact solution: x = [1, 1]

  // Diagonally dominant 3x3
  const A3: Matrix = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
  const b3: Vec = [3, 2, 3]
  // Exact solution: x = [1, 1, 1]

  // Theorem: Jacobi converges for SPD matrix
  const jac = jacobiMethod(A, b, 1000, 1e-8)
  results.push({
    name: 'jacobi_converges',
    result: jac.converged && Math.abs(jac.x[0] - 1) < 1e-4 && Math.abs(jac.x[1] - 1) < 1e-4
  })

  // Theorem: Gauss-Seidel converges for SPD matrix
  const gs = gaussSeidelMethod(A, b, 1000, 1e-8)
  results.push({
    name: 'gauss_seidel_converges',
    result: gs.converged && Math.abs(gs.x[0] - 1) < 1e-4 && Math.abs(gs.x[1] - 1) < 1e-4
  })

  // Theorem: SOR converges for SPD matrix
  const sor = sorMethod(A, b, 1.5, 1000, 1e-8)
  results.push({
    name: 'sor_converges',
    result: sor.converged && Math.abs(sor.x[0] - 1) < 1e-4 && Math.abs(sor.x[1] - 1) < 1e-4
  })

  // Theorem: Conjugate Gradient converges for SPD matrix
  const cg = conjugateGradient(A, b, 100, 1e-10)
  results.push({
    name: 'cg_converges',
    result: cg.converged && Math.abs(cg.x[0] - 1) < 1e-6 && Math.abs(cg.x[1] - 1) < 1e-6
  })

  // Theorem: CG converges for 3x3 SPD
  const cg3 = conjugateGradient(A3, b3, 100, 1e-10)
  results.push({
    name: 'cg_3x3_converges',
    result: cg3.converged &&
            Math.abs(cg3.x[0] - 1) < 1e-6 &&
            Math.abs(cg3.x[1] - 1) < 1e-6 &&
            Math.abs(cg3.x[2] - 1) < 1e-6
  })

  // Theorem: GMRES converges for general matrix
  const AGeneral: Matrix = [[1, 2], [3, 4]]
  const bGeneral: Vec = [5, 11] // solution [1, 2]
  const gm = gmres(AGeneral, bGeneral, 50, 1e-6)
  results.push({
    name: 'gmres_converges',
    result: gm.converged && Math.abs(gm.x[0] - 1) < 1e-4 && Math.abs(gm.x[1] - 2) < 1e-4
  })

  // Theorem: BiCGSTAB converges for SPD matrix
  const bicg = bicgstab(A, b, 1000, 1e-8)
  results.push({
    name: 'bicgstab_converges',
    result: bicg.converged && Math.abs(bicg.x[0] - 1) < 1e-4 && Math.abs(bicg.x[1] - 1) < 1e-4
  })

  // Theorem: Richardson iteration converges with small omega
  const rich = richardsonIteration(A3, b3, 0.1, 5000, 1e-6)
  results.push({
    name: 'richardson_converges',
    result: rich.converged &&
            Math.abs(rich.x[0] - 1) < 1e-3 &&
            Math.abs(rich.x[1] - 1) < 1e-3 &&
            Math.abs(rich.x[2] - 1) < 1e-3
  })

  // Theorem: Steepest Descent converges for SPD matrix
  const sd = steepestDescent(A, b, 10000, 1e-6)
  results.push({
    name: 'steepest_descent_converges',
    result: sd.converged && Math.abs(sd.x[0] - 1) < 1e-3 && Math.abs(sd.x[1] - 1) < 1e-3
  })

  // Theorem: Preconditioned CG converges (using identity preconditioner)
  const pcg = preconditionedCG(A, b, v => [...v], 100, 1e-10)
  results.push({
    name: 'pcg_converges',
    result: pcg.converged && Math.abs(pcg.x[0] - 1) < 1e-6 && Math.abs(pcg.x[1] - 1) < 1e-6
  })

  // Theorem: checkConvergence works
  const xCorrect: Vec = [1, 1]
  const xWrong: Vec = [0, 0]
  results.push({
    name: 'check_convergence_correct',
    result: checkConvergence(A, xCorrect, b, 1e-6) === true &&
            checkConvergence(A, xWrong, b, 1e-6) === false
  })

  // Theorem: spectral condition number of identity is 1
  const condId = spectralConditionNumber([[1, 0], [0, 1]])
  results.push({
    name: 'condition_number_identity',
    result: Math.abs(condId - 1) < 0.1
  })

  // Theorem: Gauss-Seidel is at least as fast as Jacobi (fewer or equal iterations)
  results.push({
    name: 'gs_faster_than_jacobi',
    result: gs.iterations <= jac.iterations
  })

  return results
}
