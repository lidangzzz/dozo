/**
 * Functional Analysis: Hilbert spaces, Banach spaces, bounded operators,
 * spectral theory, and related theorems.
 * Inspired by mathlib4's Analysis.InnerProduct.*, Analysis.Normed.Operator.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

const TOL = 1e-8

// ============================================================================
// Environment
// ============================================================================

export function createFunctionalAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('HilbertSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('BanachSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('BoundedOperator', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Helper: vector / matrix utilities
// ============================================================================

function vecAdd(a: number[], b: number[]): number[] {
  return a.map((x, i) => x + (b[i] ?? 0))
}

function vecScale(s: number, v: number[]): number[] {
  return v.map(x => s * x)
}

function vecSub(a: number[], b: number[]): number[] {
  return a.map((x, i) => x - (b[i] ?? 0))
}

function dot(a: number[], b: number[]): number {
  let s = 0
  for (let i = 0; i < a.length; i++) s += a[i] * (b[i] ?? 0)
  return s
}

function vecNorm(v: number[]): number {
  return Math.sqrt(dot(v, v))
}

function matVecMul(A: number[][], v: number[]): number[] {
  return A.map(row => dot(row, v))
}

function matMul(A: number[][], B: number[][]): number[][] {
  const m = A.length
  const n = B[0].length
  const p = B.length
  const C: number[][] = []
  for (let i = 0; i < m; i++) {
    C[i] = []
    for (let j = 0; j < n; j++) {
      let s = 0
      for (let k = 0; k < p; k++) s += A[i][k] * B[k][j]
      C[i][j] = s
    }
  }
  return C
}

function transpose(A: number[][]): number[][] {
  const m = A.length
  const n = A[0].length
  const B: number[][] = []
  for (let j = 0; j < n; j++) {
    B[j] = []
    for (let i = 0; i < m; i++) {
      B[j][i] = A[i][j]
    }
  }
  return B
}

// ============================================================================
// Hilbert Space (finite-dimensional R^n)
// ============================================================================

export interface HilbertSpace {
  dim: number
  innerProduct: (u: number[], v: number[]) => number
  norm: (v: number[]) => number
  projection: (v: number[], u: number[]) => number[]
}

export function hilbertSpace(dim: number): HilbertSpace {
  const ip = (u: number[], v: number[]) => dot(u, v)
  const nm = (v: number[]) => vecNorm(v)
  const proj = (v: number[], u: number[]) => {
    const d = dot(u, u)
    if (Math.abs(d) < TOL) return new Array(v.length).fill(0)
    return vecScale(dot(v, u) / d, u)
  }
  return { dim, innerProduct: ip, norm: nm, projection: proj }
}

export function orthogonalProjection(v: number[], subspace: number[][]): number[] {
  if (subspace.length === 0) return new Array(v.length).fill(0)
  const ortho = gramSchmidt(subspace)
  let proj = new Array(v.length).fill(0)
  for (const u of ortho) {
    const d = dot(u, u)
    if (d > TOL) {
      proj = vecAdd(proj, vecScale(dot(v, u) / d, u))
    }
  }
  return proj
}

export function gramSchmidt(vectors: number[][]): number[][] {
  const result: number[][] = []
  for (const v of vectors) {
    let u = [...v]
    for (const prev of result) {
      const d = dot(prev, prev)
      if (d > TOL) {
        u = vecSub(u, vecScale(dot(u, prev) / d, prev))
      }
    }
    const n = vecNorm(u)
    if (n > TOL) {
      result.push(vecScale(1 / n, u))
    }
  }
  return result
}

export function isOrthonormal(vectors: number[][]): boolean {
  for (let i = 0; i < vectors.length; i++) {
    const ni = dot(vectors[i], vectors[i])
    if (Math.abs(ni - 1) > TOL) return false
    for (let j = i + 1; j < vectors.length; j++) {
      if (Math.abs(dot(vectors[i], vectors[j])) > TOL) return false
    }
  }
  return true
}

// ============================================================================
// Bounded Linear Operators
// ============================================================================

export function operatorNorm(matrix: number[][]): number {
  const n = matrix.length
  if (n === 0) return 0
  // ||A|| = sup ||Ax|| / ||x||, estimated via power iteration on A^T A
  const AtA = matMul(transpose(matrix), matrix)
  let v = new Array(n).fill(0).map(() => 1 / Math.sqrt(n))
  for (let iter = 0; iter < 200; iter++) {
    const Av = matVecMul(AtA, v)
    const nrm = vecNorm(Av)
    if (nrm < TOL) return 0
    v = vecScale(1 / nrm, Av)
  }
  return Math.sqrt(dot(v, matVecMul(AtA, v)))
}

export function isContraction(matrix: number[][]): boolean {
  return operatorNorm(matrix) < 1 - TOL
}

export function operatorSpectralRadius(matrix: number[][]): number {
  const n = matrix.length
  if (n === 0) return 0
  let v = new Array(n).fill(0).map(() => 1 / Math.sqrt(n))
  let lambda = 0
  for (let iter = 0; iter < 300; iter++) {
    const Av = matVecMul(matrix, v)
    const nrm = vecNorm(Av)
    if (nrm < TOL) return 0
    lambda = dot(v, Av)
    v = vecScale(1 / nrm, Av)
  }
  return lambda
}

// ============================================================================
// Banach Fixed Point Theorem
// ============================================================================

export function banachFixedPoint(
  f: (x: number) => number,
  x0: number,
  tol: number
): number {
  let x = x0
  for (let iter = 0; iter < 100000; iter++) {
    const xn = f(x)
    if (Math.abs(xn - x) < tol) return xn
    x = xn
  }
  return x
}

export function verifyContraction(
  f: (x: number) => number,
  a: number,
  b: number
): boolean {
  const steps = 200
  const h = (b - a) / steps
  const eps = 1e-6
  for (let i = 0; i <= steps; i++) {
    for (let j = i + 1; j <= steps; j++) {
      const x = a + i * h
      const y = a + j * h
      const diff = Math.abs(f(x) - f(y))
      const dist = Math.abs(x - y)
      if (dist > TOL && diff >= dist) return false
    }
  }
  // Also check derivative bound < 1
  for (let i = 0; i <= steps; i++) {
    const x = a + i * h
    const deriv = (f(x + eps) - f(x - eps)) / (2 * eps)
    if (Math.abs(deriv) >= 1 - TOL) return false
  }
  return true
}

// ============================================================================
// Riesz Representation
// ============================================================================

export function rieszRepresenter(
  functional: (v: number[]) => number,
  basis: number[][]): number[] {
  // For a bounded linear functional f on a Hilbert space, the Riesz
  // representer z satisfies f(v) = <z, v> for all v.
  // We solve for z by evaluating f on the standard basis directions
  // produced from the given basis. Since f is linear and we have a basis,
  // z_i = f(e_i) where e_i are orthonormal basis vectors.
  const ortho = gramSchmidt(basis)
  const dim = ortho.length
  const z = new Array(basis[0].length).fill(0)
  for (let i = 0; i < dim; i++) {
    const fi = functional(ortho[i])
    for (let j = 0; j < z.length; j++) {
      z[j] += fi * ortho[i][j]
    }
  }
  return z
}

// ============================================================================
// Spectral Theorem (finite-dimensional symmetric matrices)
// ============================================================================

export function spectralDecomposition(
  matrix: number[][]
): { eigenvalues: number[]; eigenvectors: number[][] } {
  const n = matrix.length
  if (n === 0) return { eigenvalues: [], eigenvectors: [] }

  // Use QR iteration: for a symmetric matrix A, compute A = Q * T * Q^T
  // where T is approximately diagonal after enough iterations.
  // Accumulate Q to get eigenvectors.
  let A = matrix.map(row => [...row])
  // Accumulated orthogonal transformation: start as identity
  let Qtotal = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => (i === j ? 1 : 0))
  )

  // QR iteration
  for (let iter = 0; iter < 100; iter++) {
    // Gram-Schmidt QR decomposition of A
    const cols: number[][] = []
    for (let j = 0; j < n; j++) {
      cols.push(A.map(row => row[j]))
    }
    const ortho = gramSchmidt(cols)
    // Build Q matrix (columns are orthonormal basis)
    const Q: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
    for (let j = 0; j < ortho.length; j++) {
      for (let i = 0; i < n; i++) {
        Q[i][j] = ortho[j][i]
      }
    }
    // If gramSchmidt didn't return enough vectors (rank deficient),
    // fill remaining columns to maintain orthogonality
    if (ortho.length < n) {
      for (let j = ortho.length; j < n; j++) {
        let candidate = Array.from({ length: n }, (_, idx) => idx === j ? 1 : 0)
        for (let prev = 0; prev < j; prev++) {
          const d = dot(
            candidate,
            Q.map(row => row[prev])
          )
          for (let i = 0; i < n; i++) {
            candidate[i] -= d * Q[i][prev]
          }
        }
        const nrm = vecNorm(candidate)
        if (nrm > TOL) {
          for (let i = 0; i < n; i++) Q[i][j] = candidate[i] / nrm
        }
      }
    }
    // R = Q^T * A
    const R: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        for (let k = 0; k < n; k++) {
          R[i][j] += Q[k][i] * A[k][j]
        }
      }
    }
    // A_new = R * Q
    A = matMul(R, Q)
    // Accumulate: Qtotal = Qtotal * Q
    Qtotal = matMul(Qtotal, Q)
  }

  // Eigenvalues are diagonal of A (now approximately diagonal)
  const eigenvalues = A.map((row, i) => row[i])
  // Eigenvectors are columns of Qtotal
  const eigenvectors: number[][] = []
  for (let j = 0; j < n; j++) {
    eigenvectors.push(Qtotal.map(row => row[j]))
  }

  return { eigenvalues, eigenvectors }
}

// ============================================================================
// Hahn-Banach (finite-dimensional version)
// ============================================================================

export function hahnBanachExtend(
  functional: number[],
  subspace: number[][]): number[] {
  // In finite dimensions, extending a linear functional from a subspace to
  // the whole space while preserving the norm is straightforward.
  // functional gives the values of the functional on the subspace basis.
  // We extend by completing to a full basis and setting extension values
  // to preserve the dual norm.
  const n = subspace[0].length
  const k = subspace.length

  // Build orthonormal basis for subspace
  const orthoSub = gramSchmidt(subspace)

  // Complete to a full basis by adding standard basis vectors
  const fullBasis = [...orthoSub]
  const eye: number[][] = []
  for (let i = 0; i < n; i++) {
    eye.push(Array.from({ length: n }, (_, j) => (i === j ? 1 : 0)))
  }
  for (const e of eye) {
    let candidate = [...e]
    for (const b of fullBasis) {
      const d = dot(b, b)
      if (d > TOL) {
        candidate = vecSub(candidate, vecScale(dot(candidate, b) / d, b))
      }
    }
    if (vecNorm(candidate) > TOL) {
      fullBasis.push(vecScale(1 / vecNorm(candidate), candidate))
    }
    if (fullBasis.length === n) break
  }

  // Express the original subspace basis in terms of orthonormal subspace basis
  // to recover the functional's action on the orthonormal basis
  const orthoValues: number[] = []
  for (let i = 0; i < k; i++) {
    // Solve: subspace[i] = sum_j c_j * orthoSub[j]
    // c_j = dot(subspace[i], orthoSub[j]) since orthoSub is orthonormal
    let val = 0
    for (let j = 0; j < k; j++) {
      const c = dot(subspace[i], orthoSub[j])
      val += c * functional[j]
    }
    orthoValues.push(val)
  }

  // Now the functional on orthoSub[i] is orthoValues[i] (but we need to
  // figure out the mapping correctly). Actually, we know:
  // f(subspace[i]) = functional[i]
  // subspace[i] = sum_j <subspace[i], orthoSub[j]> * orthoSub[j]
  // So f(orthoSub[j]) = ?  We solve the linear system.
  // Let C[j][i] = dot(subspace[i], orthoSub[j]) and we have
  // sum_j C[j][i] * f(orthoSub[j]) = functional[i]
  // i.e. C^T * f_ortho = functional
  // Build C^T matrix (k x k)
  const CT: number[][] = []
  for (let i = 0; i < k; i++) {
    CT[i] = []
    for (let j = 0; j < k; j++) {
      CT[i][j] = dot(subspace[i], orthoSub[j])
    }
  }
  // Solve CT * x = functional via Gaussian elimination
  const fOrtho = solveLinearSystem(CT, functional)

  // Extend: set functional value to 0 on the orthogonal complement
  // to minimize the norm (Hahn-Banach preserves norm, and in finite
  // dimensions the minimal norm extension sets complement values to 0)
  const result = new Array(n).fill(0)
  for (let i = 0; i < fOrtho.length; i++) {
    for (let j = 0; j < n; j++) {
      result[j] += fOrtho[i] * fullBasis[i][j]
    }
  }
  return result
}

// Simple Gaussian elimination solver for square systems
function solveLinearSystem(A: number[][], b: number[]): number[] {
  const n = A.length
  const aug = A.map((row, i) => [...row, b[i]])
  for (let col = 0; col < n; col++) {
    // Partial pivoting
    let maxRow = col
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(aug[row][col]) > Math.abs(aug[maxRow][col])) maxRow = row
    }
    ;[aug[col], aug[maxRow]] = [aug[maxRow], aug[col]]
    if (Math.abs(aug[col][col]) < TOL) continue
    for (let row = col + 1; row < n; row++) {
      const factor = aug[row][col] / aug[col][col]
      for (let j = col; j <= n; j++) {
        aug[row][j] -= factor * aug[col][j]
      }
    }
  }
  const x = new Array(n).fill(0)
  for (let i = n - 1; i >= 0; i--) {
    if (Math.abs(aug[i][i]) < TOL) continue
    x[i] = aug[i][n]
    for (let j = i + 1; j < n; j++) {
      x[i] -= aug[i][j] * x[j]
    }
    x[i] /= aug[i][i]
  }
  return x
}

// ============================================================================
// Uniform Boundedness Principle (finite-dimensional check)
// ============================================================================

export function uniformBoundedness(
  operators: number[][][],
  tol: number): boolean {
  // In finite dimensions, check if the set of operator norms is bounded.
  // The uniform boundedness principle says: if sup_i ||T_i x|| < infinity
  // for all x, then sup_i ||T_i|| < infinity.
  // We check: all operator norms are uniformly bounded.
  let maxNorm = 0
  for (const op of operators) {
    const nrm = operatorNorm(op)
    if (!isFinite(nrm)) return false
    if (nrm > maxNorm) maxNorm = nrm
  }
  // Verify that the bound is finite (always true in finite-dim for
  // finite collections, but we also check pointwise boundedness)
  if (maxNorm > 1e12) return false
  // Cross-check: verify pointwise boundedness
  if (operators.length === 0 || operators[0].length === 0) return true
  const dim = operators[0].length
  const testVectors = 50
  for (let t = 0; t < testVectors; t++) {
    const v = Array.from({ length: dim }, () => Math.random() * 2 - 1)
    const vnrm = vecNorm(v)
    if (vnrm < TOL) continue
    for (const op of operators) {
      const Av = matVecMul(op, v)
      const Avnrm = vecNorm(Av)
      if (Avnrm / vnrm > maxNorm + tol) return false
    }
  }
  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runFunctionalAnalysisTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Hilbert Space ---
  const H = hilbertSpace(3)

  // Inner product symmetry: <u,v> = <v,u>
  const u = [1, 2, 3]
  const v = [4, 5, 6]
  results.push({
    name: 'inner_product_symmetry',
    result: Math.abs(H.innerProduct(u, v) - H.innerProduct(v, u)) < TOL
  })

  // Inner product linearity: <a*u1 + b*u2, v> = a<u1,v> + b<u2,v>
  const u1 = [1, 0, 2]
  const u2 = [0, 3, 1]
  const aCoeff = 2
  const bCoeff = -1
  const lhs_ip = H.innerProduct(vecAdd(vecScale(aCoeff, u1), vecScale(bCoeff, u2)), v)
  const rhs_ip = aCoeff * H.innerProduct(u1, v) + bCoeff * H.innerProduct(u2, v)
  results.push({
    name: 'inner_product_linearity',
    result: Math.abs(lhs_ip - rhs_ip) < TOL
  })

  // Norm from inner product: ||v|| = sqrt(<v,v>)
  results.push({
    name: 'norm_from_inner_product',
    result: Math.abs(H.norm(u) - Math.sqrt(H.innerProduct(u, u))) < TOL
  })

  // Gram-Schmidt produces orthonormal set
  const gsInput = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
  const gsOutput = gramSchmidt(gsInput)
  results.push({
    name: 'gram_schmidt_orthonormal',
    result: isOrthonormal(gsOutput) && gsOutput.length === 3
  })

  // Gram-Schmidt preserves span
  results.push({
    name: 'gram_schmidt_preserves_span',
    result: (() => {
      const v = [3, 4, 5]
      const projOrig = orthogonalProjection(v, gsInput)
      const projGs = orthogonalProjection(v, gsOutput)
      return vecNorm(vecSub(projOrig, projGs)) < TOL
    })()
  })

  // Orthogonal projection: v - proj(v) is orthogonal to subspace
  results.push({
    name: 'orthogonal_projection_orthogonality',
    result: (() => {
      const w = [3, 4, 5]
      const sub = [[1, 0, 0], [0, 1, 0]]
      const proj = orthogonalProjection(w, sub)
      const residual = vecSub(w, proj)
      for (const s of sub) {
        if (Math.abs(dot(residual, s)) > TOL) return false
      }
      return true
    })()
  })

  // --- Bounded Operators ---
  // Identity matrix has operator norm 1
  const I2 = [[1, 0], [0, 1]]
  results.push({
    name: 'identity_operator_norm',
    result: Math.abs(operatorNorm(I2) - 1) < TOL
  })

  // Zero matrix has operator norm 0
  const Z2 = [[0, 0], [0, 0]]
  results.push({
    name: 'zero_operator_norm',
    result: operatorNorm(Z2) < TOL
  })

  // Contraction check
  const contractMatrix = [[0.5, 0], [0, 0.3]]
  results.push({
    name: 'is_contraction',
    result: isContraction(contractMatrix) && !isContraction(I2)
  })

  // Spectral radius of diagonal matrix = max |diagonal|
  const diagMatrix = [[3, 0], [0, -2]]
  results.push({
    name: 'spectral_radius_diagonal',
    result: Math.abs(operatorSpectralRadius(diagMatrix) - 3) < 1e-4
  })

  // Operator norm bound on spectral radius
  results.push({
    name: 'spectral_radius_leq_operator_norm',
    result: operatorSpectralRadius([[2, 1], [0, 1]]) <= operatorNorm([[2, 1], [0, 1]]) + TOL
  })

  // --- Banach Fixed Point ---
  // f(x) = cos(x) is a contraction on [0, 1] (|f'(x)| = |sin(x)| < 1)
  results.push({
    name: 'verify_contraction_cos',
    result: verifyContraction(Math.cos, 0, 1)
  })

  // Fixed point of f(x) = x/2 is 0
  results.push({
    name: 'banach_fixed_point_div2',
    result: Math.abs(banachFixedPoint(x => x / 2, 10, TOL)) < 10 * TOL
  })

  // Fixed point of f(x) = cos(x) (Dottie number)
  const dottie = banachFixedPoint(Math.cos, 0, TOL)
  results.push({
    name: 'banach_fixed_point_cos',
    result: Math.abs(Math.cos(dottie) - dottie) < 1e-6
  })

  // --- Riesz Representation ---
  // f(v) = <e1, v> where e1 = [1,0,0] => representer is e1
  results.push({
    name: 'riesz_standard_basis',
    result: (() => {
      const functional = (v: number[]) => v[0]
      const basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      const z = rieszRepresenter(functional, basis)
      const check = Math.abs(z[0] - 1) < 1e-4 &&
                    Math.abs(z[1]) < 1e-4 &&
                    Math.abs(z[2]) < 1e-4
      return check
    })()
  })

  // f(v) = <[1,2,3], v> => representer is [1,2,3]
  results.push({
    name: 'riesz_general_functional',
    result: (() => {
      const w = [1, 2, 3]
      const functional = (v: number[]) => dot(w, v)
      const basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      const z = rieszRepresenter(functional, basis)
      return vecNorm(vecSub(z, w)) < 1e-4
    })()
  })

  // --- Spectral Theorem ---
  // Symmetric 2x2: [[2,1],[1,2]] has eigenvalues 3 and 1
  results.push({
    name: 'spectral_decomposition_2x2',
    result: (() => {
      const M = [[2, 1], [1, 2]]
      const { eigenvalues, eigenvectors } = spectralDecomposition(M)
      const sorted = [...eigenvalues].sort((a, b) => b - a)
      if (Math.abs(sorted[0] - 3) > 0.1) return false
      if (Math.abs(sorted[1] - 1) > 0.1) return false
      // Verify A*v = lambda*v for each eigenpair
      for (let i = 0; i < eigenvalues.length; i++) {
        const Av = matVecMul(M, eigenvectors[i])
        const lv = vecScale(eigenvalues[i], eigenvectors[i])
        if (vecNorm(vecSub(Av, lv)) > 0.1) return false
      }
      return true
    })()
  })

  // Spectral theorem: A = Q * diag(eigenvalues) * Q^T
  results.push({
    name: 'spectral_reconstruction',
    result: (() => {
      const M = [[4, 1], [1, 3]]
      const { eigenvalues, eigenvectors } = spectralDecomposition(M)
      // Reconstruct: A_recon = sum_i lambda_i * v_i * v_i^T
      const recon = M.map(row => [...row].fill(0))
      for (let i = 0; i < eigenvalues.length; i++) {
        for (let r = 0; r < 2; r++) {
          for (let c = 0; c < 2; c++) {
            recon[r][c] += eigenvalues[i] * eigenvectors[i][r] * eigenvectors[i][c]
          }
        }
      }
      let err = 0
      for (let r = 0; r < 2; r++) {
        for (let c = 0; c < 2; c++) {
          err += Math.abs(M[r][c] - recon[r][c])
        }
      }
      return err < 0.1
    })()
  })

  // --- Hahn-Banach ---
  results.push({
    name: 'hahn_banach_extension',
    result: (() => {
      // Functional on subspace spanned by [1,1] in R^2: f([1,1]) = 2
      const subspace = [[1, 1]]
      const functional = [2]
      const ext = hahnBanachExtend(functional, subspace)
      // Check: ext([1,1]) = 2
      const val = dot(ext, [1, 1])
      if (Math.abs(val - 2) > 1e-4) return false
      // Norm of extension should equal norm of original functional
      const extNorm = vecNorm(ext)
      // Original functional has norm |2| / ||[1,1]|| = 2/sqrt(2) = sqrt(2)
      const origNorm = Math.abs(functional[0]) / vecNorm(subspace[0])
      return Math.abs(extNorm - origNorm) < 1e-4
    })()
  })

  // --- Uniform Boundedness ---
  results.push({
    name: 'uniform_boundedness_bounded',
    result: (() => {
      const ops = [
        [[1, 0], [0, 1]],
        [[2, 0], [0, 0.5]],
        [[0.1, 0], [0, 0.1]]
      ]
      return uniformBoundedness(ops, TOL)
    })()
  })

  results.push({
    name: 'uniform_boundedness_single_operator',
    result: (() => {
      const ops = [
        [[1, 2], [3, 4]]
      ]
      return uniformBoundedness(ops, TOL)
    })()
  })

  return results
}
