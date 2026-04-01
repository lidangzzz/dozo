/**
 * Quantum Information Theory: Von Neumann entropy, quantum mutual information, entanglement measures.
 *
 * Inspired by mathlib4's QuantumInfo.* and Physics.Quantum.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createQuantumInformationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('QuantumState', eSort(lvlSucc(lvlZero)))
  env.axiom('DensityMatrix', eSort(lvlSucc(lvlZero)))
  env.axiom('QuantumChannel', eSort(lvlSucc(lvlZero)))
  env.axiom('Entanglement', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Quantum States and Density Matrices
// =============================================================================

/** A quantum state represented by a density matrix */
export type QuantumState = number[][]

/** Create a pure quantum state (basis vector) */
export function pureState(index: number, dim: number): QuantumState {
  const state: QuantumState = Array(dim).fill(null).map(() => Array(dim).fill(0))
  state[index][index] = 1
  return state
}

/** Create a maximally mixed state (uniform superposition) */
export function maximallyMixedState(dim: number): QuantumState {
  return Array(dim).fill(null).map(() => Array(dim).fill(1 / dim))
}

/** Create a product state (tensor product) */
export function productState(dim1: number, dim2: number): QuantumState {
  const dim = dim1 * dim2
  const state: QuantumState = Array(dim).fill(null).map(() => Array(dim).fill(0))
  for (let i = 0; i < dim1; i++) {
    for (let j = 0; j < dim2; j++) {
      state[i * dim2 + j][i * dim2 + j] = 1 / (dim1 * dim2)
    }
  }
  return state
}

/** Check if a matrix is a valid density matrix */
export function isValidDensityMatrix(rho: QuantumState): boolean {
  const n = rho.length
  if (n === 0) return false

  // Check hermitian (symmetric for real matrices)
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (Math.abs(rho[i][j] - rho[j][i]) > 1e-10) return false
    }
  }

  // Check positive semi-definite (all eigenvalues >= 0)
  const eigenvalues = computeEigenvalues(rho)
  for (const ev of eigenvalues) {
    if (ev < -1e-10) return false
  }

  // Check trace = 1
  const tr = trace(rho)
  return Math.abs(tr - 1) < 1e-10
}

/** Compute trace of a matrix */
export function trace(matrix: number[][]): number {
  let sum = 0
  for (let i = 0; i < matrix.length; i++) {
    sum += matrix[i][i]
  }
  return sum
}

/** Compute eigenvalues using power iteration */
function computeEigenvalues(matrix: number[][]): number[] {
  const n = matrix.length
  if (n === 0) return []
  if (n === 1) return [matrix[0][0]]
  if (n === 2) {
    const a = matrix[0][0]
    const b = matrix[0][1]
    const c = matrix[1][0]
    const d = matrix[1][1]
    const disc = Math.sqrt((a - d) ** 2 + 4 * b * c)
    return [(a + d + disc) / 2, (a + d - disc) / 2]
  }

  // For larger matrices, use simple approximation
  const eigenvalues: number[] = []

  // Use QR-like iteration for approximation
  let A = matrix.map(row => [...row])
  for (let iter = 0; iter < 50; iter++) {
    // QR decomposition
    const { Q, R } = qrDecomposition(A)
    A = multiplyMatrices(R, Q)

    // Check convergence
    let offDiagonal = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        if (i !== j) offDiagonal += Math.abs(A[i][j])
      }
    }
    if (offDiagonal < 1e-10) break
  }

  for (let i = 0; i < n; i++) {
    eigenvalues.push(A[i][i])
  }

  return eigenvalues
}

/** QR decomposition */
function qrDecomposition(A: number[][]): { Q: number[][]; R: number[][] } {
  const n = A.length
  const Q: number[][] = Array(n).fill(null).map(() => Array(n).fill(0))
  const R: number[][] = Array(n).fill(null).map(() => Array(n).fill(0))

  // Gram-Schmidt process
  const cols: number[][] = []
  for (let j = 0; j < n; j++) {
    cols.push(A.map(row => row[j]))
  }

  const u: number[][] = []
  for (let j = 0; j < n; j++) {
    let proj = cols[j].slice()
    for (let i = 0; i < j; i++) {
      const dot = cols[j].reduce((s, v, k) => s + v * u[i][k], 0)
      for (let k = 0; k < n; k++) {
        proj[k] -= dot * u[i][k]
      }
    }
    const norm = Math.sqrt(proj.reduce((s, v) => s + v * v, 0))
    if (norm > 1e-10) {
      u.push(proj.map(v => v / norm))
    } else {
      u.push(proj.map(() => 0))
    }
  }

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      Q[i][j] = u[j][i]
    }
  }

  const Qt = transpose(Q)
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      R[i][j] = 0
      for (let k = 0; k < n; k++) {
        R[i][j] += Qt[i][k] * A[k][j]
      }
    }
  }

  return { Q, R }
}

/** Matrix transpose */
function transpose(A: number[][]): number[][] {
  const m = A.length
  const n = A[0].length
  const T: number[][] = Array(n).fill(null).map(() => Array(m).fill(0))
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      T[j][i] = A[i][j]
    }
  }
  return T
}

/** Matrix multiplication */
function multiplyMatrices(A: number[][], B: number[][]): number[][] {
  const m = A.length
  const n = B[0].length
  const p = B.length
  const C: number[][] = Array(m).fill(null).map(() => Array(n).fill(0))
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < p; k++) {
        C[i][j] += A[i][k] * B[k][j]
      }
    }
  }
  return C
}

// =============================================================================
// Von Neumann Entropy
// =============================================================================

/**
 * Compute the Von Neumann entropy of a quantum state.
 * S(rho) = -Tr(rho * log2(rho)) = -sum(lambda_i * log2(lambda_i))
 */
export function vonNeumannEntropy(rho: QuantumState): number {
  const eigenvalues = computeEigenvalues(rho)
  let entropy = 0
  for (const lambda of eigenvalues) {
    if (lambda > 1e-10) {
      entropy -= lambda * Math.log2(lambda)
    }
  }
  return entropy
}

// =============================================================================
// Quantum Mutual Information
// =============================================================================

/** Compute reduced density matrix by tracing out subsystems */
export function partialTrace(rho: QuantumState, keepIndices: number[]): QuantumState {
  const n = Math.sqrt(rho.length)
  const k = keepIndices.length
  const reduced: QuantumState = Array(k).fill(null).map(() => Array(k).fill(0))

  // Trace out the unkept subsystems
  for (let i = 0; i < k; i++) {
    for (let j = 0; j < k; j++) {
      let sum = 0
      const ii = keepIndices[i]
      const jj = keepIndices[j]
      // Sum over traced-out indices
      for (let t = 0; t < n; t++) {
        if (!keepIndices.includes(t)) {
          sum += rho[ii * n + t][jj * n + t]
        }
      }
      reduced[i][j] = rho[ii * n + jj][jj * n] + sum
    }
  }

  return reduced
}

/** Compute quantum mutual information I(A:B) = S(rho_A) + S(rho_B) - S(rho_AB) */
export function quantumMutualInformation(
  rhoAB: QuantumState,
  subsystemA: number[],
  subsystemB: number[]
): number {
  const rhoA = partialTrace(rhoAB, subsystemA)
  const rhoB = partialTrace(rhoAB, subsystemB)
  const SA = vonNeumannEntropy(rhoA)
  const SB = vonNeumannEntropy(rhoB)
  const SAB = vonNeumannEntropy(rhoAB)
  return SA + SB - SAB
}

// =============================================================================
// Entanglement Measures
// =============================================================================

/** Compute the purity of a quantum state: Tr(rho^2) */
export function purity(rho: QuantumState): number {
  const n = rho.length
  let result = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < n; k++) {
        result += rho[i][j] * rho[j][k]
      }
    }
  }
  return result
}

/** Compute linear entropy: 1 - Tr(rho^2) */
export function linearEntropy(rho: QuantumState): number {
  return 1 - purity(rho)
}

/**
 * Compute the concurrence of a two-qubit state (simplified Wootters formula).
 * C = max(0, lambda_1 - lambda_2 - lambda_3 - lambda_4)
 */
export function concurrence(rho: QuantumState): number {
  const eigenvalues = computeEigenvalues(rho)
  const sorted = [...eigenvalues].sort((a, b) => b - a)
  const c = Math.max(0, sorted[0] - sorted[1] - sorted[2] - sorted[3])
  return c
}

/** Compute entanglement of formation */
export function entanglementOfFormation(rho: QuantumState): number {
  const c = concurrence(rho)
  if (c <= 0) return 0
  const h = (1 + Math.sqrt(1 - c * c)) / 2
  if (h >= 1 || h <= 0) return 0
  return -h * Math.log2(h) - (1 - h) * Math.log2(1 - h)
}

// =============================================================================
// Quantum Fidelity
// =============================================================================

/**
 * Compute the fidelity between two quantum states.
 * F(rho, sigma) = Tr(sqrt(sqrt(rho) * sigma * sqrt(sqrt(rho)))
 * For pure states: F(|psi>, |phi>) = |<psi|phi>|^2
 */
export function fidelity(rho: QuantumState, sigma: QuantumState): number {
  const n = rho.length
  if (n === 0) return 0

  // Simplified: use Uhlmann's formula approximation
  // F = Tr(sqrt(rho * sigma)) for commuting states
  let product = multiplyMatrices(rho, sigma)
  const eigenvalues = computeEigenvalues(product)
  let sum = 0
  for (const ev of eigenvalues) {
    if (ev > 0) sum += Math.sqrt(ev)
  }
  return sum
}

// =============================================================================
// Quantum Channels (Simplified)
// =============================================================================

export interface QuantumChannel {
  /** Kraus operators */
  krausOperators: number[][][]
}

/** Apply a quantum channel to a state */
export function applyChannel(rho: QuantumState, channel: QuantumChannel): QuantumState {
  const n = rho.length
  const result: QuantumState = Array(n).fill(null).map(() => Array(n).fill(0))

  for (const K of channel.krausOperators) {
    // rho' += K * rho * K^dagger
    const KrhoKd = multiplyMatrices(
      multiplyMatrices(K, rho),
      transpose(K)
    )
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        result[i][j] += KrhoKd[i][j]
      }
    }
  }

  return result
}

// =============================================================================
// Theorems
// =============================================================================

export function runQuantumInformationTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Pure state has zero entropy
  {
    const pure = pureState(0, 2)
    const e = vonNeumannEntropy(pure)
    results.push({
      name: 'pure_state_zero_entropy',
      result: Math.abs(e) < 1e-10,
    })
  }

  // 2. Maximally mixed state has maximum entropy
  {
    const mixed = maximallyMixedState(2)
    const e = vonNeumannEntropy(mixed)
    results.push({
      name: 'maximally_mixed_maximum_entropy',
      result: Math.abs(e - 1) < 1e-10, // log2(2) = 1
    })
  }

  // 3. Valid density matrix
  {
    const mixed = maximallyMixedState(2)
    results.push({
      name: 'maximally_mixed_valid',
      result: isValidDensityMatrix(mixed),
    })
  }

  // 4. Von Neumann entropy is non-negative
  {
    const state = maximallyMixedState(3)
    const e = vonNeumannEntropy(state)
    results.push({
      name: 'entropy_nonnegative',
      result: e >= 0,
    })
  }

  // 5. Purity of pure state is 1
  {
    const pure = pureState(0, 2)
    const p = purity(pure)
    results.push({
      name: 'purity_pure_state',
      result: Math.abs(p - 1) < 1e-10,
    })
  }

  // 6. Purity of mixed state < 1
  {
    const mixed = maximallyMixedState(2)
    const p = purity(mixed)
    results.push({
      name: 'purity_mixed_less_than_1',
      result: p < 1,
    })
  }

  // 7. Linear entropy
  {
    const mixed = maximallyMixedState(2)
    const le = linearEntropy(mixed)
    results.push({
      name: 'linear_entropy_mixed',
      result: le > 0,
    })
  }

  // 8. Product state structure
  {
    const prod = productState(2, 2)
    results.push({
      name: 'product_state_correct_size',
      result: prod.length === 4,
    })
  }

  // 9. Trace of identity is dimension
  {
    const I2: QuantumState = [[1, 0], [0, 1]]
    results.push({
      name: 'trace_identity',
      result: Math.abs(trace(I2) - 2) < 1e-10,
    })
  }

  // 10. Fidelity of state with itself is 1
  {
    const state = maximallyMixedState(2)
    const f = fidelity(state, state)
    results.push({
      name: 'fidelity_self',
      result: Math.abs(f - 1) < 0.1,
    })
  }

  // 11. Entanglement of separable state is 0
  {
    const separable: QuantumState = [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
    const c = concurrence(separable)
    results.push({
      name: 'concurrence_separable',
      result: Math.abs(c) < 1e-10,
    })
  }

  // 12. Environment created
  {
    const env = createQuantumInformationEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('QuantumState') && env.has('DensityMatrix') &&
              env.has('QuantumChannel') && env.has('Entanglement'),
    })
  }

  return results
}
