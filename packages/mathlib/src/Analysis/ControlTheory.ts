/**
 * Control Theory module.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createControlTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('StateSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('Controllability', eSort(lvlZero))
  env.axiom('LQR', eSort(lvlSucc(lvlZero)))
  env.axiom('LyapunovStability', eSort(lvlZero))
  return env
}

export function matVecMul(A: number[][], x: number[]): number[] {
  return A.map(row => row.reduce((sum, a, j) => sum + a * x[j], 0))
}

export function matMul(A: number[][], B: number[][]): number[][] {
  const m = A.length
  const n = B[0].length
  const p = B.length
  const C: number[][] = Array.from({ length: m }, () => Array(n).fill(0))
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < p; k++) {
        C[i][j] += A[i][k] * B[k][j]
      }
    }
  }
  return C
}

export function matTranspose(A: number[][]): number[][] {
  const m = A.length
  const n = A[0].length
  return Array.from({ length: n }, (_, j) =>
    Array.from({ length: m }, (_, i) => A[i][j])
  )
}

export function matAdd(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((a, j) => a + B[i][j]))
}

export function matSub(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((a, j) => a - B[i][j]))
}

export function matScale(c: number, A: number[][]): number[][] {
  return A.map(row => row.map(a => c * a))
}

export function identity(n: number): number[][] {
  return Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => i === j ? 1 : 0)
  )
}

export function matrixRank(A: number[][], tol: number = 1e-10): number {
  if (A.length === 0) return 0
  const m = A.length
  const n = A[0].length
  const a = A.map(row => [...row])
  let rank = 0
  for (let col = 0; col < n && rank < m; col++) {
    let maxRow = -1
    let maxVal = tol
    for (let row = rank; row < m; row++) {
      if (Math.abs(a[row][col]) > maxVal) {
        maxVal = Math.abs(a[row][col])
        maxRow = row
      }
    }
    if (maxRow === -1) continue
    ;[a[rank], a[maxRow]] = [a[maxRow], a[rank]]
    const pivot = a[rank][col]
    for (let row = rank + 1; row < m; row++) {
      const factor = a[row][col] / pivot
      for (let j = col; j < n; j++) {
        a[row][j] -= factor * a[rank][j]
      }
    }
    rank++
  }
  return rank
}

export function determinant(A: number[][]): number {
  const n = A.length
  if (n === 0) return 0
  if (n === 1) return A[0][0]
  if (n === 2) return A[0][0] * A[1][1] - A[0][1] * A[1][0]
  const a = A.map(row => [...row])
  let det = 1
  for (let col = 0; col < n; col++) {
    let maxRow = col
    let maxVal = Math.abs(a[col][col])
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(a[row][col]) > maxVal) {
        maxVal = Math.abs(a[row][col])
        maxRow = row
      }
    }
    if (maxVal < 1e-14) return 0
    if (maxRow !== col) {
      ;[a[col], a[maxRow]] = [a[maxRow], a[col]]
      det *= -1
    }
    det *= a[col][col]
    for (let row = col + 1; row < n; row++) {
      const factor = a[row][col] / a[col][col]
      for (let j = col; j < n; j++) {
        a[row][j] -= factor * a[col][j]
      }
    }
  }
  return det
}

export function eigenvalues2x2(A: number[][]): [number, number] {
  const tr = A[0][0] + A[1][1]
  const det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
  const disc = tr * tr - 4 * det
  if (disc >= 0) {
    const sqrtDisc = Math.sqrt(disc)
    return [(tr + sqrtDisc) / 2, (tr - sqrtDisc) / 2]
  }
  return [tr / 2, tr / 2]
}

export function isDiscreteStable(A: number[][]): boolean {
  const [l1, l2] = eigenvalues2x2(A)
  return Math.abs(l1) < 1 && Math.abs(l2) < 1
}

export function isContinuousStable(A: number[][]): boolean {
  const [l1, l2] = eigenvalues2x2(A)
  return l1 < 0 && l2 < 0
}

export interface StateSpace {
  A: number[][]
  B: number[][]
  C: number[][]
  D: number[][]
}

export function simulateDiscrete(
  sys: StateSpace,
  x0: number[],
  inputs: number[][]
): { states: number[][]; outputs: number[][] } {
  const T = inputs.length
  const states: number[][] = [x0]
  const outputs: number[][] = []
  for (let k = 0; k < T; k++) {
    const x = states[k]
    const u = inputs[k]
    const y = matVecMul(sys.C, x)
    const du = matVecMul(sys.D, u)
    outputs.push(y.map((yi, i) => yi + (du[i] || 0)))
    const Ax = matVecMul(sys.A, x)
    const Bu = matVecMul(sys.B, u)
    states.push(Ax.map((axi, i) => axi + (Bu[i] || 0)))
  }
  return { states, outputs }
}

export function controllabilityMatrix(sys: StateSpace): number[][] {
  const n = sys.A.length
  const cols: number[][] = []
  let AkB = sys.B
  for (let k = 0; k < n; k++) {
    for (let j = 0; j < AkB[0].length; j++) {
      cols.push(AkB.map(row => row[j]))
    }
    AkB = matMul(sys.A, AkB)
  }
  const numCols = cols.length
  const result: number[][] = Array.from({ length: n }, () => Array(numCols).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < numCols; j++) {
      result[i][j] = cols[j][i]
    }
  }
  return result
}

export function isControllable(sys: StateSpace): boolean {
  const C = controllabilityMatrix(sys)
  return matrixRank(C) === sys.A.length
}

export function observabilityMatrix(sys: StateSpace): number[][] {
  const n = sys.A.length
  const rows: number[][] = []
  let CAk = sys.C
  for (let k = 0; k < n; k++) {
    for (let i = 0; i < CAk.length; i++) {
      rows.push([...CAk[i]])
    }
    CAk = matMul(CAk, sys.A)
  }
  return rows
}

export function isObservable(sys: StateSpace): boolean {
  const O = observabilityMatrix(sys)
  return matrixRank(O) === sys.A.length
}

function invert2x2(A: number[][]): number[][] | null {
  if (A.length === 1 && A[0].length === 1) {
    if (Math.abs(A[0][0]) < 1e-14) return null
    return [[1 / A[0][0]]]
  }
  if (A.length !== 2 || A[0].length !== 2) return null
  const det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
  if (Math.abs(det) < 1e-14) return null
  return [
    [A[1][1] / det, -A[0][1] / det],
    [-A[1][0] / det, A[0][0] / det],
  ]
}

export function solveDare(
  A: number[][],
  B: number[][],
  Q: number[][],
  R: number[][],
  maxIter: number = 100,
  tol: number = 1e-10
): { K: number[][]; P: number[][] } {
  const n = A.length
  let P = Q.map(row => [...row])
  for (let iter = 0; iter < maxIter; iter++) {
    const AT = matTranspose(A)
    const BT = matTranspose(B)
    const ATPA = matMul(matMul(AT, P), A)
    const ATPB = matMul(matMul(AT, P), B)
    const BTPB = matMul(matMul(BT, P), B)
    const RplusBTPB = matAdd(R, BTPB)
    const invRplusBTPB = invert2x2(RplusBTPB)
    if (invRplusBTPB === null) break
    const BTPA = matMul(matMul(BT, P), A)
    const correction = matMul(matMul(ATPB, invRplusBTPB), BTPA)
    const Pnew = matAdd(matSub(ATPA, correction), Q)
    let diff = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        diff += Math.abs(Pnew[i][j] - P[i][j])
      }
    }
    P = Pnew
    if (diff < tol) break
  }
  const BT = matTranspose(B)
  const BTPB = matMul(matMul(BT, P), B)
  const RplusBTPB = matAdd(R, BTPB)
  const invRplusBTPB = invert2x2(RplusBTPB)
  if (invRplusBTPB === null) {
    return { K: Array.from({ length: B[0].length }, () => Array(n).fill(0)), P }
  }
  const K = matMul(matMul(invRplusBTPB, matMul(BT, P)), A)
  return { K, P }
}

export function isLyapunovStable(A: number[][]): boolean {
  return isDiscreteStable(A)
}

export function solveDiscreteLyapunov(
  A: number[][],
  Q: number[][],
  maxIter: number = 100,
  tol: number = 1e-10
): number[][] {
  const n = A.length
  let P = Q.map(row => [...row])
  for (let iter = 0; iter < maxIter; iter++) {
    const Pnew = matAdd(matMul(matMul(A, P), matTranspose(A)), Q)
    let diff = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        diff += Math.abs(Pnew[i][j] - P[i][j])
      }
    }
    P = Pnew
    if (diff < tol) break
  }
  return P
}

export function isPositiveDefinite(P: number[][]): boolean {
  if (P[0][0] <= 0) return false
  const det = P[0][0] * P[1][1] - P[0][1] * P[1][0]
  return det > 0
}

export function characteristicPolynomial2x2(A: number[][]): number[] {
  const trace = A[0][0] + A[1][1]
  const det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
  return [det, -trace, 1]
}

export function poleZeroAnalysis(sys: StateSpace): { poles: number[]; zeros: number[] } {
  const poles = Array.from(eigenvalues2x2(sys.A))
  const BC = matMul(sys.B, sys.C)
  const AminusBC = matSub(sys.A, BC)
  const zeros = Array.from(eigenvalues2x2(AminusBC))
  return { poles, zeros }
}

export function runControlTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  {
    const sys: StateSpace = { A: [[1, 1], [0, 1]], B: [[0], [1]], C: [[1, 0]], D: [[0]] }
    results.push({ name: 'Double integrator is controllable', result: isControllable(sys) })
  }
  {
    const sys: StateSpace = { A: [[1, 0], [0, 2]], B: [[1], [0]], C: [[1, 0]], D: [[0]] }
    results.push({ name: 'System with unreachable state is uncontrollable', result: !isControllable(sys) })
  }
  {
    const sys: StateSpace = { A: [[1, 1], [0, 1]], B: [[0], [1]], C: [[1, 0]], D: [[0]] }
    results.push({ name: 'Double integrator with position output is observable', result: isObservable(sys) })
  }
  {
    const sys: StateSpace = { A: [[1, 0], [0, 2]], B: [[1], [1]], C: [[1, 0]], D: [[0]] }
    results.push({ name: 'System with hidden state is unobservable', result: !isObservable(sys) })
  }
  {
    const A = [[0.5, 0], [0, 0.3]]
    results.push({ name: 'System with eigenvalues < 1 is Lyapunov stable', result: isLyapunovStable(A) })
  }
  {
    const A = [[2, 0], [0, 0.5]]
    results.push({ name: 'System with eigenvalue > 1 is not Lyapunov stable', result: !isLyapunovStable(A) })
  }
  {
    const A = [[2, 1], [0, 3]]
    const p = characteristicPolynomial2x2(A)
    results.push({ name: 'Characteristic polynomial', result: Math.abs(p[0] - 6) < 1e-10 && Math.abs(p[1] - (-5)) < 1e-10 && Math.abs(p[2] - 1) < 1e-10 })
  }
  {
    const A = [[2, 1], [0, 3]]
    const [l1, l2] = eigenvalues2x2(A)
    results.push({ name: 'Eigenvalues are 2 and 3', result: (Math.abs(l1 - 3) < 1e-10 && Math.abs(l2 - 2) < 1e-10) || (Math.abs(l1 - 2) < 1e-10 && Math.abs(l2 - 3) < 1e-10) })
  }
  {
    const sys: StateSpace = { A: [[0.5, 0], [0, 0.8]], B: [[1], [0]], C: [[1, 0]], D: [[0]] }
    const pz = poleZeroAnalysis(sys)
    const polesSorted = pz.poles.sort((a, b) => a - b)
    results.push({ name: 'Pole-zero analysis gives correct poles', result: Math.abs(polesSorted[0] - 0.5) < 1e-6 && Math.abs(polesSorted[1] - 0.8) < 1e-6 })
  }
  {
    const P = [[2, 0], [0, 3]]
    results.push({ name: 'Identity scaled matrix is positive definite', result: isPositiveDefinite(P) })
  }
  {
    const P = [[-1, 0], [0, 1]]
    results.push({ name: 'Matrix with negative diagonal is not positive definite', result: !isPositiveDefinite(P) })
  }
  {
    const A = [[0.5, 0], [0, 0.3]]
    const Q = identity(2)
    const P = solveDiscreteLyapunov(A, Q, 200, 1e-12)
    results.push({ name: 'Lyapunov equation solution is positive definite', result: isPositiveDefinite(P) })
  }
  {
    const A = [[1, 1], [0, 1]]
    const B = [[0], [1]]
    const Q = [[1, 0], [0, 1]]
    const R = [[1]]
    const { K } = solveDare(A, B, Q, R, 200)
    const BK = matMul(B, K)
    const Acl = matSub(A, BK)
    results.push({ name: 'LQR closed-loop system is stable', result: isLyapunovStable(Acl) })
  }
  {
    results.push({ name: 'Identity matrix has full rank', result: matrixRank(identity(3)) === 3 })
  }
  {
    const env = createControlTheoryEnv()
    results.push({ name: 'Control theory environment has all axioms', result: env.has('StateSpace') && env.has('Controllability') && env.has('LQR') && env.has('LyapunovStability') })
  }

  return results
}
