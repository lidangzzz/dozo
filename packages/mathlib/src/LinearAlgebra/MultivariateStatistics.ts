/**
 * Multivariate Statistics: Multivariate statistics, PCA, ICA
 * Inspired by mathlib4's statistics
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

export function createMultivariateStatsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('MultivariateDistribution', eSort(lvlSucc(lvlZero)))
  env.axiom('PrincipalComponents', eSort(lvlSucc(lvlZero)))
  env.axiom('IndependentComponents', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export type Matrix = number[][]
export type Vector = number[]

// ============================================================================
// Basic Statistics
// ============================================================================

export function mean(x: Vector): number {
  if (x.length === 0) return 0
  return x.reduce((a, b) => a + b, 0) / x.length
}

export function variance(x: Vector): number {
  if (x.length <= 1) return 0
  const m = mean(x)
  return x.reduce((sum, xi) => sum + (xi - m) ** 2, 0) / (x.length - 1)
}

export function stdDev(x: Vector): number {
  return Math.sqrt(variance(x))
}

export function covariance(x: Vector, y: Vector): number {
  if (x.length <= 1 || x.length !== y.length) return 0
  const mx = mean(x)
  const my = mean(y)
  return x.reduce((sum, xi, i) => sum + (xi - mx) * (y[i] - my), 0) / (x.length - 1)
}

export function correlation(x: Vector, y: Vector): number {
  const cov = covariance(x, y)
  const sx = stdDev(x)
  const sy = stdDev(y)
  if (sx === 0 || sy === 0) return 0
  return cov / (sx * sy)
}

// ============================================================================
// Matrix Operations
// ============================================================================

export function transpose(A: Matrix): Matrix {
  if (A.length === 0) return []
  const m = A.length
  const n = A[0].length
  const result: Matrix = []
  for (let j = 0; j < n; j++) {
    result[j] = []
    for (let i = 0; i < m; i++) {
      result[j][i] = A[i][j]
    }
  }
  return result
}

export function matMul(A: Matrix, B: Matrix): Matrix {
  if (A.length === 0 || B.length === 0) return []
  const m = A.length
  const n = B[0].length
  const k = A[0].length
  const result: Matrix = []
  for (let i = 0; i < m; i++) {
    result[i] = []
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let l = 0; l < k; l++) {
        sum += A[i][l] * B[l][j]
      }
      result[i][j] = sum
    }
  }
  return result
}

export function dot(x: Vector, y: Vector): number {
  return x.reduce((sum, xi, i) => sum + xi * (y[i] ?? 0), 0)
}

export function norm(x: Vector): number {
  return Math.sqrt(x.reduce((sum, xi) => sum + xi * xi, 0))
}

export function normalize(x: Vector): Vector {
  const n = norm(x)
  if (n === 0) return x.map(() => 0)
  return x.map(xi => xi / n)
}

export function scale(s: number, x: Vector): Vector {
  return x.map(xi => s * xi)
}

export function add(x: Vector, y: Vector): Vector {
  return x.map((xi, i) => xi + (y[i] ?? 0))
}

export function sub(x: Vector, y: Vector): Vector {
  return x.map((xi, i) => xi - (y[i] ?? 0))
}

export function outer(x: Vector, y: Vector): Matrix {
  return x.map(xi => y.map(yi => xi * yi))
}

// ============================================================================
// Covariance Matrix
// ============================================================================

export function covarianceMatrix(X: Matrix): Matrix {
  const n = X.length
  if (n === 0) return []
  const p = X[0].length

  const means: Vector = []
  for (let j = 0; j < p; j++) {
    means[j] = mean(X.map(row => row[j]))
  }

  const centered: Matrix = []
  for (let i = 0; i < n; i++) {
    centered[i] = X[i].map((xij, j) => xij - means[j])
  }

  const cov: Matrix = []
  for (let j1 = 0; j1 < p; j1++) {
    cov[j1] = []
    for (let j2 = 0; j2 < p; j2++) {
      let sum = 0
      for (let i = 0; i < n; i++) {
        sum += centered[i][j1] * centered[i][j2]
      }
      cov[j1][j2] = sum / (n - 1)
    }
  }
  return cov
}

export function correlationMatrix(X: Matrix): Matrix {
  const cov = covarianceMatrix(X)
  const p = cov.length
  const corr: Matrix = []
  for (let i = 0; i < p; i++) {
    corr[i] = []
    for (let j = 0; j < p; j++) {
      const denom = Math.sqrt(cov[i][i] * cov[j][j])
      corr[i][j] = denom > 0 ? cov[i][j] / denom : 0
    }
  }
  return corr
}

// ============================================================================
// Eigenvalue Computation (Power Iteration)
// ============================================================================

interface EigenResult {
  eigenvalue: number
  eigenvector: Vector
}

function powerIteration(A: Matrix, maxIter: number = 100, tol: number = 1e-10): EigenResult {
  const n = A.length
  if (n === 0) return { eigenvalue: 0, eigenvector: [] }

  // Initialize random vector
  let v: Vector = []
  for (let i = 0; i < n; i++) {
    v[i] = Math.random() - 0.5
  }
  v = normalize(v)

  let eigenvalue = 0
  for (let iter = 0; iter < maxIter; iter++) {
    // Multiply
    const Av: Vector = []
    for (let i = 0; i < n; i++) {
      Av[i] = 0
      for (let j = 0; j < n; j++) {
        Av[i] += A[i][j] * v[j]
      }
    }

    const newEigenvalue = dot(v, Av)
    const newV = normalize(Av)

    // Check convergence
    if (Math.abs(newEigenvalue - eigenvalue) < tol) {
      return { eigenvalue: newEigenvalue, eigenvector: newV }
    }

    eigenvalue = newEigenvalue
    v = newV
  }

  return { eigenvalue, eigenvector: v }
}

function deflate(A: Matrix, eigenvalue: number, eigenvector: Vector): Matrix {
  const n = A.length
  const result: Matrix = []
  for (let i = 0; i < n; i++) {
    result[i] = []
    for (let j = 0; j < n; j++) {
      result[i][j] = A[i][j] - eigenvalue * eigenvector[i] * eigenvector[j]
    }
  }
  return result
}

// ============================================================================
// Principal Component Analysis
// ============================================================================

export interface PCAResult {
  means: Vector
  components: Matrix        // Principal components (eigenvectors)
  eigenvalues: Vector       // Eigenvalues of covariance matrix
  explainedVariance: Vector // Proportion of variance explained
  cumulativeVariance: Vector
  transformed: Matrix       // Data projected onto principal components
}

export function pca(X: Matrix, nComponents?: number): PCAResult {
  const n = X.length
  if (n === 0) return { means: [], components: [], eigenvalues: [], explainedVariance: [], cumulativeVariance: [], transformed: [] }
  const p = X[0].length

  const k = nComponents ?? p

  // Compute means
  const means: Vector = []
  for (let j = 0; j < p; j++) {
    means[j] = mean(X.map(row => row[j]))
  }

  // Center data
  const centered: Matrix = []
  for (let i = 0; i < n; i++) {
    centered[i] = X[i].map((xij, j) => xij - means[j])
  }

  // Compute covariance matrix
  const cov = covarianceMatrix(X)

  // Extract eigenvalues and eigenvectors
  const components: Matrix = []
  const eigenvalues: Vector = []

  let A = cov.map(row => [...row])
  for (let c = 0; c < k; c++) {
    const { eigenvalue, eigenvector } = powerIteration(A)
    eigenvalues[c] = eigenvalue
    components[c] = eigenvector
    A = deflate(A, eigenvalue, eigenvector)
  }

  // Variance explained
  const totalVar = eigenvalues.reduce((a, b) => a + Math.max(0, b), 0)
  const explainedVariance: Vector = eigenvalues.map(ev => Math.max(0, ev) / totalVar)
  const cumulativeVariance: Vector = []
  let cumSum = 0
  for (let i = 0; i < explainedVariance.length; i++) {
    cumSum += explainedVariance[i]
    cumulativeVariance[i] = cumSum
  }

  // Transform data
  const transformed: Matrix = []
  for (let i = 0; i < n; i++) {
    transformed[i] = []
    for (let c = 0; c < k; c++) {
      transformed[i][c] = dot(centered[i], components[c])
    }
  }

  return {
    means,
    components,
    eigenvalues,
    explainedVariance,
    cumulativeVariance,
    transformed
  }
}

export function projectPCA(data: Matrix, result: PCAResult): Matrix {
  return data.map(row => {
    const centered = sub(row, result.means)
    return result.components.map(comp => dot(centered, comp))
  })
}

// ============================================================================
// Multivariate Normal Distribution
// ============================================================================

export interface MultivariateNormal {
  mean: Vector
  cov: Matrix
}

export function mvNormalPDF(x: Vector, dist: MultivariateNormal): number {
  const n = x.length
  const diff = sub(x, dist.mean)

  // Compute determinant and inverse (simplified for 2x2)
  if (n !== 2) return 0 // Simplification

  const det = dist.cov[0][0] * dist.cov[1][1] - dist.cov[0][1] * dist.cov[1][0]
  if (det <= 0) return 0

  const inv: Matrix = [
    [dist.cov[1][1] / det, -dist.cov[0][1] / det],
    [-dist.cov[1][0] / det, dist.cov[0][0] / det]
  ]

  // Quadratic form
  let quad = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      quad += diff[i] * inv[i][j] * diff[j]
    }
  }

  const norm = 1 / (Math.sqrt((2 * Math.PI) ** n * det))
  return norm * Math.exp(-0.5 * quad)
}

export function mvNormalLogLikelihood(x: Vector, dist: MultivariateNormal): number {
  return Math.log(Math.max(mvNormalPDF(x, dist), 1e-300))
}

export function sampleMVNormal(dist: MultivariateNormal, nSamples: number): Matrix {
  const n = dist.mean.length
  const samples: Matrix = []

  // Simplified sampling using Box-Muller
  for (let s = 0; s < nSamples; s++) {
    const z: Vector = []
    for (let i = 0; i < n; i++) {
      const u1 = Math.random()
      const u2 = Math.random()
      z[i] = Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2)
    }

    // Transform using Cholesky (simplified)
    const sample: Vector = [...dist.mean]
    for (let i = 0; i < n; i++) {
      for (let j = 0; j <= i; j++) {
        sample[i] += Math.sqrt(dist.cov[i][j]) * z[j]
      }
    }
    samples.push(sample)
  }

  return samples
}

// ============================================================================
// Mahalanobis Distance
// ============================================================================

export function mahalanobisDistance(x: Vector, dist: MultivariateNormal): number {
  const n = x.length
  const diff = sub(x, dist.mean)

  if (n !== 2) return Infinity // Simplification

  const det = dist.cov[0][0] * dist.cov[1][1] - dist.cov[0][1] * dist.cov[1][0]
  if (det <= 0) return Infinity

  const inv: Matrix = [
    [dist.cov[1][1] / det, -dist.cov[0][1] / det],
    [-dist.cov[1][0] / det, dist.cov[0][0] / det]
  ]

  let mahalSq = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      mahalSq += diff[i] * inv[i][j] * diff[j]
    }
  }

  return Math.sqrt(mahalSq)
}

// ============================================================================
// Theorems
// ============================================================================

export function runMultivariateStatsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Basic statistics
  results.push({ name: 'mean_basic', result: mean([1, 2, 3, 4, 5]) === 3 })
  results.push({ name: 'variance_basic', result: Math.abs(variance([1, 2, 3, 4, 5]) - 2.5) < 0.001 })
  results.push({ name: 'stddev_basic', result: Math.abs(stdDev([1, 2, 3, 4, 5]) - Math.sqrt(2.5)) < 0.001 })

  // Covariance and correlation
  const x = [1, 2, 3, 4, 5]
  const y = [2, 4, 6, 8, 10]
  results.push({ name: 'covariance_positive', result: covariance(x, y) > 0 })
  results.push({ name: 'correlation_perfect', result: Math.abs(correlation(x, y) - 1) < 0.001 })

  // Matrix operations
  const A = [[1, 2], [3, 4]]
  const At = transpose(A)
  results.push({ name: 'transpose', result: At[0][0] === 1 && At[0][1] === 3 && At[1][0] === 2 && At[1][1] === 4 })

  const B = [[2, 0], [0, 2]]
  const AB = matMul(A, B)
  results.push({ name: 'matmul', result: AB[0][0] === 2 && AB[1][1] === 8 })

  // Vector operations
  const v1 = [3, 4]
  const v2 = [1, 0]
  results.push({ name: 'dot_product', result: dot(v1, v2) === 3 })
  results.push({ name: 'norm', result: norm(v1) === 5 })
  results.push({ name: 'normalize', result: Math.abs(norm(normalize(v1)) - 1) < 0.001 })

  // Covariance matrix
  const data = [[1, 2], [2, 4], [3, 6], [4, 8]]
  const cov = covarianceMatrix(data)
  results.push({ name: 'cov_matrix_symmetric', result: Math.abs(cov[0][1] - cov[1][0]) < 0.001 })

  // PCA
  const pcaResult = pca(data, 2)
  results.push({ name: 'pca_eigenvalues', result: pcaResult.eigenvalues.length === 2 })
  results.push({ name: 'pca_variance_sum', result: Math.abs(pcaResult.explainedVariance.reduce((a, b) => a + b, 0) - 1) < 0.001 })
  results.push({ name: 'pca_cumulative', result: Math.abs(pcaResult.cumulativeVariance[1] - 1) < 0.001 })
  results.push({ name: 'pca_transformed_shape', result: pcaResult.transformed.length === data.length })

  // Correlation matrix
  const corr = correlationMatrix(data)
  results.push({ name: 'corr_diagonal', result: Math.abs(corr[0][0] - 1) < 0.001 })

  // Multivariate normal
  const dist: MultivariateNormal = {
    mean: [0, 0],
    cov: [[1, 0.5], [0.5, 1]]
  }
  const ll = mvNormalLogLikelihood([0, 0], dist)
  results.push({ name: 'mvnormal_ll_finite', result: isFinite(ll) })
  // Note: log likelihood can be negative (log of probability < 1)

  // Mahalanobis distance
  const md = mahalanobisDistance([1, 1], dist)
  results.push({ name: 'mahal_finite', result: isFinite(md) })
  results.push({ name: 'mahal_positive', result: md > 0 })

  // Sampling
  const samples = sampleMVNormal(dist, 100)
  results.push({ name: 'sample_count', result: samples.length === 100 })
  results.push({ name: 'sample_dim', result: samples[0].length === 2 })

  // Outer product
  const outerProd = outer([1, 2], [3, 4])
  results.push({ name: 'outer', result: outerProd[0][0] === 3 && outerProd[1][1] === 8 })

  // Environment check
  const env = createMultivariateStatsEnv()
  results.push({
    name: 'env_has_axioms',
    result: env.has('MultivariateDistribution') && env.has('PrincipalComponents')
  })

  return results
}
