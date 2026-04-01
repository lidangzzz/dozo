/**
 * Tests for Functional Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createFunctionalAnalysisEnv,
  hilbertSpace,
  orthogonalProjection,
  gramSchmidt,
  isOrthonormal,
  operatorNorm,
  isContraction,
  operatorSpectralRadius,
  banachFixedPoint,
  verifyContraction,
  rieszRepresenter,
  spectralDecomposition,
  hahnBanachExtend,
  uniformBoundedness,
  runFunctionalAnalysisTheorems
} from '../src/Analysis/FunctionalAnalysis'

describe('Functional Analysis', () => {
  it('should create environment', () => {
    const env = createFunctionalAnalysisEnv()
    expect(env.has('HilbertSpace')).toBe(true)
    expect(env.has('BanachSpace')).toBe(true)
    expect(env.has('BoundedOperator')).toBe(true)
  })

  // --- Hilbert Space ---

  it('should compute inner product', () => {
    const H = hilbertSpace(3)
    expect(H.innerProduct([1, 0, 0], [0, 1, 0])).toBeCloseTo(0, 8)
    expect(H.innerProduct([1, 2, 3], [4, 5, 6])).toBeCloseTo(32, 8)
  })

  it('should compute norm from inner product', () => {
    const H = hilbertSpace(3)
    expect(H.norm([3, 4, 0])).toBeCloseTo(5, 8)
    expect(H.norm([1, 0, 0])).toBeCloseTo(1, 8)
  })

  it('should project onto a vector', () => {
    const H = hilbertSpace(3)
    const proj = H.projection([3, 4, 0], [1, 0, 0])
    expect(proj[0]).toBeCloseTo(3, 8)
    expect(proj[1]).toBeCloseTo(0, 8)
    expect(proj[2]).toBeCloseTo(0, 8)
  })

  it('should perform orthogonal projection onto a subspace', () => {
    const v = [1, 2, 3]
    const subspace = [[1, 0, 0], [0, 1, 0]]
    const proj = orthogonalProjection(v, subspace)
    expect(proj[0]).toBeCloseTo(1, 8)
    expect(proj[1]).toBeCloseTo(2, 8)
    expect(proj[2]).toBeCloseTo(0, 8)
    // Residual should be orthogonal to subspace
    const residual = [v[0] - proj[0], v[1] - proj[1], v[2] - proj[2]]
    for (const s of subspace) {
      let d = 0
      for (let i = 0; i < residual.length; i++) d += residual[i] * s[i]
      expect(Math.abs(d)).toBeLessThan(1e-8)
    }
  })

  it('should perform Gram-Schmidt orthogonalization', () => {
    const vectors = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    const ortho = gramSchmidt(vectors)
    expect(ortho.length).toBe(3)
    expect(isOrthonormal(ortho)).toBe(true)
  })

  it('should detect orthonormal sets', () => {
    expect(isOrthonormal([[1, 0], [0, 1]])).toBe(true)
    expect(isOrthonormal([[1, 0], [1, 0]])).toBe(false)
    expect(isOrthonormal([[2, 0], [0, 1]])).toBe(false)
  })

  // --- Bounded Operators ---

  it('should compute operator norm of identity', () => {
    expect(operatorNorm([[1, 0], [0, 1]])).toBeCloseTo(1, 4)
  })

  it('should compute operator norm of zero matrix', () => {
    expect(operatorNorm([[0, 0], [0, 0]])).toBeCloseTo(0, 8)
  })

  it('should compute operator norm of scaling matrix', () => {
    const A = [[3, 0], [0, 4]]
    expect(operatorNorm(A)).toBeCloseTo(4, 2)
  })

  it('should detect contractions', () => {
    expect(isContraction([[0.5, 0], [0, 0.3]])).toBe(true)
    expect(isContraction([[1, 0], [0, 1]])).toBe(false)
    expect(isContraction([[2, 0], [0, 1]])).toBe(false)
  })

  it('should compute spectral radius', () => {
    const A = [[3, 0], [0, -2]]
    expect(operatorSpectralRadius(A)).toBeCloseTo(3, 2)
  })

  it('should bound spectral radius by operator norm', () => {
    const A = [[2, 1], [1, 0]]
    const sr = operatorSpectralRadius(A)
    const on = operatorNorm(A)
    expect(sr).toBeLessThanOrEqual(on + 1e-6)
  })

  // --- Banach Fixed Point ---

  it('should find fixed point of x -> x/2', () => {
    const fp = banachFixedPoint(x => x / 2, 10, 1e-10)
    expect(Math.abs(fp)).toBeLessThan(1e-8)
  })

  it('should find fixed point of x -> cos(x)', () => {
    const fp = banachFixedPoint(Math.cos, 0, 1e-10)
    expect(Math.abs(Math.cos(fp) - fp)).toBeLessThan(1e-8)
  })

  it('should verify contraction for cos(x) on [0,1]', () => {
    expect(verifyContraction(Math.cos, 0, 1)).toBe(true)
  })

  it('should reject non-contraction', () => {
    expect(verifyContraction(x => 2 * x, -1, 1)).toBe(false)
  })

  // --- Riesz Representation ---

  it('should find Riesz representer for standard basis functional', () => {
    const functional = (v: number[]) => v[0]
    const basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    const z = rieszRepresenter(functional, basis)
    expect(z[0]).toBeCloseTo(1, 4)
    expect(z[1]).toBeCloseTo(0, 4)
    expect(z[2]).toBeCloseTo(0, 4)
  })

  it('should find Riesz representer for general functional', () => {
    const w = [1, 2, 3]
    const functional = (v: number[]) => {
      let s = 0
      for (let i = 0; i < v.length; i++) s += w[i] * v[i]
      return s
    }
    const basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    const z = rieszRepresenter(functional, basis)
    for (let i = 0; i < 3; i++) {
      expect(z[i]).toBeCloseTo(w[i], 4)
    }
  })

  // --- Spectral Theorem ---

  it('should decompose symmetric 2x2 matrix', () => {
    const M = [[2, 1], [1, 2]]
    const { eigenvalues, eigenvectors } = spectralDecomposition(M)
    const sorted = [...eigenvalues].sort((a, b) => b - a)
    expect(sorted[0]).toBeCloseTo(3, 1)
    expect(sorted[1]).toBeCloseTo(1, 1)
    // Verify eigenvectors are orthonormal
    expect(isOrthonormal(eigenvectors)).toBe(true)
  })

  it('should satisfy Av = lambda*v for eigenpairs', () => {
    const M = [[4, 1], [1, 3]]
    const { eigenvalues, eigenvectors } = spectralDecomposition(M)
    for (let i = 0; i < eigenvalues.length; i++) {
      const Av = eigenvectors[i].map((_, r) =>
        M[r].reduce((s, val, c) => s + val * eigenvectors[i][c], 0)
      )
      const lv = eigenvectors[i].map(x => x * eigenvalues[i])
      for (let j = 0; j < Av.length; j++) {
        expect(Av[j]).toBeCloseTo(lv[j], 1)
      }
    }
  })

  it('should reconstruct matrix from spectral decomposition', () => {
    const M = [[4, 1], [1, 3]]
    const { eigenvalues, eigenvectors } = spectralDecomposition(M)
    // Reconstruct: A = sum lambda_i * v_i * v_i^T
    const recon = [[0, 0], [0, 0]]
    for (let i = 0; i < eigenvalues.length; i++) {
      for (let r = 0; r < 2; r++) {
        for (let c = 0; c < 2; c++) {
          recon[r][c] += eigenvalues[i] * eigenvectors[i][r] * eigenvectors[i][c]
        }
      }
    }
    for (let r = 0; r < 2; r++) {
      for (let c = 0; c < 2; c++) {
        expect(recon[r][c]).toBeCloseTo(M[r][c], 1)
      }
    }
  })

  // --- Hahn-Banach ---

  it('should extend functional preserving norm', () => {
    const subspace = [[1, 1]]
    const functional = [2]
    const ext = hahnBanachExtend(functional, subspace)
    // Check value on subspace: ext . [1,1] should equal 2
    const val = ext[0] * 1 + ext[1] * 1
    expect(val).toBeCloseTo(2, 4)
    // Norm should be preserved
    const extNorm = Math.sqrt(ext[0] * ext[0] + ext[1] * ext[1])
    const origNorm = Math.abs(2) / Math.sqrt(2)
    expect(extNorm).toBeCloseTo(origNorm, 4)
  })

  it('should extend functional in R^3', () => {
    const subspace = [[1, 0, 0], [0, 1, 0]]
    const functional = [3, 4]
    const ext = hahnBanachExtend(functional, subspace)
    // ext . [1,0,0] = 3 and ext . [0,1,0] = 4
    expect(ext[0]).toBeCloseTo(3, 4)
    expect(ext[1]).toBeCloseTo(4, 4)
  })

  // --- Uniform Boundedness ---

  it('should confirm bounded collection is bounded', () => {
    const ops = [
      [[1, 0], [0, 1]],
      [[2, 0], [0, 0.5]],
      [[0.1, 0], [0, 0.1]]
    ]
    expect(uniformBoundedness(ops, 1e-8)).toBe(true)
  })

  it('should handle empty operator collection', () => {
    expect(uniformBoundedness([], 1e-8)).toBe(true)
  })

  it('should handle single operator', () => {
    const ops = [[[1, 2], [3, 4]]]
    expect(uniformBoundedness(ops, 1e-8)).toBe(true)
  })

  // --- All theorem tests ---

  it('should pass all functional analysis theorem tests', () => {
    const results = runFunctionalAnalysisTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
