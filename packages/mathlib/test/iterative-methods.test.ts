/**
 * Tests for Linear Algebra Iterative Methods
 */

import { describe, it, expect } from 'vitest'
import {
  createIterativeMethodsEnv,
  jacobiMethod,
  gaussSeidelMethod,
  sorMethod,
  conjugateGradient,
  gmres,
  bicgstab,
  richardsonIteration,
  steepestDescent,
  preconditionedCG,
  checkConvergence,
  spectralConditionNumber,
  runIterativeMethodsTheorems,
} from '../src/LinearAlgebra/IterativeMethods.js'

describe('Iterative Methods (LinearAlgebra)', () => {
  it('should create iterative methods environment', () => {
    const env = createIterativeMethodsEnv()
    expect(env.has('IterativeSolver')).toBe(true)
    expect(env.has('ConvergenceCriterion')).toBe(true)
    expect(env.has('Preconditioner')).toBe(true)
  })

  // Jacobi method
  it('should solve with Jacobi method', () => {
    // SPD system: [[4,1],[1,3]] * x = [5,4], solution x = [1,1]
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = jacobiMethod(A, b, 1000, 1e-10)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 6)
    expect(result.x[1]).toBeCloseTo(1, 6)
  })

  it('should solve 3x3 system with Jacobi', () => {
    const A = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
    const b = [3, 2, 3] // solution = [1, 1, 1]
    const result = jacobiMethod(A, b, 2000, 1e-8)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 4)
    expect(result.x[1]).toBeCloseTo(1, 4)
    expect(result.x[2]).toBeCloseTo(1, 4)
  })

  // Gauss-Seidel method
  it('should solve with Gauss-Seidel method', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = gaussSeidelMethod(A, b, 1000, 1e-10)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 6)
    expect(result.x[1]).toBeCloseTo(1, 6)
  })

  it('should converge faster than Jacobi for diagonally dominant systems', () => {
    const A = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
    const b = [3, 2, 3]
    const jac = jacobiMethod(A, b, 2000, 1e-8)
    const gs = gaussSeidelMethod(A, b, 2000, 1e-8)
    expect(gs.iterations).toBeLessThanOrEqual(jac.iterations)
  })

  // SOR method
  it('should solve with SOR method', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = sorMethod(A, b, 1.5, 1000, 1e-10)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 6)
    expect(result.x[1]).toBeCloseTo(1, 6)
  })

  it('SOR with omega=1 is same as Gauss-Seidel', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const gs = gaussSeidelMethod(A, b, 100, 1e-10)
    const sor1 = sorMethod(A, b, 1.0, 100, 1e-10)
    expect(sor1.converged).toBe(true)
    expect(sor1.x[0]).toBeCloseTo(gs.x[0], 8)
    expect(sor1.x[1]).toBeCloseTo(gs.x[1], 8)
  })

  // Conjugate Gradient
  it('should solve with Conjugate Gradient', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = conjugateGradient(A, b, 100, 1e-10)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 8)
    expect(result.x[1]).toBeCloseTo(1, 8)
  })

  it('CG should converge in at most n iterations for n x n system', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = conjugateGradient(A, b, 100, 1e-10)
    expect(result.iterations).toBeLessThanOrEqual(2) // 2x2 system
  })

  it('CG should solve 3x3 SPD system', () => {
    const A = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
    const b = [3, 2, 3]
    const result = conjugateGradient(A, b, 100, 1e-10)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 8)
    expect(result.x[1]).toBeCloseTo(1, 8)
    expect(result.x[2]).toBeCloseTo(1, 8)
  })

  // GMRES
  it('should solve with GMRES', () => {
    // Non-symmetric system: [[1,2],[3,4]] * x = [5,11], solution x = [1,2]
    const A = [[1, 2], [3, 4]]
    const b = [5, 11]
    const result = gmres(A, b, 50, 1e-8)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 4)
    expect(result.x[1]).toBeCloseTo(2, 4)
  })

  it('GMRES should handle SPD systems too', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = gmres(A, b, 50, 1e-8)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 4)
    expect(result.x[1]).toBeCloseTo(1, 4)
  })

  // BiCGSTAB
  it('should solve with BiCGSTAB', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = bicgstab(A, b, 1000, 1e-8)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 4)
    expect(result.x[1]).toBeCloseTo(1, 4)
  })

  // Richardson iteration
  it('should solve with Richardson iteration', () => {
    const A = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
    const b = [3, 2, 3]
    // Small omega for stability
    const result = richardsonIteration(A, b, 0.1, 5000, 1e-6)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 3)
    expect(result.x[1]).toBeCloseTo(1, 3)
    expect(result.x[2]).toBeCloseTo(1, 3)
  })

  // Steepest Descent
  it('should solve with Steepest Descent', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const result = steepestDescent(A, b, 5000, 1e-6)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 3)
    expect(result.x[1]).toBeCloseTo(1, 3)
  })

  // Preconditioned CG
  it('should solve with Preconditioned CG (identity preconditioner)', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    const identityPreconditioner = (v: number[]) => [...v]
    const result = preconditionedCG(A, b, identityPreconditioner, 100, 1e-10)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 8)
    expect(result.x[1]).toBeCloseTo(1, 8)
  })

  it('should solve with Preconditioned CG (Jacobi preconditioner)', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    // Jacobi preconditioner: M^{-1} = diag(A)^{-1}
    const jacobiPreconditioner = (v: number[]) => v.map((x, i) => x / A[i][i])
    const result = preconditionedCG(A, b, jacobiPreconditioner, 100, 1e-10)
    expect(result.converged).toBe(true)
    expect(result.x[0]).toBeCloseTo(1, 8)
    expect(result.x[1]).toBeCloseTo(1, 8)
  })

  // Check convergence
  it('should check convergence correctly', () => {
    const A = [[4, 1], [1, 3]]
    const b = [5, 4]
    expect(checkConvergence(A, [1, 1], b, 1e-6)).toBe(true)
    expect(checkConvergence(A, [0, 0], b, 1e-6)).toBe(false)
    expect(checkConvergence(A, [1.0001, 0.9999], b, 1e-3)).toBe(true)
  })

  // Spectral condition number
  it('should estimate spectral condition number', () => {
    // Identity has condition number 1
    const condId = spectralConditionNumber([[1, 0], [0, 1]])
    expect(condId).toBeCloseTo(1, 0)

    // [[2,0],[0,1]] has condition number 2
    const cond2 = spectralConditionNumber([[2, 0], [0, 1]])
    expect(cond2).toBeCloseTo(2, 0)
  })

  // Larger system tests
  it('should solve 4x4 SPD system with CG', () => {
    // Tridiagonal SPD matrix
    const A = [
      [4, -1, 0, 0],
      [-1, 4, -1, 0],
      [0, -1, 4, -1],
      [0, 0, -1, 4],
    ]
    const b = [3, 2, 2, 3] // solution = [1, 1, 1, 1]
    const result = conjugateGradient(A, b, 200, 1e-8)
    expect(result.converged).toBe(true)
    for (let i = 0; i < 4; i++) {
      expect(result.x[i]).toBeCloseTo(1, 6)
    }
  })

  it('should pass all iterative methods theorem tests', () => {
    const results = runIterativeMethodsTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
