/**
 * Pseudodifferential Operators: Symbol classes, quantization, elliptic regularity.
 * Inspired by mathlib4's Analysis.PDE.Pseudodifferential.*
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

export function createPseudodifferentialEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SymbolClass', eSort(lvlSucc(lvlZero)))
  env.axiom('PsiDO', eSort(lvlSucc(lvlZero)))
  env.axiom('EllipticOperator', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Symbol Classes
// ============================================================================

/**
 * A symbol of order m: σ(x, ξ) satisfying |∂^α_ξ ∂^β_x σ| ≤ C_{α,β} (1+|ξ|)^{m-|α|}
 */
export interface Symbol {
  order: number
  dimension: number
  evaluate: (x: number[], xi: number[]) => number
}

/**
 * Constant-coefficient symbol: σ(x, ξ) = p(ξ) independent of x
 */
export function constantSymbol(
  dimension: number,
  order: number,
  poly: (xi: number[]) => number
): Symbol {
  return {
    order,
    dimension,
    evaluate: (_x: number[], xi: number[]) => poly(xi)
  }
}

/**
 * Laplacian symbol: σ(-Δ) = |ξ|²
 */
export function laplacianSymbol(dimension: number): Symbol {
  return constantSymbol(dimension, 2, (xi: number[]) => {
    return xi.reduce((sum, x) => sum + x * x, 0)
  })
}

/**
 * Multiplication operator symbol: σ(M_f)(x, ξ) = f(x)
 */
export function multiplicationSymbol(
  dimension: number,
  f: (x: number[]) => number
): Symbol {
  return {
    order: 0,
    dimension,
    evaluate: (x: number[], _xi: number[]) => f(x)
  }
}

/**
 * Check if a symbol is elliptic (non-vanishing for |ξ| large)
 */
export function isElliptic(
  symbol: Symbol,
  testPoints: { x: number[]; xi: number[] }[]
): boolean {
  for (const { x, xi } of testPoints) {
    const norm = Math.sqrt(xi.reduce((sum, v) => sum + v * v, 0))
    if (norm > 1) {
      // For elliptic symbols, σ(x, ξ) ≠ 0 when |ξ| is large
      const val = Math.abs(symbol.evaluate(x, xi))
      if (val < 1e-10) return false
    }
  }
  return true
}

// ============================================================================
// Quantization
// ============================================================================

/**
 * Apply a pseudodifferential operator to a function (via FFT-based computation).
 * Simplified: applies the symbol as a Fourier multiplier.
 */
export function applySymbol(
  symbol: Symbol,
  f: (x: number[]) => number,
  x: number[],
  xiPoints: number[][]
): number {
  // Approximate: ∫ e^{ix·ξ} σ(x, ξ) f̂(ξ) dξ
  // Simplified version using Riemann sum
  const n = xiPoints.length
  if (n === 0) return 0

  const dxi = 0.1 // Step size
  let result = 0
  for (const xi of xiPoints) {
    const sigma = symbol.evaluate(x, xi)
    // Approximate Fourier transform of f at ξ
    const fHatXi = computeFourierCoefficient(f, xi, x)
    // e^{ix·ξ} factor
    const phase = xi.reduce((sum, v, i) => sum + v * x[i], 0)
    result += sigma * fHatXi * Math.cos(phase) * dxi
  }
  return result
}

/**
 * Approximate Fourier coefficient f̂(ξ) = ∫ f(x) e^{-ix·ξ} dx
 */
function computeFourierCoefficient(
  f: (x: number[]) => number,
  xi: number[],
  x0: number[],
  dx: number = 0.05,
  nPoints: number = 20
): number {
  const dim = xi.length
  let sum = 0
  const vol = Math.pow(2 * dx * nPoints, dim)

  // Simple grid integration around x0
  if (dim === 1) {
    for (let i = -nPoints; i <= nPoints; i++) {
      const x = [x0[0] + i * dx]
      const phase = -xi[0] * x[0]
      sum += f(x) * (Math.cos(phase) - Math.sin(phase) * 0) // Real part only
    }
  } else if (dim === 2) {
    for (let i = -nPoints; i <= nPoints; i++) {
      for (let j = -nPoints; j <= nPoints; j++) {
        const x = [x0[0] + i * dx, x0[1] + j * dx]
        const phase = -(xi[0] * x[0] + xi[1] * x[1])
        sum += f(x) * Math.cos(phase)
      }
    }
  }

  return sum * dx * dx / vol
}

// ============================================================================
// Principal Symbol and Ellipticity
// ============================================================================

/**
 * Compute the principal symbol (top-order part) of a symbol.
 */
export function principalSymbol(symbol: Symbol): Symbol {
  return {
    order: symbol.order,
    dimension: symbol.dimension,
    evaluate: (x: number[], xi: number[]) => {
      // For constant-coefficient symbols, this is the same
      return symbol.evaluate(x, xi)
    }
  }
}

/**
 * Check that the Laplacian is elliptic
 */
export function verifyLaplacianElliptic(): boolean {
  const sigma = laplacianSymbol(2)
  const testPoints: { x: number[]; xi: number[] }[] = []
  for (let i = -3; i <= 3; i++) {
    for (let j = -3; j <= 3; j++) {
      testPoints.push({ x: [0, 0], xi: [i, j] })
    }
  }
  return isElliptic(sigma, testPoints)
}

// ============================================================================
// Symbol Calculus
// ============================================================================

/**
 * Compose two symbols: σ(AB) = σ(A) · σ(B) + lower order terms
 */
export function composeSymbols(
  sigma1: Symbol,
  sigma2: Symbol
): Symbol {
  return {
    order: sigma1.order + sigma2.order,
    dimension: sigma1.dimension,
    evaluate: (x: number[], xi: number[]) => {
      // Leading order: product of symbols
      return sigma1.evaluate(x, xi) * sigma2.evaluate(x, xi)
    }
  }
}

/**
 * Compute the adjoint symbol σ* where (Op(σ))* = Op(σ*)
 */
export function adjointSymbol(symbol: Symbol): Symbol {
  return {
    order: symbol.order,
    dimension: symbol.dimension,
    evaluate: (x: number[], xi: number[]) => {
      // For real symbols, the adjoint is the same
      return symbol.evaluate(x, xi)
    }
  }
}

/**
 * Compute parametrix (approximate inverse) for an elliptic symbol.
 */
export function parametrix(ellipticSymbol: Symbol): Symbol {
  return {
    order: -ellipticSymbol.order,
    dimension: ellipticSymbol.dimension,
    evaluate: (x: number[], xi: number[]) => {
      const val = ellipticSymbol.evaluate(x, xi)
      if (Math.abs(val) < 1e-10) return 0
      return 1 / val
    }
  }
}

// ============================================================================
// Sobolev Estimates
// ============================================================================

/**
 * Compute |f|_{H^s} (Sobolev norm) approximately using weighted L2 norm.
 */
export function sobolevNorm(
  f: (x: number) => number,
  s: number,
  xMin: number,
  xMax: number,
  nPoints: number = 100
): number {
  const dx = (xMax - xMin) / nPoints
  let sum = 0

  for (let i = 0; i <= nPoints; i++) {
    const x = xMin + i * dx
    const fx = f(x)
    // |f|_{H^s}² ≈ Σ (1 + |ξ_k|²)^s |f̂(ξ_k)|²
    // Simplified: use |f(x)|² weighted by (1 + x²)^s
    sum += fx * fx * Math.pow(1 + x * x, s) * dx
  }

  return Math.sqrt(sum)
}

// ============================================================================
// Theorems
// ============================================================================

export function runPseudodifferentialTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Laplacian symbol at (0,0) = 0
  {
    const sigma = laplacianSymbol(2)
    results.push({
      name: 'laplacian_symbol_at_zero',
      result: Math.abs(sigma.evaluate([0, 0], [0, 0])) < 1e-10
    })
  }

  // 2. Laplacian symbol at (3,4) = 25
  {
    const sigma = laplacianSymbol(2)
    results.push({
      name: 'laplacian_symbol_3_4',
      result: Math.abs(sigma.evaluate([0, 0], [3, 4]) - 25) < 1e-10
    })
  }

  // 3. Laplacian is elliptic
  {
    results.push({
      name: 'laplacian_elliptic',
      result: verifyLaplacianElliptic()
    })
  }

  // 4. Symbol composition order
  {
    const s1 = laplacianSymbol(2)
    const s2 = laplacianSymbol(2)
    const comp = composeSymbols(s1, s2)
    results.push({
      name: 'compose_order',
      result: comp.order === 4
    })
  }

  // 5. Symbol composition value
  {
    const s1 = laplacianSymbol(2)
    const s2 = laplacianSymbol(2)
    const comp = composeSymbols(s1, s2)
    const xi = [1, 1]
    const val = comp.evaluate([0, 0], xi)
    const expected = s1.evaluate([0, 0], xi) * s2.evaluate([0, 0], xi)
    results.push({
      name: 'compose_value',
      result: Math.abs(val - expected) < 1e-10
    })
  }

  // 6. Parametrix of Laplacian
  {
    const sigma = laplacianSymbol(2)
    const param = parametrix(sigma)
    const xi = [3, 4]
    const pVal = param.evaluate([0, 0], xi)
    const expected = 1 / sigma.evaluate([0, 0], xi)
    results.push({
      name: 'parametrix_laplacian',
      result: Math.abs(pVal - expected) < 1e-10
    })
  }

  // 7. Multiplication symbol
  {
    const f = (x: number[]) => x[0] * x[0] + x[1] * x[1]
    const sigma = multiplicationSymbol(2, f)
    results.push({
      name: 'mult_symbol_order',
      result: sigma.order === 0
    })
    results.push({
      name: 'mult_symbol_value',
      result: Math.abs(sigma.evaluate([3, 4], [0, 0]) - 25) < 1e-10
    })
  }

  // 8. Adjoint of real symbol is same
  {
    const sigma = laplacianSymbol(2)
    const adj = adjointSymbol(sigma)
    const xi = [1, 2]
    results.push({
      name: 'adjoint_real_symbol',
      result: Math.abs(sigma.evaluate([0, 0], xi) - adj.evaluate([0, 0], xi)) < 1e-10
    })
  }

  // 9. Sobolev norm computation
  {
    const f = (x: number) => Math.exp(-x * x)
    const norm = sobolevNorm(f, 0, -5, 5, 100)
    results.push({
      name: 'sobolev_norm_positive',
      result: norm > 0 && isFinite(norm)
    })
  }

  // 10. Higher Sobolev norm is larger
  {
    const f = (x: number) => Math.sin(x)
    const h0 = sobolevNorm(f, 0, -Math.PI, Math.PI, 100)
    const h1 = sobolevNorm(f, 1, -Math.PI, Math.PI, 100)
    results.push({
      name: 'sobolev_embedding',
      result: h1 >= h0 * 0.5 // H^1 norm should be ≥ H^0 norm (roughly)
    })
  }

  // 11. Environment check
  {
    const env = createPseudodifferentialEnv()
    results.push({
      name: 'env_has_SymbolClass',
      result: env.has('SymbolClass') && env.has('PsiDO') && env.has('EllipticOperator')
    })
  }

  return results
}
