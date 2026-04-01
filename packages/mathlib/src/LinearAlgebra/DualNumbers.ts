/**
 * Dual Numbers: Dual numbers, hyperdual numbers, automatic differentiation
 * Inspired by mathlib4's analysis.special_functions.dual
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

export function createDualNumbersEnv(): Environment {
  const env = Environment.empty()
  env.axiom('DualNumber', eSort(lvlSucc(lvlZero)))
  env.axiom('HyperdualNumber', eSort(lvlSucc(lvlZero)))
  env.axiom('AutomaticDiff', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Dual Numbers
// ============================================================================

export interface DualNumber {
  real: number      // Real part
  dual: number      // Dual part (coefficient of epsilon where epsilon^2 = 0)
}

// Create a dual number
export function dual(real: number, dual: number = 0): DualNumber {
  return { real, dual }
}

// Real part
export function realPart(d: DualNumber): number {
  return d.real
}

// Dual part
export function dualPart(d: DualNumber): number {
  return d.dual
}

// Addition
export function addD(a: DualNumber, b: DualNumber): DualNumber {
  return { real: a.real + b.real, dual: a.dual + b.dual }
}

// Subtraction
export function subD(a: DualNumber, b: DualNumber): DualNumber {
  return { real: a.real - b.real, dual: a.dual - b.dual }
}

// Multiplication: (a + a'ε)(b + b'ε) = ab + (ab' + a'b)ε
export function mulD(a: DualNumber, b: DualNumber): DualNumber {
  return {
    real: a.real * b.real,
    dual: a.real * b.dual + a.dual * b.real
  }
}

// Division: (a + a'ε) / (b + b'ε) = a/b + (a'b - ab')/b^2 ε
export function divD(a: DualNumber, b: DualNumber): DualNumber {
  if (b.real === 0) throw new Error('Division by zero')
  return {
    real: a.real / b.real,
    dual: (a.dual * b.real - a.real * b.dual) / (b.real * b.real)
  }
}

// Negation
export function negD(a: DualNumber): DualNumber {
  return { real: -a.real, dual: -a.dual }
}

// Conjugate (dual conjugate: a + bε -> a - bε)
export function conjD(a: DualNumber): DualNumber {
  return { real: a.real, dual: -a.dual }
}

// Norm (squared magnitude)
export function normSqD(a: DualNumber): number {
  return a.real * a.real
}

// Absolute value
export function absD(a: DualNumber): DualNumber {
  return {
    real: Math.abs(a.real),
    dual: a.real >= 0 ? a.dual : -a.dual
  }
}

// ============================================================================
// Elementary Functions for Dual Numbers
// ============================================================================

// exp(a + bε) = e^a + b*e^a ε
export function expD(a: DualNumber): DualNumber {
  const expA = Math.exp(a.real)
  return { real: expA, dual: a.dual * expA }
}

// ln(a + bε) = ln(a) + b/a ε
export function lnD(a: DualNumber): DualNumber {
  if (a.real <= 0) throw new Error('Log of non-positive')
  return { real: Math.log(a.real), dual: a.dual / a.real }
}

// sqrt(a + bε) = sqrt(a) + b/(2*sqrt(a)) ε
export function sqrtD(a: DualNumber): DualNumber {
  if (a.real < 0) throw new Error('Square root of negative')
  const sqrtA = Math.sqrt(a.real)
  return { real: sqrtA, dual: a.dual / (2 * sqrtA) }
}

// sin(a + bε) = sin(a) + b*cos(a) ε
export function sinD(a: DualNumber): DualNumber {
  return { real: Math.sin(a.real), dual: a.dual * Math.cos(a.real) }
}

// cos(a + bε) = cos(a) - b*sin(a) ε
export function cosD(a: DualNumber): DualNumber {
  return { real: Math.cos(a.real), dual: -a.dual * Math.sin(a.real) }
}

// tan(a + bε) = tan(a) + b*sec^2(a) ε
export function tanD(a: DualNumber): DualNumber {
  const cosA = Math.cos(a.real)
  if (cosA === 0) throw new Error('Tan undefined')
  return {
    real: Math.tan(a.real),
    dual: a.dual / (cosA * cosA)
  }
}

// sinh(a + bε)
export function sinhD(a: DualNumber): DualNumber {
  return { real: Math.sinh(a.real), dual: a.dual * Math.cosh(a.real) }
}

// cosh(a + bε)
export function coshD(a: DualNumber): DualNumber {
  return { real: Math.cosh(a.real), dual: a.dual * Math.sinh(a.real) }
}

// tanh(a + bε)
export function tanhD(a: DualNumber): DualNumber {
  const coshA = Math.cosh(a.real)
  return {
    real: Math.tanh(a.real),
    dual: a.dual / (coshA * coshA)
  }
}

// Power: (a + bε)^n = a^n + n*b*a^(n-1) ε
export function powD(base: DualNumber, exponent: number): DualNumber {
  if (base.real === 0 && exponent <= 0) throw new Error('Invalid power')
  const realPart = Math.pow(base.real, exponent)
  const dualPart = exponent * Math.pow(base.real, exponent - 1) * base.dual
  return { real: realPart, dual: dualPart }
}

// Power with dual exponent: base^exp where exp is also dual
export function powDualD(base: DualNumber, exp: DualNumber): DualNumber {
  // base^exp = exp(exp * ln(base))
  return expD(mulD(exp, lnD(base)))
}

// Arcsin
export function asinD(a: DualNumber): DualNumber {
  return {
    real: Math.asin(a.real),
    dual: a.dual / Math.sqrt(1 - a.real * a.real)
  }
}

// Arccos
export function acosD(a: DualNumber): DualNumber {
  return {
    real: Math.acos(a.real),
    dual: -a.dual / Math.sqrt(1 - a.real * a.real)
  }
}

// Arctan
export function atanD(a: DualNumber): DualNumber {
  return {
    real: Math.atan(a.real),
    dual: a.dual / (1 + a.real * a.real)
  }
}

// ============================================================================
// Automatic Differentiation
// ============================================================================

// Evaluate f and its derivative at x using dual numbers
export function diff(f: (x: DualNumber) => DualNumber, x: number): { value: number; derivative: number } {
  const result = f(dual(x, 1))
  return { value: result.real, derivative: result.dual }
}

// Second derivative using dual numbers with nested structure
export function diff2(f: (x: DualNumber) => DualNumber, x: number): { value: number; d1: number; d2: number } {
  // We need to compute f(x + h + k) where h^2 = k^2 = hk = 0
  // This requires hyperdual numbers, but we can approximate
  const h = 1e-8
  const d1 = diff(f, x).derivative
  const d1Plus = diff(f, x + h).derivative
  return {
    value: diff(f, x).value,
    d1: d1,
    d2: (d1Plus - d1) / h
  }
}

// Gradient of multivariate function
export function gradient(f: (xs: DualNumber[]) => DualNumber, xs: number[]): number[] {
  const grad: number[] = []
  for (let i = 0; i < xs.length; i++) {
    const dualXs = xs.map((x, j) => dual(x, i === j ? 1 : 0))
    const result = f(dualXs)
    grad.push(result.dual)
  }
  return grad
}

// Jacobian matrix
export function jacobian(
  fs: ((xs: DualNumber[]) => DualNumber)[],
  xs: number[]
): number[][] {
  return fs.map(f => gradient(f, xs))
}

// ============================================================================
// Hyperdual Numbers (for second derivatives)
// ============================================================================

export interface HyperdualNumber {
  f0: number   // Real part
  f1: number   // First epsilon part (ε1)
  f2: number   // Second epsilon part (ε2)
  f12: number  // ε1*ε2 part
}

export function hyperdual(f0: number, f1: number = 0, f2: number = 0, f12: number = 0): HyperdualNumber {
  return { f0, f1, f2, f12 }
}

// Addition
export function addH(a: HyperdualNumber, b: HyperdualNumber): HyperdualNumber {
  return {
    f0: a.f0 + b.f0,
    f1: a.f1 + b.f1,
    f2: a.f2 + b.f2,
    f12: a.f12 + b.f12
  }
}

// Subtraction
export function subH(a: HyperdualNumber, b: HyperdualNumber): HyperdualNumber {
  return {
    f0: a.f0 - b.f0,
    f1: a.f1 - b.f1,
    f2: a.f2 - b.f2,
    f12: a.f12 - b.f12
  }
}

// Multiplication
export function mulH(a: HyperdualNumber, b: HyperdualNumber): HyperdualNumber {
  return {
    f0: a.f0 * b.f0,
    f1: a.f0 * b.f1 + a.f1 * b.f0,
    f2: a.f0 * b.f2 + a.f2 * b.f0,
    f12: a.f0 * b.f12 + a.f1 * b.f2 + a.f2 * b.f1 + a.f12 * b.f0
  }
}

// Division
export function divH(a: HyperdualNumber, b: HyperdualNumber): HyperdualNumber {
  const b0sq = b.f0 * b.f0
  return {
    f0: a.f0 / b.f0,
    f1: (a.f1 * b.f0 - a.f0 * b.f1) / b0sq,
    f2: (a.f2 * b.f0 - a.f0 * b.f2) / b0sq,
    f12: (a.f12 * b.f0 - a.f0 * b.f12) / b0sq +
         (a.f1 * b.f2 - a.f2 * b.f1) / b0sq
  }
}

// Hyperdual sqrt
export function sqrtH(a: HyperdualNumber): HyperdualNumber {
  const sqrtA = Math.sqrt(a.f0)
  const denom = 2 * sqrtA
  return {
    f0: sqrtA,
    f1: a.f1 / denom,
    f2: a.f2 / denom,
    f12: a.f12 / denom - (a.f1 * a.f2) / (4 * a.f0 * sqrtA)
  }
}

// Hyperdual exp
export function expH(a: HyperdualNumber): HyperdualNumber {
  const e = Math.exp(a.f0)
  return {
    f0: e,
    f1: e * a.f1,
    f2: e * a.f2,
    f12: e * (a.f12 + a.f1 * a.f2)
  }
}

// Hyperdual sin
export function sinH(a: HyperdualNumber): HyperdualNumber {
  const sinA = Math.sin(a.f0)
  const cosA = Math.cos(a.f0)
  return {
    f0: sinA,
    f1: a.f1 * cosA,
    f2: a.f2 * cosA,
    f12: a.f12 * cosA - a.f1 * a.f2 * sinA
  }
}

// Hyperdual cos
export function cosH(a: HyperdualNumber): HyperdualNumber {
  const sinA = Math.sin(a.f0)
  const cosA = Math.cos(a.f0)
  return {
    f0: cosA,
    f1: -a.f1 * sinA,
    f2: -a.f2 * sinA,
    f12: -a.f12 * sinA - a.f1 * a.f2 * cosA
  }
}

// Compute second derivative using hyperdual
export function diff2Hyper(
  f: (x: HyperdualNumber) => HyperdualNumber,
  x: number
): { value: number; d1: number; d2: number } {
  const result = f(hyperdual(x, 1, 1, 0))
  return {
    value: result.f0,
    d1: result.f1,
    d2: result.f12
  }
}

// ============================================================================
// Dual Number Matrix Operations
// ============================================================================

export type DualMatrix = DualNumber[][]

export function createDualMatrix(rows: number, cols: number, fill: DualNumber = dual(0, 0)): DualMatrix {
  return Array(rows).fill(null).map(() => Array(cols).fill(null).map(() => ({ ...fill })))
}

export function matMulD(A: DualMatrix, B: DualMatrix): DualMatrix {
  const m = A.length
  const n = B[0].length
  const k = A[0].length
  const C = createDualMatrix(m, n)
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      for (let l = 0; l < k; l++) {
        C[i][j] = addD(C[i][j], mulD(A[i][l], B[l][j]))
      }
    }
  }
  return C
}

export function matAddD(A: DualMatrix, B: DualMatrix): DualMatrix {
  const m = A.length
  const n = A[0].length
  const C = createDualMatrix(m, n)
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      C[i][j] = addD(A[i][j], B[i][j])
    }
  }
  return C
}

// ============================================================================
// Taylor Series with Dual Numbers
// ============================================================================

// Compute Taylor series: sum_{k=0}^n c_k * x^k / k!
export function taylorD(coeffs: number[], x: DualNumber): DualNumber {
  let result = dual(coeffs[0] || 0, 0)
  let power = dual(1, 0)
  for (let k = 1; k < coeffs.length; k++) {
    power = mulD(power, x)
    const term = mulD(power, dual(coeffs[k] / factorial(k), 0))
    result = addD(result, term)
  }
  return result
}

function factorial(n: number): number {
  if (n <= 1) return 1
  return n * factorial(n - 1)
}

// ============================================================================
// Finite Fields
// ============================================================================

export interface FiniteField {
  p: number
  size: number
  element: (value: number) => FiniteFieldElement
  add: (a: FiniteFieldElement, b: FiniteFieldElement) => FiniteFieldElement
  sub: (a: FiniteFieldElement, b: FiniteFieldElement) => FiniteFieldElement
  mul: (a: FiniteFieldElement, b: FiniteFieldElement) => FiniteFieldElement
  div: (a: FiniteFieldElement, b: FiniteFieldElement) => FiniteFieldElement
  neg: (a: FiniteFieldElement) => FiniteFieldElement
  inv: (a: FiniteFieldElement) => FiniteFieldElement
  pow: (a: FiniteFieldElement, n: number) => FiniteFieldElement
}

export interface FiniteFieldElement {
  value: number
  field: FiniteField
}

export function createFiniteField(p: number): FiniteField {
  const mod = (n: number) => ((n % p) + p) % p

  const field: FiniteField = {
    p,
    size: p,
    element: (value: number) => ({ value: mod(value), field }),
    add: (a, b) => ({ value: mod(a.value + b.value), field }),
    sub: (a, b) => ({ value: mod(a.value - b.value), field }),
    mul: (a, b) => ({ value: mod(a.value * b.value), field }),
    div: (a, b) => {
      if (b.value === 0) throw new Error('Division by zero in finite field')
      // Use Fermat's little theorem: a^(p-1) = 1 mod p for a != 0
      // So a^(-1) = a^(p-2) mod p
      let inv = 1
      for (let i = 0; i < p - 2; i++) {
        inv = mod(inv * b.value)
      }
      return { value: mod(a.value * inv), field }
    },
    neg: (a) => ({ value: mod(-a.value), field }),
    inv: (a) => {
      if (a.value === 0) throw new Error('Cannot invert zero in finite field')
      let inv = 1
      for (let i = 0; i < p - 2; i++) {
        inv = mod(inv * a.value)
      }
      return { value: inv, field }
    },
    pow: (a, n) => {
      if (n === 0) return { value: 1, field }
      let result = 1
      let base = a.value
      let exp = n
      while (exp > 0) {
        if (exp % 2 === 1) {
          result = mod(result * base)
        }
        base = mod(base * base)
        exp = Math.floor(exp / 2)
      }
      return { value: result, field }
    }
  }

  return field
}

// ============================================================================
// Theorems
// ============================================================================

export function runDualNumbersTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Basic arithmetic
  results.push({ name: 'dual_add', result: addD(dual(1, 2), dual(3, 4)).real === 4 && addD(dual(1, 2), dual(3, 4)).dual === 6 })
  results.push({ name: 'dual_sub', result: subD(dual(5, 3), dual(2, 1)).real === 3 && subD(dual(5, 3), dual(2, 1)).dual === 2 })
  results.push({ name: 'dual_mul', result: mulD(dual(2, 3), dual(4, 5)).real === 8 && mulD(dual(2, 3), dual(4, 5)).dual === 22 })
  results.push({ name: 'dual_div', result: divD(dual(6, 3), dual(2, 1)).real === 3 && Math.abs(divD(dual(6, 3), dual(2, 1)).dual) < 0.001 })

  // Epsilon^2 = 0 property
  const eps = dual(0, 1)
  results.push({ name: 'epsilon_squared', result: mulD(eps, eps).real === 0 && mulD(eps, eps).dual === 0 })

  // Exponential
  results.push({
    name: 'exp_dual',
    result: Math.abs(expD(dual(1, 1)).real - Math.E) < 0.001 &&
            Math.abs(expD(dual(1, 1)).dual - Math.E) < 0.001
  })

  // Logarithm
  results.push({
    name: 'ln_dual',
    result: Math.abs(lnD(dual(Math.E, 1)).real - 1) < 0.001 &&
            Math.abs(lnD(dual(Math.E, 1)).dual - 1/Math.E) < 0.001
  })

  // Sqrt
  results.push({
    name: 'sqrt_dual',
    result: Math.abs(sqrtD(dual(4, 1)).real - 2) < 0.001 &&
            Math.abs(sqrtD(dual(4, 1)).dual - 0.25) < 0.001
  })

  // Trig functions
  results.push({
    name: 'sin_dual',
    result: Math.abs(sinD(dual(0, 1)).real) < 0.001 &&
            Math.abs(sinD(dual(0, 1)).dual - 1) < 0.001
  })

  results.push({
    name: 'cos_dual',
    result: Math.abs(cosD(dual(0, 1)).real - 1) < 0.001 &&
            Math.abs(cosD(dual(0, 1)).dual) < 0.001
  })

  // Automatic differentiation: d/dx(x^2) = 2x
  const d1 = diff(x => mulD(x, x), 5)
  results.push({ name: 'diff_x_squared', result: d1.value === 25 && d1.derivative === 10 })

  // d/dx(sin x) = cos x
  const d2 = diff(sinD, 0)
  results.push({ name: 'diff_sin', result: Math.abs(d2.derivative - 1) < 0.001 })

  // d/dx(exp x) = exp x
  const d3 = diff(expD, 1)
  results.push({ name: 'diff_exp', result: Math.abs(d3.derivative - Math.E) < 0.001 })

  // d/dx(ln x) = 1/x
  const d4 = diff(lnD, 2)
  results.push({ name: 'diff_ln', result: Math.abs(d4.derivative - 0.5) < 0.001 })

  // Chain rule: d/dx(sin(x^2)) = 2x*cos(x^2)
  const d5 = diff(x => sinD(mulD(x, x)), 1)
  results.push({ name: 'chain_rule', result: Math.abs(d5.derivative - 2 * Math.cos(1)) < 0.001 })

  // Gradient computation
  const f = (xs: DualNumber[]) => addD(mulD(xs[0], xs[0]), mulD(xs[1], xs[1]))
  const grad = gradient(f, [3, 4])
  results.push({ name: 'gradient', result: grad[0] === 6 && grad[1] === 8 })

  // Hyperdual addition
  results.push({
    name: 'hyperdual_add',
    result: addH(hyperdual(1, 2, 3, 4), hyperdual(5, 6, 7, 8)).f0 === 6
  })

  // Hyperdual multiplication
  results.push({
    name: 'hyperdual_mul',
    result: mulH(hyperdual(2, 1, 1, 0), hyperdual(3, 1, 1, 0)).f0 === 6
  })

  // Conjugate
  results.push({ name: 'conj_dual', result: conjD(dual(3, 4)).dual === -4 })

  // Negation
  results.push({ name: 'neg_dual', result: negD(dual(3, 4)).real === -3 && negD(dual(3, 4)).dual === -4 })

  // Power
  results.push({
    name: 'pow_dual',
    result: Math.abs(powD(dual(2, 1), 3).real - 8) < 0.001 &&
            Math.abs(powD(dual(2, 1), 3).dual - 12) < 0.001
  })

  // atan
  results.push({
    name: 'atan_dual',
    result: Math.abs(atanD(dual(1, 1)).real - Math.PI/4) < 0.001
  })

  // sinh/cosh
  results.push({
    name: 'sinh_dual',
    result: Math.abs(sinhD(dual(0, 1)).real) < 0.001 &&
            Math.abs(sinhD(dual(0, 1)).dual - 1) < 0.001
  })

  results.push({
    name: 'cosh_dual',
    result: Math.abs(coshD(dual(0, 1)).real - 1) < 0.001 &&
            Math.abs(coshD(dual(0, 1)).dual) < 0.001
  })

  // Matrix multiplication with duals
  const A = [[dual(1, 0), dual(2, 0)], [dual(3, 0), dual(4, 0)]]
  const B = [[dual(2, 0), dual(0, 0)], [dual(0, 0), dual(2, 0)]]
  const C = matMulD(A, B)
  results.push({ name: 'mat_mul_dual', result: C[0][0].real === 2 && C[1][1].real === 8 })

  // Environment check
  const env = createDualNumbersEnv()
  results.push({
    name: 'env_has_axioms',
    result: env.has('DualNumber') && env.has('HyperdualNumber') && env.has('AutomaticDiff')
  })

  return results
}
