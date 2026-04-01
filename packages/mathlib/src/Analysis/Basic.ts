/**
 * Analysis: limits, continuity, derivatives
 * Inspired by mathlib4's Analysis.*
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

export function createAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Filter', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))
  env.axiom('Tendsto', eSort(lvlZero))
  return env
}

// Type for sequences (Nat -> Real)
export type Sequence = (n: number) => number
// Type for functions (Real -> Real)
export type RealFn = (x: number) => number

// Limits
export function limitSeq(f: Sequence, eps: number = 1e-6, maxIter: number = 10000): number | null {
  // Try to find the limit by checking convergence
  let prev = f(0)
  for (let n = 1; n < maxIter; n++) {
    const curr = f(n)
    if (Math.abs(curr - prev) < eps) {
      // Verify stability over next 50 iterations
      let stable = true
      for (let k = n + 1; k < n + 50 && k < maxIter; k++) {
        if (Math.abs(f(k) - curr) > eps) {
          stable = false
          break
        }
      }
      if (stable) return curr
    }
    prev = curr
  }
  return null
}

export function limitFn(f: RealFn, a: number, eps: number = 1e-8): number | null {
  // Numerical limit as x -> a using symmetric approach
  const deltas = [1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]
  const vals: number[] = []

  for (const d of deltas) {
    vals.push((f(a + d) + f(a - d)) / 2)
  }

  // Check if values stabilize
  for (let i = vals.length - 1; i > 0; i--) {
    if (Math.abs(vals[i] - vals[i - 1]) > eps * 10) {
      if (i === vals.length - 1) return null
      break
    }
  }

  return vals[vals.length - 1]
}

// Derivative (numerical)
export function derivative(f: RealFn, x: number, h: number = 1e-8): number {
  return (f(x + h) - f(x - h)) / (2 * h)
}

// Second derivative
export function secondDerivative(f: RealFn, x: number, h: number = 1e-6): number {
  return (f(x + h) - 2 * f(x) + f(x - h)) / (h * h)
}

// Nth derivative
export function nthDerivative(f: RealFn, x: number, n: number, h: number = 1e-4): number {
  if (n === 0) return f(x)
  if (n === 1) return derivative(f, x, h)
  const df = (x: number) => derivative(f, x, h)
  return nthDerivative(df, x, n - 1, h)
}

// Integral (numerical, Simpson's rule)
export function integral(f: RealFn, a: number, b: number, n: number = 1000): number {
  if (n % 2 !== 0) n++
  const h = (b - a) / n
  let sum = f(a) + f(b)
  for (let i = 1; i < n; i++) {
    const x = a + i * h
    sum += (i % 2 === 0 ? 2 : 4) * f(x)
  }
  return sum * h / 3
}

// Continuity check (numerical)
export function isContinuous(f: RealFn, x: number, _eps: number = 1e-6): boolean {
  const deltas = [1e-2, 1e-4, 1e-6, 1e-8]
  const diffs: number[] = []
  const fx = f(x)
  for (const d of deltas) {
    diffs.push(Math.abs(f(x + d) - fx) + Math.abs(f(x - d) - fx))
  }
  // Continuous if differences decrease as delta decreases
  for (let i = 1; i < diffs.length; i++) {
    if (diffs[i] > diffs[i - 1] * 10 && diffs[i] > 1e-10) return false
  }
  return true
}

// Taylor series
export function taylorSeries(f: RealFn, a: number, n: number): number[] {
  const coefficients: number[] = []
  let factorial = 1
  for (let k = 0; k <= n; k++) {
    if (k > 0) factorial *= k
    coefficients.push(nthDerivative(f, a, k) / factorial)
  }
  return coefficients
}

// Evaluate polynomial from coefficients
export function evalPolynomial(coeffs: number[], x: number): number {
  let result = 0
  for (let i = coeffs.length - 1; i >= 0; i--) {
    result = result * x + coeffs[i]
  }
  return result
}

// Mean value theorem: check if there exists c in [a,b] where f'(c) = (f(b)-f(a))/(b-a)
export function meanValueTheoremCheck(f: RealFn, a: number, b: number, steps: number = 1000): boolean {
  const slope = (f(b) - f(a)) / (b - a)
  const h = (b - a) / steps
  for (let i = 0; i <= steps; i++) {
    const c = a + i * h
    if (Math.abs(derivative(f, c) - slope) < 1e-4) return true
  }
  return false
}

// Convexity check
export function isConvex(f: RealFn, a: number, b: number, steps: number = 100): boolean {
  const h = (b - a) / steps
  for (let i = 1; i < steps; i++) {
    const x = a + i * h
    if (secondDerivative(f, x) < -1e-6) return false
  }
  return true
}

// Supremum (numerical approximation)
export function supremum(f: RealFn, a: number, b: number, steps: number = 10000): number {
  let sup = -Infinity
  const h = (b - a) / steps
  for (let i = 0; i <= steps; i++) {
    const x = a + i * h
    sup = Math.max(sup, f(x))
  }
  return sup
}

// Infimum (numerical approximation)
export function infimum(f: RealFn, a: number, b: number, steps: number = 10000): number {
  let inf = Infinity
  const h = (b - a) / steps
  for (let i = 0; i <= steps; i++) {
    const x = a + i * h
    inf = Math.min(inf, f(x))
  }
  return inf
}

// Theorems (numerical verification)
export function linearity_of_derivative(f: RealFn, g: RealFn, x: number): boolean {
  const a = 3, b = 5
  const lhs = derivative((t) => a * f(t) + b * g(t), x)
  const rhs = a * derivative(f, x) + b * derivative(g, x)
  return Math.abs(lhs - rhs) < 1e-4
}

export function product_rule(f: RealFn, g: RealFn, x: number): boolean {
  const lhs = derivative((t) => f(t) * g(t), x)
  const rhs = derivative(f, x) * g(x) + f(x) * derivative(g, x)
  return Math.abs(lhs - rhs) < 1e-4
}

export function chain_rule(f: RealFn, g: RealFn, x: number): boolean {
  const lhs = derivative((t) => f(g(t)), x)
  const rhs = derivative(f, g(x)) * derivative(g, x)
  return Math.abs(lhs - rhs) < 1e-4
}

export function power_rule(n: number, x: number): boolean {
  const f = (t: number) => Math.pow(t, n)
  const lhs = derivative(f, x)
  const rhs = n * Math.pow(x, n - 1)
  return Math.abs(lhs - rhs) < 1e-4
}

export function fundamental_theorem(x: number): boolean {
  // d/dx integral(0, x, t^2 dt) = x^2
  const f = (t: number) => t * t
  const F = (x: number) => integral(f, 0, x)
  const lhs = derivative(F, x)
  const rhs = f(x)
  return Math.abs(lhs - rhs) < 1e-3
}

export function linearity_of_integral(f: RealFn, g: RealFn, a: number, b: number): boolean {
  const c = 3, d = 5
  const lhs = integral((t) => c * f(t) + d * g(t), a, b)
  const rhs = c * integral(f, a, b) + d * integral(g, a, b)
  return Math.abs(lhs - rhs) < 1e-3
}

export function integral_additivity(f: RealFn, a: number, b: number, c: number): boolean {
  const lhs = integral(f, a, c)
  const rhs = integral(f, a, b) + integral(f, b, c)
  return Math.abs(lhs - rhs) < 1e-3
}

export function integral_bounds(f: RealFn, a: number, b: number): boolean {
  const inf = infimum(f, a, b)
  const sup = supremum(f, a, b)
  const int = integral(f, a, b)
  return int >= inf * (b - a) - 1e-3 && int <= sup * (b - a) + 1e-3
}

export function taylor_exp_check(): boolean {
  // Verify Taylor series approximation of e^x manually
  // e^x ≈ 1 + x + x²/2 + x³/6 + x⁴/24 + x⁵/120
  const coeffs = [1, 1, 1/2, 1/6, 1/24, 1/120]
  for (let x = -0.5; x <= 0.5; x += 0.25) {
    const approx = evalPolynomial(coeffs, x)
    if (Math.abs(approx - Math.exp(x)) > 0.01) return false
  }
  return true
}

export function continuity_preserves_sign(f: RealFn, x: number): boolean {
  if (!isContinuous(f, x)) return true // vacuous
  const fx = f(x)
  if (Math.abs(fx) < 1e-8) return true // at zero, no sign
  const sign = fx > 0
  // Check nearby points have same sign
  for (const d of [1e-3, 1e-4, 1e-5]) {
    if (f(x + d) * fx < -1e-8) return false
    if (f(x - d) * fx < -1e-8) return false
  }
  return true
}

export function runAnalysisTheorems(): { name: string; result: boolean }[] {
  const f = (x: number) => x * x
  const g = (x: number) => Math.sin(x)
  const h = (x: number) => Math.exp(x)

  return [
    { name: 'linearity_of_derivative', result: linearity_of_derivative(f, g, 1.0) },
    { name: 'product_rule', result: product_rule(f, g, 1.0) },
    { name: 'chain_rule', result: chain_rule(h, f, 0.5) },
    { name: 'power_rule', result: power_rule(3, 2.0) },
    { name: 'fundamental_theorem', result: fundamental_theorem(1.0) },
    { name: 'linearity_of_integral', result: linearity_of_integral(f, g, 0, 1) },
    { name: 'integral_additivity', result: integral_additivity(f, 0, 1, 2) },
    { name: 'integral_bounds', result: integral_bounds(f, 0, 1) },
    { name: 'taylor_exp_check', result: taylor_exp_check() },
    { name: 'continuity_preserves_sign', result: continuity_preserves_sign(h, 1.0) },
    { name: 'mean_value_theorem', result: meanValueTheoremCheck(f, 0, 2) },
    { name: 'isConvex_x2', result: isConvex(f, -1, 1) },
  ]
}
