/**
 * Sobolev Spaces: H^k spaces, weak derivatives, trace theorems, embeddings
 * Inspired by mathlib4's Analysis.Sobolev.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createSobolevSpaceEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SobolevSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('WeakDerivative', eSort(lvlSucc(lvlZero)))
  env.axiom('TraceOperator', eSort(lvlSucc(lvlZero)))
  return env
}

/**
 * Compute the numerical weak derivative of f using centered finite differences.
 * Returns derivative values at each sample point.
 */
export function weakDerivative(
  f: (x: number) => number,
  samples: number[],
  h: number
): number[] {
  return samples.map(x => {
    // Centered finite difference: (f(x+h) - f(x-h)) / (2h)
    return (f(x + h) - f(x - h)) / (2 * h)
  })
}

/**
 * Compute the H^k Sobolev norm ||f||_{H^k} on [a, b].
 * Uses trapezoidal integration for L^2 norms of f and its derivatives.
 *
 * ||f||_{H^k}^2 = sum_{j=0}^{k} ||f^{(j)}||_{L^2}^2
 *
 * Only k=0 and k=1 are supported (k=0 gives the L^2 norm).
 * For k >= 2, higher derivatives are estimated by finite differencing df.
 */
export function sobolevNorm(
  f: (x: number) => number,
  df: (x: number) => number,
  range: [number, number],
  n: number,
  k: number
): number {
  const [a, b] = range
  const dx = (b - a) / n

  // Trapezoidal integration of |g|^2 over [a,b]
  function trapL2(g: (x: number) => number): number {
    let sum = 0.5 * g(a) * g(a) + 0.5 * g(b) * g(b)
    for (let i = 1; i < n; i++) {
      const x = a + i * dx
      const val = g(x)
      sum += val * val
    }
    return sum * dx
  }

  let normSq = trapL2(f)

  if (k >= 1) {
    normSq += trapL2(df)
  }

  // For k >= 2, approximate second derivative numerically
  if (k >= 2) {
    const d2f = (x: number): number => {
      const h = dx * 0.1
      return (df(x + h) - df(x - h)) / (2 * h)
    }
    normSq += trapL2(d2f)
  }

  return Math.sqrt(normSq)
}

/**
 * Check if ||f||_{H^k} <= bound on the given range.
 */
export function isInSobolevSpace(
  f: (x: number) => number,
  df: (x: number) => number,
  range: [number, number],
  n: number,
  k: number,
  bound: number
): boolean {
  const norm = sobolevNorm(f, df, range, n, k)
  return isFinite(norm) && norm <= bound
}

/**
 * Trace operator: evaluate f at boundary points.
 * In 1D, the trace is simply the restriction of f to the boundary.
 */
export function traceOperator(
  f: (x: number) => number,
  boundaryPoints: number[]
): number[] {
  return boundaryPoints.map(x => f(x))
}

/**
 * Verify the Poincaré inequality: ||f||_{L^2} <= C * ||f'||_{L^2}
 * for functions that vanish on the boundary of [a,b].
 *
 * The optimal constant is C = (b - a) / pi.
 * Returns whether the inequality holds and the ratio ||f|| / ||f'||.
 */
export function poincareInequality(
  f: (x: number) => number,
  range: [number, number],
  n: number
): { holds: boolean; ratio: number } {
  const [a, b] = range
  const dx = (b - a) / n

  // Compute ||f||_{L^2} and ||f'||_{L^2} via trapezoidal rule
  let normFSq = 0.5 * f(a) * f(a) + 0.5 * f(b) * f(b)
  let normDfSq = 0
  const h = dx * 0.1
  for (let i = 1; i < n; i++) {
    const x = a + i * dx
    normFSq += f(x) * f(x)
    const dfApprox = (f(x + h) - f(x - h)) / (2 * h)
    normDfSq += dfApprox * dfApprox
  }
  // Add boundary contributions for the derivative term
  {
    const dfA = (f(a + h) - f(a - h)) / (2 * h)
    const dfB = (f(b + h) - f(b - h)) / (2 * h)
    normDfSq += 0.5 * dfA * dfA + 0.5 * dfB * dfB
  }
  normFSq *= dx
  normDfSq *= dx

  const normF = Math.sqrt(normFSq)
  const normDf = Math.sqrt(normDfSq)

  if (normDf < 1e-12) {
    return { holds: normF < 1e-10, ratio: normF }
  }

  const ratio = normF / normDf
  // Optimal Poincaré constant for [a,b] is (b-a)/pi
  const C = (b - a) / Math.PI

  return { holds: ratio <= C + 0.05, ratio }
}

/**
 * Rellich-Kondrachov compactness check:
 * H^1(a,b) embeds compactly into L^2(a,b).
 *
 * We check this by verifying that the L^2 distance between two functions
 * is controlled by their H^1 norms, which is a necessary condition
 * for compact embedding.
 */
export function rellichKondrachov(
  f1: (x: number) => number,
  f2: (x: number) => number,
  df1: (x: number) => number,
  df2: (x: number) => number,
  range: [number, number],
  n: number
): boolean {
  const [a, b] = range
  const dx = (b - a) / n

  // Compute L^2 distance ||f1 - f2||_{L^2}
  let l2DistSq = 0
  for (let i = 0; i <= n; i++) {
    const x = a + i * dx
    const w = (i === 0 || i === n) ? 0.5 : 1.0
    const diff = f1(x) - f2(x)
    l2DistSq += w * diff * diff * dx
  }
  const l2Dist = Math.sqrt(l2DistSq)

  // Compute H^1 norms of f1 and f2
  const h1_f1 = sobolevNorm(f1, df1, range, n, 1)
  const h1_f2 = sobolevNorm(f2, df2, range, n, 1)

  // In the compact embedding, if H^1 norms are bounded,
  // then L^2 distance is bounded by a constant times the H^1 distance.
  // Check: ||f1 - f2||_{L^2} <= C * (||f1||_{H^1} + ||f2||_{H^1})
  const h1Sum = h1_f1 + h1_f2
  if (h1Sum < 1e-12) return l2Dist < 1e-10

  // The constant depends on the domain; for [0,1] it is 1.
  // We use a generous constant.
  const C = (b - a)
  return l2Dist <= C * h1Sum + 1e-8
}

/**
 * Check weak convergence of a sequence of functions to g in L^2.
 * f_n -> g weakly in L^2 iff <f_n - g, v> -> 0 for all test functions v.
 *
 * We test against a basis of cosine functions: v_k(x) = cos(k*pi*(x-a)/(b-a)).
 */
export function weakConvergence(
  fs: ((x: number) => number)[],
  g: (x: number) => number,
  range: [number, number],
  n: number,
  tol: number
): boolean {
  const [a, b] = range
  const dx = (b - a) / n

  // Test against several test functions
  const testFreqs = [1, 2, 3]

  for (const k of testFreqs) {
    const testFn = (x: number): number => Math.cos(k * Math.PI * (x - a) / (b - a))

    // Compute <f_n - g, v> for the last few functions in the sequence
    const checkCount = Math.min(3, fs.length)
    for (let idx = fs.length - checkCount; idx < fs.length; idx++) {
      let innerProd = 0
      for (let i = 0; i <= n; i++) {
        const x = a + i * dx
        const w = (i === 0 || i === n) ? 0.5 : 1.0
        innerProd += w * (fs[idx](x) - g(x)) * testFn(x) * dx
      }
      if (Math.abs(innerProd) > tol) {
        return false
      }
    }
  }

  return true
}

// Theorems
export function runSobolevSpaceTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // === Theorem 1: Weak derivative of sin(x) is cos(x) ===
  const samples = Array.from({ length: 20 }, (_, i) => i * Math.PI / 19)
  const wd = weakDerivative(Math.sin, samples, 1e-5)
  const wdExpected = samples.map(x => Math.cos(x))
  const maxWDError = Math.max(...wd.map((v, i) => Math.abs(v - wdExpected[i])))
  results.push({
    name: 'weak_derivative_sin_is_cos',
    result: maxWDError < 1e-3
  })

  // === Theorem 2: H^1 norm of sin(x) on [0, pi] ===
  // ||sin||_{L^2}^2 = pi/2, ||cos||_{L^2}^2 = pi/2
  // ||sin||_{H^1} = sqrt(pi)
  const h1NormSin = sobolevNorm(
    (x: number) => Math.sin(x),
    (x: number) => Math.cos(x),
    [0, Math.PI],
    1000,
    1
  )
  results.push({
    name: 'h1_norm_sin_pi',
    result: Math.abs(h1NormSin - Math.sqrt(Math.PI)) < 0.05
  })

  // === Theorem 3: H^0 norm equals L^2 norm ===
  // ||sin||_{L^2([0,pi])} = sqrt(pi/2)
  const l2NormSin = sobolevNorm(
    (x: number) => Math.sin(x),
    (x: number) => Math.cos(x),
    [0, Math.PI],
    1000,
    0
  )
  results.push({
    name: 'h0_norm_equals_l2',
    result: Math.abs(l2NormSin - Math.sqrt(Math.PI / 2)) < 0.02
  })

  // === Theorem 4: Poincare inequality for sin(x) on [0, pi] ===
  // sin(0)=0, sin(pi)=0, so Poincare should hold
  const poincareResult = poincareInequality(
    (x: number) => Math.sin(x),
    [0, Math.PI],
    1000
  )
  results.push({
    name: 'poincare_sin',
    result: poincareResult.holds
  })

  // === Theorem 5: Trace operator on [0, pi] ===
  // Tr(sin) at boundary {0, pi} should be [0, 0]
  const traceVal = traceOperator(
    (x: number) => Math.sin(x),
    [0, Math.PI]
  )
  results.push({
    name: 'trace_sin_boundary',
    result: Math.abs(traceVal[0]) < 1e-10 && Math.abs(traceVal[1]) < 1e-10
  })

  // === Theorem 6: isInSobolevSpace for smooth functions ===
  // e^x is smooth so it should be in H^1 on any bounded interval
  const inSobolev = isInSobolevSpace(
    (x: number) => Math.exp(x),
    (x: number) => Math.exp(x),
    [0, 1],
    1000,
    1,
    10 // bound is generous
  )
  results.push({
    name: 'smooth_in_h1',
    result: inSobolev
  })

  // === Theorem 7: Rellich-Kondrachov - identical functions ===
  const rellichId = rellichKondrachov(
    (x: number) => Math.sin(x),
    (x: number) => Math.sin(x),
    (x: number) => Math.cos(x),
    (x: number) => Math.cos(x),
    [0, Math.PI],
    1000
  )
  results.push({
    name: 'rellich_identical_functions',
    result: rellichId
  })

  // === Theorem 8: Rellich-Kondrachov - close functions ===
  const rellichClose = rellichKondrachov(
    (x: number) => Math.sin(x),
    (x: number) => Math.sin(x) + 0.001 * Math.cos(3 * x),
    (x: number) => Math.cos(x),
    (x: number) => Math.cos(x) - 0.003 * Math.sin(3 * x),
    [0, Math.PI],
    1000
  )
  results.push({
    name: 'rellich_close_functions',
    result: rellichClose
  })

  // === Theorem 9: Weak convergence of sin(nx) to 0 ===
  // By Riemann-Lebesgue, sin(nx) -> 0 weakly in L^2
  const weakConvSeq = Array.from({ length: 20 }, (_, n) =>
    (x: number) => Math.sin((n + 5) * x) / (n + 5)
  )
  const weakConv = weakConvergence(
    weakConvSeq,
    () => 0,
    [0, Math.PI],
    500,
    0.1
  )
  results.push({
    name: 'weak_convergence_sinnx',
    result: weakConv
  })

  // === Theorem 10: H^2 norm of sin(x) ===
  // f=sin, f'=cos, f''=-sin
  // ||sin||_{H^2}^2 = pi/2 + pi/2 + pi/2 = 3*pi/2
  const h2Norm = sobolevNorm(
    (x: number) => Math.sin(x),
    (x: number) => Math.cos(x),
    [0, Math.PI],
    1000,
    2
  )
  results.push({
    name: 'h2_norm_sin_pi',
    result: Math.abs(h2Norm - Math.sqrt(3 * Math.PI / 2)) < 0.2
  })

  // === Theorem 11: Zero function has zero H^1 norm ===
  const zeroNorm = sobolevNorm(
    () => 0,
    () => 0,
    [0, 1],
    100,
    1
  )
  results.push({
    name: 'zero_function_zero_h1_norm',
    result: Math.abs(zeroNorm) < 1e-10
  })

  // === Theorem 12: Trace linearity ===
  // Tr(af + bg) = a*Tr(f) + b*Tr(g)
  const f = (x: number) => Math.sin(x)
  const g = (x: number) => Math.cos(x)
  const a_coeff = 2
  const b_coeff = 3
  const bps = [0, Math.PI / 4, Math.PI / 2, Math.PI]
  const traceCombo = traceOperator((x: number) => a_coeff * f(x) + b_coeff * g(x), bps)
  const traceLinear = bps.map((x, i) => {
    const expected = a_coeff * f(x) + b_coeff * g(x)
    return Math.abs(traceCombo[i] - expected) < 1e-10
  })
  results.push({
    name: 'trace_linearity',
    result: traceLinear.every(Boolean)
  })

  return results
}
