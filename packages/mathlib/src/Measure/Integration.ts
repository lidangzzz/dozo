/**
 * Measure Theory & Integration: Lebesgue measure, integration, convergence theorems
 * Inspired by mathlib4's MeasureTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createIntegrationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LebesgueMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('Integrable', eSort(lvlSucc(lvlZero)))
  env.axiom('Measure', eSort(lvlSucc(lvlZero)))
  return env
}

// Lebesgue measure of an interval [a, b]
export function lebesgueMeasure(a: number, b: number): number {
  return Math.max(0, b - a)
}

// Lebesgue outer measure of a set of intervals
export function lebesgueOuterMeasure(intervals: [number, number][]): number {
  return intervals.reduce((sum, [a, b]) => sum + Math.max(0, b - a), 0)
}

// Simple function: finite sum of indicator functions
export type SimpleFunction = {
  values: number[]
  sets: [number, number][] // intervals where each value is taken
}

// Integral of a simple function
export function integralSimpleFunction(sf: SimpleFunction): number {
  let result = 0
  for (let i = 0; i < sf.values.length; i++) {
    const [a, b] = sf.sets[i]
    result += sf.values[i] * lebesgueMeasure(a, b)
  }
  return result
}

// Numerical Lebesgue integral using Riemann approximation
export function lebesgueIntegral(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 10000
): number {
  const dx = (b - a) / n
  let sum = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    sum += f(x) * dx
  }
  return sum
}

// Lebesgue integral of |f|
export function integralAbs(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 10000
): number {
  return lebesgueIntegral(x => Math.abs(f(x)), a, b, n)
}

// Check if f is integrable (integral of |f| is finite)
export function isIntegrable(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 10000
): boolean {
  return isFinite(integralAbs(f, a, b, n))
}

// Dominated Convergence Theorem verification
export function dominatedConvergence(
  fns: ((x: number) => number)[],
  f: (x: number) => number,
  g: (x: number) => number,
  a: number,
  b: number,
  n: number = 5000
): boolean {
  const intG = integralAbs(g, a, b, n)
  if (!isFinite(intG)) return false

  for (const fn of fns) {
    const dx = (b - a) / n
    for (let i = 0; i < n; i++) {
      const x = a + (i + 0.5) * dx
      if (Math.abs(fn(x)) > g(x) + 1e-8) return false
    }
  }

  const targetIntegral = lebesgueIntegral(f, a, b, n)
  const lastFn = fns[fns.length - 1]
  const lastIntegral = lebesgueIntegral(lastFn, a, b, n)
  return Math.abs(lastIntegral - targetIntegral) < 0.1
}

// Monotone Convergence Theorem verification
export function monotoneConvergence(
  fns: ((x: number) => number)[],
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 5000
): boolean {
  const dx = (b - a) / n
  for (let k = 1; k < fns.length; k++) {
    for (let i = 0; i < n; i++) {
      const x = a + (i + 0.5) * dx
      if (fns[k](x) < fns[k - 1](x) - 1e-10) return false
    }
  }

  for (const fn of fns) {
    for (let i = 0; i < n; i++) {
      const x = a + (i + 0.5) * dx
      if (fn(x) < -1e-10) return false
    }
  }

  const targetIntegral = lebesgueIntegral(f, a, b, n)
  const lastIntegral = lebesgueIntegral(fns[fns.length - 1], a, b, n)
  return Math.abs(lastIntegral - targetIntegral) < 0.2
}
export function fatousLemma(
  fns: ((x: number) => number)[],
  a: number,
  b: number,
  n: number = 5000
): boolean {
  const dx = (b - a) / n

  const liminf = (x: number): number => {
    let inf = Infinity
    let result = Infinity
    for (let k = 0; k < fns.length; k++) {
      inf = Math.min(inf, fns[k](x))
      result = Math.min(result, inf)
    }
    return result
  }

  const intLiminf = lebesgueIntegral(liminf, a, b, n)

  const integrals = fns.map(fn => lebesgueIntegral(fn, a, b, n))
  let liminfIntegrals = Infinity
  for (let k = 0; k < integrals.length; k++) {
    const tailInf = Math.min(...integrals.slice(k))
    liminfIntegrals = Math.min(liminfIntegrals, tailInf)
  }

  return liminfIntegrals >= intLiminf - 0.1
}

// Fubini's Theorem verification
export function fubinisTheorem(
  f: (x: number, y: number) => number,
  ax: number, bx: number,
  ay: number, by: number,
  n: number = 50
): boolean {
  const dx = (bx - ax) / n
  const dy = (by - ay) / n

  let iterated1 = 0
  for (let i = 0; i < n; i++) {
    const x = ax + (i + 0.5) * dx
    let innerSum = 0
    for (let j = 0; j < n; j++) {
      const y = ay + (j + 0.5) * dy
      innerSum += f(x, y) * dy
    }
    iterated1 += innerSum * dx
  }

  let iterated2 = 0
  for (let j = 0; j < n; j++) {
    const y = ay + (j + 0.5) * dy
    let innerSum = 0
    for (let i = 0; i < n; i++) {
      const x = ax + (i + 0.5) * dx
      innerSum += f(x, y) * dx
    }
    iterated2 += innerSum * dy
  }

  return Math.abs(iterated1 - iterated2) < 0.1
}

// Holder's inequality
export function holdersInequality(
  f: (x: number) => number,
  g: (x: number) => number,
  p: number,
  a: number,
  b: number,
  n: number = 5000
): boolean {
  const q = p / (p - 1)
  const dx = (b - a) / n
  let intFG = 0
  let normFP = 0
  let normGQ = 0

  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    intFG += Math.abs(f(x) * g(x)) * dx
    normFP += Math.pow(Math.abs(f(x)), p) * dx
    normGQ += Math.pow(Math.abs(g(x)), q) * dx
  }

  normFP = Math.pow(normFP, 1 / p)
  normGQ = Math.pow(normGQ, 1 / q)

  return intFG <= normFP * normGQ + 0.01
}

// Minkowski inequality
export function minkowskiInequality(
  f: (x: number) => number,
  g: (x: number) => number,
  p: number,
  a: number,
  b: number,
  n: number = 5000
): boolean {
  const dx = (b - a) / n
  let normSumP = 0
  let normFP = 0
  let normGP = 0

  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    normSumP += Math.pow(Math.abs(f(x) + g(x)), p) * dx
    normFP += Math.pow(Math.abs(f(x)), p) * dx
    normGP += Math.pow(Math.abs(g(x)), p) * dx
  }

  const normSum = Math.pow(normSumP, 1 / p)
  const normF = Math.pow(normFP, 1 / p)
  const normG = Math.pow(normGP, 1 / p)

  return normSum <= normF + normG + 0.01
}

// Markov's inequality
export function markovInequality(
  pdf: (x: number) => number,
  a: number,
  support: [number, number],
  n: number = 5000
): boolean {
  const [lo, hi] = support
  const dx = (hi - lo) / n

  let expectation = 0
  let tailProb = 0

  for (let i = 0; i < n; i++) {
    const x = lo + (i + 0.5) * dx
    const p = pdf(x) * dx
    expectation += Math.abs(x) * p
    if (Math.abs(x) >= a) {
      tailProb += p
    }
  }

  return tailProb <= expectation / a + 0.01
}

// Chebyshev's inequality
export function chebyshevInequality(
  pdf: (x: number) => number,
  mu: number,
  sigma: number,
  k: number,
  support: [number, number],
  n: number = 5000
): boolean {
  const [lo, hi] = support
  const dx = (hi - lo) / n

  let tailProb = 0
  for (let i = 0; i < n; i++) {
    const x = lo + (i + 0.5) * dx
    const p = pdf(x) * dx
    if (Math.abs(x - mu) >= k * sigma) {
      tailProb += p
    }
  }

  return tailProb <= 1 / (k * k) + 0.01
}

// Theorems
export function runIntegrationTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Linearity of integral
  const f = (x: number) => x * x
  const g = (x: number) => x
  const intF = lebesgueIntegral(f, 0, 1)
  const intG = lebesgueIntegral(g, 0, 1)
  const intFG = lebesgueIntegral(x => f(x) + g(x), 0, 1)
  results.push({
    name: 'integral_linearity',
    result: Math.abs(intFG - (intF + intG)) < 0.01
  })

  // Monotonicity: f >= 0 => integral >= 0
  results.push({
    name: 'integral_monotonicity',
    result: lebesgueIntegral(x => x * x, -1, 2) >= -0.01
  })

  // Holder's inequality
  results.push({
    name: 'holders_inequality',
    result: holdersInequality(x => x, x => x * x, 2, 0, 1)
  })

  // Minkowski inequality
  results.push({
    name: 'minkowski_inequality',
    result: minkowskiInequality(x => x, x => x * x, 2, 0, 1)
  })

  // Fubini's theorem
  results.push({
    name: 'fubinis_theorem',
    result: fubinisTheorem((x, y) => x * y, 0, 1, 0, 1)
  })

  // Simple function integral: 1*1 + 2*1 + 3*1 = 6
  results.push({
    name: 'simple_function_integral',
    result: Math.abs(integralSimpleFunction({
      values: [1, 2, 3],
      sets: [[0, 1], [1, 2], [2, 3]]
    }) - 6) < 1e-10
  })

  // Lebesgue measure of interval
  results.push({
    name: 'lebesgue_measure',
    result: Math.abs(lebesgueMeasure(0, 1) - 1) < 1e-10
  })

  // Dominated convergence: f_n = min(1, nx) on [0,1] -> 1_{x>0}
  results.push({
    name: 'dominated_convergence',
    result: dominatedConvergence(
      [
        x => Math.min(1, x),
        x => Math.min(1, 2 * x),
        x => Math.min(1, 4 * x),
        x => Math.min(1, 8 * x)
      ],
      x => x > 0 ? 1 : 0,
      x => 1,
      0, 1
    )
  })

  // Monotone convergence: f_n = max(0, 1 - nx) * exp(-x) on [0, 20]
  // Better: f_n(x) = n*exp(-nx) for x in [0,1/n], 0 elsewhere → delta function
  // Simplest: f_n(x) = 1_{[0,n](x) * exp(-x), increasing in n
  const mcFns = [
    (x: number) => x < 2 ? Math.exp(-x) : 0,
    (x: number) => x < 5 ? Math.exp(-x) : 0,
    (x: number) => x < 10 ? Math.exp(-x) : 0,
    (x: number) => x < 15 ? Math.exp(-x) : 0,
    (x: number) => x < 20 ? Math.exp(-x) : 0,
  ]
  results.push({
    name: 'monotone_convergence',
    result: monotoneConvergence(
      mcFns,
      (x: number) => x < 20 ? Math.exp(-x) : 0,
      0, 20
    )
  })

  // Fatou's lemma
  results.push({
    name: 'fatous_lemma',
    result: fatousLemma(
      [
        x => Math.exp(-x * x),
        x => Math.exp(-x * x / 2),
        x => Math.exp(-x * x / 4)
      ],
      -5, 5
    )
  })

  // Markov inequality
  const normalPdf = (x: number) => Math.exp(-x * x / 2) / Math.sqrt(2 * Math.PI)
  results.push({
    name: 'markov_inequality',
    result: markovInequality(normalPdf, 2, [-10, 10])
  })

  // Chebyshev inequality
  results.push({
    name: 'chebyshev_inequality',
    result: chebyshevInequality(normalPdf, 0, 1, 2, [-10, 10])
  })

  // Integrability check
  results.push({
    name: 'integrable_check',
    result: isIntegrable(x => x * x, -1, 1)
  })

  // Lebesgue outer measure
  results.push({
    name: 'outer_measure',
    result: Math.abs(lebesgueOuterMeasure([[0, 1], [2, 4]]) - 3) < 1e-10
  })

  return results
}
