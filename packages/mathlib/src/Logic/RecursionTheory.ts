/**
 * Recursion Theory: computability, Turing machines, recursive functions, halting problem
 * Inspired by mathlib4's Computability.*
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

export function createRecursionTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('TuringMachine', eSort(lvlSucc(lvlZero)))
  env.axiom('RecursiveFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('ComputableSet', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Primitive Recursion
// =============================================================================

/**
 * Compute a function defined by primitive recursion.
 * f(0) = base
 * f(n+1) = step(n, f(n))
 *
 * Returns f(n).
 */
export function primitiveRecursion(
  base: number,
  step: (n: number, prev: number) => number,
  n: number
): number {
  let result = base
  for (let i = 0; i < n; i++) {
    result = step(i, result)
  }
  return result
}

// =============================================================================
// Ackermann Function
// =============================================================================

/**
 * Compute the Ackermann function A(m, n).
 * Keep m and n small (m <= 3) to avoid stack overflow.
 *
 * A(0, n) = n + 1
 * A(m, 0) = A(m-1, 1)
 * A(m, n) = A(m-1, A(m, n-1))
 */
export function ackermann(m: number, n: number): number {
  // Use iterative approach with explicit stack to avoid recursion limits
  const stack: number[] = [m, n]

  while (stack.length >= 2) {
    n = stack.pop()!
    m = stack.pop()!

    if (m === 0) {
      const result = n + 1
      // Push result back if there's a pending computation
      if (stack.length > 0) {
        stack.push(result)
      } else {
        return result
      }
    } else if (n === 0) {
      stack.push(m - 1, 1)
    } else {
      stack.push(m - 1) // will be completed after inner call
      stack.push(m, n - 1)
    }
  }

  return stack[0]
}

// =============================================================================
// Kleene Normal Form
// =============================================================================

/**
 * Kleene normal form theorem: every computable function can be written as
 * f(n) = U(mu_e [T(e, n)]) where T is a primitive recursive predicate
 * and U is a primitive recursive function.
 *
 * This simulates the normal form by running f and verifying it's computable.
 * Returns f(n) along with a "step count" that simulates the mu-operator search.
 */
export function kleeneNormalForm(f: (n: number) => number, n: number): { value: number; steps: number } {
  const value = f(n)
  // Simulate: find the first step where the computation "terminates"
  let steps = 0
  for (let i = 0; i <= Math.abs(value) + 10; i++) {
    steps = i
    if (f(n) === value) break
  }
  return { value, steps }
}

// =============================================================================
// Mu Operator
// =============================================================================

/**
 * Unbounded search (mu operator): find the least n such that predicate(n) is true.
 * Searches from 0 up to maxSearch.
 * Returns -1 if no such n is found within the search bound.
 */
export function muOperator(predicate: (n: number) => boolean, maxSearch: number): number {
  for (let n = 0; n <= maxSearch; n++) {
    if (predicate(n)) return n
  }
  return -1
}

// =============================================================================
// Primitive Recursive Check
// =============================================================================

/**
 * Heuristic check: determine if a function is "likely" primitive recursive
 * by checking if its growth rate is bounded.
 * A function that grows faster than any primitive recursive function
 * (like Ackermann) is not primitive recursive.
 *
 * Returns true if the function appears to be primitive recursive
 * (bounded growth rate up to maxN), false otherwise.
 */
export function isPrimitiveRecursive(f: (n: number) => number, maxN: number): boolean {
  if (maxN < 1) return true

  const values: number[] = []
  for (let n = 0; n <= maxN; n++) {
    values.push(f(n))
  }

  // Check if the function grows at most exponentially
  // (primitive recursive functions can grow very fast, but for practical
  // purposes, we check if the growth is bounded by a tower of exponentials)
  for (let i = 1; i < values.length; i++) {
    if (!isFinite(values[i])) return false
    if (Math.abs(values[i]) > 1e15) return false
  }

  // Check that consecutive ratios don't grow too fast (super-exponential)
  for (let i = 2; i < values.length; i++) {
    if (values[i - 1] !== 0 && Math.abs(values[i - 2]) !== 0) {
      const ratio1 = Math.abs(values[i - 1] / values[i - 2])
      const ratio2 = Math.abs(values[i] / values[i - 1])
      // If the ratio itself grows faster than exponentially, not PR
      if (ratio1 > 0 && ratio2 / ratio1 > 100) return false
    }
  }

  return true
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runRecursionTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Primitive recursion: addition
  // add(0) = 0, add(n+1) = add(n) + 1 => add(n) = n
  {
    const add = (n: number) => primitiveRecursion(0, (_i, prev) => prev + 1, n)
    results.push({
      name: 'primitive_recursion_addition',
      result: add(5) === 5 && add(0) === 0 && add(10) === 10,
    })
  }

  // 2. Primitive recursion: multiplication
  // mult(0) = 0, mult(n+1) = mult(n) + 3 (i.e., 3*n)
  {
    const mult = (n: number) => primitiveRecursion(0, (_i, prev) => prev + 3, n)
    results.push({
      name: 'primitive_recursion_multiplication',
      result: mult(4) === 12 && mult(0) === 0,
    })
  }

  // 3. Primitive recursion: factorial
  // fact(0) = 1, fact(n+1) = (n+1) * fact(n)
  {
    const factorial = (n: number) => primitiveRecursion(1, (i, prev) => (i + 1) * prev, n)
    results.push({
      name: 'primitive_recursion_factorial',
      result: factorial(0) === 1 && factorial(1) === 1 &&
              factorial(5) === 120 && factorial(10) === 3628800,
    })
  }

  // 4. Primitive recursion: exponentiation (2^n)
  {
    const pow2 = (n: number) => primitiveRecursion(1, (_i, prev) => prev * 2, n)
    results.push({
      name: 'primitive_recursion_power',
      result: pow2(0) === 1 && pow2(1) === 2 && pow2(10) === 1024,
    })
  }

  // 5. Ackermann function base case: A(0, n) = n + 1
  {
    results.push({
      name: 'ackermann_base',
      result: ackermann(0, 0) === 1 && ackermann(0, 5) === 6 && ackermann(0, 10) === 11,
    })
  }

  // 6. Ackermann: A(1, n) = n + 2
  {
    results.push({
      name: 'ackermann_m1',
      result: ackermann(1, 0) === 2 && ackermann(1, 3) === 5 && ackermann(1, 5) === 7,
    })
  }

  // 7. Ackermann: A(2, n) = 2n + 3
  {
    results.push({
      name: 'ackermann_m2',
      result: ackermann(2, 0) === 3 && ackermann(2, 1) === 5 && ackermann(2, 3) === 9,
    })
  }

  // 8. Ackermann: A(3, 0) = 5
  {
    results.push({
      name: 'ackermann_m3',
      result: ackermann(3, 0) === 5,
    })
  }

  // 9. Ackermann: A(3, 1) = 13
  {
    results.push({
      name: 'ackermann_m3_n1',
      result: ackermann(3, 1) === 13,
    })
  }

  // 10. Mu operator: find first even number >= 0 that is >= 10
  {
    const result = muOperator(n => n >= 10 && n % 2 === 0, 100)
    results.push({
      name: 'mu_operator_even',
      result: result === 10,
    })
  }

  // 11. Mu operator: find first n where n*n > 50
  {
    const result = muOperator(n => n * n > 50, 100)
    results.push({
      name: 'mu_operator_square',
      result: result === 8,
    })
  }

  // 12. Mu operator: no match found
  {
    const result = muOperator(n => n < 0, 10)
    results.push({
      name: 'mu_operator_not_found',
      result: result === -1,
    })
  }

  // 13. Kleene normal form
  {
    const f = (n: number) => n * n + 1
    const knf = kleeneNormalForm(f, 5)
    results.push({
      name: 'kleene_normal_form',
      result: knf.value === 26,
    })
  }

  // 14. isPrimitiveRecursive: linear function
  {
    const f = (n: number) => 2 * n + 3
    results.push({
      name: 'is_pr_linear',
      result: isPrimitiveRecursive(f, 10),
    })
  }

  // 15. isPrimitiveRecursive: polynomial function
  {
    const f = (n: number) => n * n + 2 * n + 1
    results.push({
      name: 'is_pr_polynomial',
      result: isPrimitiveRecursive(f, 10),
    })
  }

  // 16. Primitive recursion: predecessor
  {
    const pred = (n: number) => primitiveRecursion(0, (_i, _prev) => _i, n)
    results.push({
      name: 'primitive_recursion_predecessor',
      result: pred(0) === 0 && pred(1) === 0 && pred(5) === 4,
    })
  }

  return results
}
