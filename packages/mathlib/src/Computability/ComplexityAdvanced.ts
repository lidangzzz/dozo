/**
 * Advanced Complexity Theory: Space complexity, complexity classes (P, NP, co-NP, PSPACE),
 * polynomial hierarchy, circuit complexity, and oracle computations.
 * Inspired by mathlib4's Computability.Complexity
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

export function createComplexityAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PClass', eSort(lvlSucc(lvlZero)))
  env.axiom('NPClass', eSort(lvlSucc(lvlZero)))
  env.axiom('CoNPClass', eSort(lvlSucc(lvlZero)))
  env.axiom('PSPACEClass', eSort(lvlSucc(lvlZero)))
  env.axiom('Circuit', eSort(lvlSucc(lvlZero)))
  env.axiom('OracleTuringMachine', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Space Complexity
// =============================================================================

export interface SpaceBound {
  name: string
  /** Evaluate space usage for input of size n */
  evaluate: (n: number) => number
  /** Degree for polynomial space bounds (-1 = log, -2 = constant) */
  degree: number
}

/** Constant space: O(1) */
export const constantSpace: SpaceBound = {
  name: 'O(1)',
  evaluate: () => 1,
  degree: -2
}

/** Logarithmic space: O(log n) */
export const logSpace: SpaceBound = {
  name: 'O(log n)',
  evaluate: (n: number) => n <= 1 ? 0 : Math.ceil(Math.log2(n)),
  degree: -1
}

/** Linear space: O(n) */
export const linearSpace: SpaceBound = {
  name: 'O(n)',
  evaluate: (n: number) => n,
  degree: 1
}

/** Quadratic space: O(n^2) */
export const quadraticSpace: SpaceBound = {
  name: 'O(n^2)',
  evaluate: (n: number) => n * n,
  degree: 2
}

/** Polynomial space: O(n^k) */
export function polySpace(k: number): SpaceBound {
  return {
    name: `O(n^${k})`,
    evaluate: (n: number) => Math.pow(n, k),
    degree: k
  }
}

/**
 * Check if a space function is bounded by a given space bound.
 * f is O(g) if there exist c, n0 such that f(n) <= c * g(n) for n >= n0.
 */
export function spaceBounded(
  f: (n: number) => number,
  bound: SpaceBound,
  c: number = 100,
  n0: number = 1,
  maxN: number = 200
): boolean {
  for (let n = n0; n <= maxN; n++) {
    const fVal = f(n)
    const gVal = bound.evaluate(n)
    if (gVal === 0 && fVal > 0) return false
    if (gVal > 0 && fVal > c * gVal) return false
  }
  return true
}

/**
 * Check if a function uses at most O(log n) space.
 */
export function isLogSpace(
  f: (n: number) => number,
  maxN: number = 200
): boolean {
  return spaceBounded(f, logSpace, 3, 2, maxN)
}

/**
 * Check if a function uses at most O(n^k) space for some k.
 */
export function isPolySpace(
  f: (n: number) => number,
  maxDegree: number = 10,
  maxN: number = 200
): boolean {
  for (let k = 0; k <= maxDegree; k++) {
    if (spaceBounded(f, polySpace(k), 1000, 1, maxN)) return true
  }
  return false
}

// =============================================================================
// Complexity Classes
// =============================================================================

export type ComplexityClassName = 'P' | 'NP' | 'co-NP' | 'PSPACE' | 'EXPTIME' | 'NEXPTIME' | 'L' | 'NL' | 'NPSPACE'

/**
 * Inclusion relationships between complexity classes.
 * Based on standard complexity theory.
 */
export const classInclusions: Array<[ComplexityClassName, ComplexityClassName]> = [
  ['L', 'NL'],
  ['NL', 'P'],
  ['P', 'NP'],
  ['P', 'PSPACE'],
  ['NP', 'PSPACE'],
  ['co-NP', 'PSPACE'],
  ['P', 'EXPTIME'],
  ['NP', 'NEXPTIME'],
  ['PSPACE', 'EXPTIME'],
  ['EXPTIME', 'NEXPTIME'],
  ['L', 'P'],
  ['NL', 'NPSPACE'],
]

/**
 * Check if one complexity class is contained in another
 * (based on known inclusions).
 */
export function isIncluded(
  inner: ComplexityClassName,
  outer: ComplexityClassName
): boolean {
  if (inner === outer) return true
  return classInclusions.some(([a, b]) => a === inner && b === outer)
}

/**
 * Check if two classes are known to be equal.
 */
export function classesEqual(
  a: ComplexityClassName,
  b: ComplexityClassName
): boolean {
  if (a === b) return true
  // Savitch's theorem: PSPACE = NPSPACE
  if ((a === 'PSPACE' && b === 'NPSPACE') || (a === 'NPSPACE' && b === 'PSPACE')) return true
  return false
}

/**
 * Get all known proper inclusions.
 */
export function getKnownInclusions(): Array<{ inner: ComplexityClassName; outer: ComplexityClassName }> {
  return classInclusions.map(([inner, outer]) => ({ inner, outer }))
}

// =============================================================================
// Polynomial Hierarchy
// =============================================================================

export type PHLevel = 'Sigma_0' | 'Pi_0' | 'Delta_0' | 'Sigma_1' | 'Pi_1' | 'Delta_1' | 'Sigma_2' | 'Pi_2' | 'Delta_2'

/**
 * Inclusions within the polynomial hierarchy.
 * Sigma_0 = Pi_0 = Delta_0 = P
 * Sigma_1 = NP, Pi_1 = co-NP, Delta_1 = P
 */
export const phInclusions: Array<[PHLevel, PHLevel]> = [
  ['Sigma_0', 'Sigma_1'],
  ['Sigma_0', 'Pi_1'],
  ['Pi_0', 'Sigma_1'],
  ['Pi_0', 'Pi_1'],
  ['Delta_0', 'Delta_1'],
  ['Sigma_1', 'Sigma_2'],
  ['Pi_1', 'Pi_2'],
  ['Delta_1', 'Delta_2'],
  ['Delta_1', 'Sigma_1'],
  ['Delta_1', 'Pi_1'],
  ['Sigma_1', 'Sigma_2'],
  ['Pi_1', 'Pi_2'],
  ['Sigma_1', 'PSPACE'],
  ['Pi_1', 'PSPACE'],
  ['Sigma_2', 'PSPACE'],
  ['Pi_2', 'PSPACE'],
]

export function phIncluded(inner: PHLevel, outer: PHLevel): boolean {
  if (inner === outer) return true
  return phInclusions.some(([a, b]) => a === inner && b === outer)
}

/**
 * Map PH levels to complexity classes.
 */
export function phToClass(level: PHLevel): ComplexityClassName {
  switch (level) {
    case 'Sigma_0': case 'Pi_0': case 'Delta_0':
    case 'Delta_1':
      return 'P'
    case 'Sigma_1': return 'NP'
    case 'Pi_1': return 'co-NP'
    default: return 'PSPACE'
  }
}

// =============================================================================
// Boolean Circuits
// =============================================================================

export type Gate =
  | { type: 'input'; index: number }
  | { type: 'const'; value: boolean }
  | { type: 'not'; input: number }
  | { type: 'and'; inputs: number[] }
  | { type: 'or'; inputs: number[] }
  | { type: 'nand'; inputs: number[] }
  | { type: 'nor'; inputs: number[] }
  | { type: 'xor'; inputs: number[] }

export interface BooleanCircuit {
  /** Number of input variables */
  numInputs: number
  /** Gates in topological order */
  gates: Gate[]
  /** Index of the output gate */
  outputGate: number
}

/**
 * Evaluate a boolean circuit given input values.
 */
export function evaluateCircuit(
  circuit: BooleanCircuit,
  inputs: boolean[]
): boolean {
  const values: boolean[] = []

  // Evaluate gates in order; each gate's output is at its index in the values array
  for (let gi = 0; gi < circuit.gates.length; gi++) {
    const gate = circuit.gates[gi]
    switch (gate.type) {
      case 'input':
        values.push(inputs[gate.index])
        break
      case 'const':
        values.push(gate.value)
        break
      case 'not':
        values.push(!values[gate.input])
        break
      case 'and':
        values.push(gate.inputs.every(i => values[i]))
        break
      case 'or':
        values.push(gate.inputs.some(i => values[i]))
        break
      case 'nand':
        values.push(!gate.inputs.every(i => values[i]))
        break
      case 'nor':
        values.push(!gate.inputs.some(i => values[i]))
        break
      case 'xor':
        values.push(gate.inputs.reduce((acc, i) => acc !== values[i], false))
        break
    }
  }

  return values[circuit.outputGate]
}

/**
 * Compute the size of a circuit (number of gates).
 */
export function circuitSize(circuit: BooleanCircuit): number {
  return circuit.gates.length
}

/**
 * Compute the depth of a circuit (longest path from input to output).
 */
export function circuitDepth(circuit: BooleanCircuit): number {
  const depths: number[] = Array(circuit.gates.length).fill(0)
  let maxDepth = 0

  for (let i = 0; i < circuit.gates.length; i++) {
    const gate = circuit.gates[i]
    let gateDepth = 0
    switch (gate.type) {
      case 'input': case 'const':
        gateDepth = 0
        break
      case 'not':
        gateDepth = depths[gate.input] + 1
        break
      case 'and': case 'or': case 'nand': case 'nor': case 'xor':
        gateDepth = Math.max(...gate.inputs.map(j => depths[j])) + 1
        break
    }
    depths[i] = gateDepth
    maxDepth = Math.max(maxDepth, gateDepth)
  }

  return maxDepth
}

/**
 * Build an AND circuit for n inputs.
 */
export function andCircuit(numInputs: number): BooleanCircuit {
  const gates: Gate[] = []
  for (let i = 0; i < numInputs; i++) {
    gates.push({ type: 'input', index: i })
  }
  gates.push({ type: 'and', inputs: Array.from({ length: numInputs }, (_, i) => i) })
  return { numInputs, gates, outputGate: gates.length - 1 }
}

/**
 * Build an OR circuit for n inputs.
 */
export function orCircuit(numInputs: number): BooleanCircuit {
  const gates: Gate[] = []
  for (let i = 0; i < numInputs; i++) {
    gates.push({ type: 'input', index: i })
  }
  gates.push({ type: 'or', inputs: Array.from({ length: numInputs }, (_, i) => i) })
  return { numInputs, gates, outputGate: gates.length - 1 }
}

/**
 * Build a NOT circuit.
 */
export function notCircuit(): BooleanCircuit {
  const gates: Gate[] = [
    { type: 'input', index: 0 },
    { type: 'not', input: 0 }
  ]
  return { numInputs: 1, gates, outputGate: 1 }
}

/**
 * Build a circuit that computes parity (XOR) of n inputs.
 */
export function parityCircuit(numInputs: number): BooleanCircuit {
  const gates: Gate[] = []
  for (let i = 0; i < numInputs; i++) {
    gates.push({ type: 'input', index: i })
  }
  gates.push({ type: 'xor', inputs: Array.from({ length: numInputs }, (_, i) => i) })
  return { numInputs, gates, outputGate: gates.length - 1 }
}

/**
 * Build a circuit that checks if exactly k of n inputs are true.
 * Uses a threshold approach: at least k true AND at most k true.
 */
export function thresholdCircuit(numInputs: number, k: number): BooleanCircuit {
  const gates: Gate[] = []
  for (let i = 0; i < numInputs; i++) {
    gates.push({ type: 'input', index: i })
  }

  // We check the sum of inputs >= k and sum of inputs <= k
  // For simplicity, we enumerate subsets of size k
  // Build: OR over all (k choose n) combinations of AND of k inputs AND AND of NOT of remaining
  if (k === 0) {
    // All must be false
    gates.push({ type: 'nor', inputs: Array.from({ length: numInputs }, (_, i) => i) })
    return { numInputs, gates, outputGate: gates.length - 1 }
  }

  if (k === numInputs) {
    // All must be true
    gates.push({ type: 'and', inputs: Array.from({ length: numInputs }, (_, i) => i) })
    return { numInputs, gates, outputGate: gates.length - 1 }
  }

  // General case: OR of AND(k chosen) AND AND(NOT rest)
  // Simplified: for small circuits we use a direct formula
  const notGates: number[] = []
  for (let i = 0; i < numInputs; i++) {
    gates.push({ type: 'not', input: i })
    notGates.push(gates.length - 1)
  }

  // Generate all subsets of size k from numInputs
  const subsets: number[][] = []
  function generateSubsets(start: number, remaining: number, current: number[]) {
    if (remaining === 0) {
      subsets.push([...current])
      return
    }
    for (let i = start; i <= numInputs - remaining; i++) {
      current.push(i)
      generateSubsets(i + 1, remaining - 1, current)
      current.pop()
    }
  }
  generateSubsets(0, k, [])

  const andGateIndices: number[] = []
  for (const subset of subsets) {
    const complement = Array.from({ length: numInputs }, (_, i) => i).filter(i => !subset.includes(i))
    const allInputs = [...subset.map(i => i), ...complement.map(i => notGates[i])]
    gates.push({ type: 'and', inputs: allInputs })
    andGateIndices.push(gates.length - 1)
  }

  gates.push({ type: 'or', inputs: andGateIndices })
  return { numInputs, gates, outputGate: gates.length - 1 }
}

// =============================================================================
// Circuit Complexity Classes
// =============================================================================

export interface CircuitFamily {
  /** Build a circuit for n inputs */
  build: (n: number) => BooleanCircuit
  /** Name of the family */
  name: string
}

/**
 * Check if a circuit family has polynomial size (|C_n| = O(n^k) for some k).
 */
export function isPolySize(
  family: CircuitFamily,
  maxDegree: number = 5,
  maxN: number = 50
): boolean {
  const sizes: number[] = []
  for (let n = 1; n <= maxN; n++) {
    sizes.push(circuitSize(family.build(n)))
  }
  // Check if sizes grow polynomially
  for (let k = 1; k <= maxDegree; k++) {
    let polyBound = true
    for (let n = 1; n <= maxN; n++) {
      if (sizes[n - 1] > 100 * Math.pow(n, k)) {
        polyBound = false
        break
      }
    }
    if (polyBound) return true
  }
  return false
}

/**
 * Check if a circuit family has logarithmic depth.
 */
export function isLogDepth(
  family: CircuitFamily,
  maxN: number = 50
): boolean {
  for (let n = 2; n <= maxN; n++) {
    const depth = circuitDepth(family.build(n))
    const logBound = 10 * Math.ceil(Math.log2(n))
    if (depth > logBound) return false
  }
  return true
}

// Standard circuit families
export const andFamily: CircuitFamily = {
  name: 'AND',
  build: andCircuit
}

export const orFamily: CircuitFamily = {
  name: 'OR',
  build: orCircuit
}

export const parityFamily: CircuitFamily = {
  name: 'Parity',
  build: parityCircuit
}

// =============================================================================
// Oracle Turing Machines (Abstract)
// =============================================================================

export interface OracleTM {
  /** The oracle set (decidable in polynomial time for the base level) */
  oracle: (x: number) => boolean
  /** Simulate the machine on input x, returning accept/reject */
  simulate: (x: number) => boolean
  /** Number of oracle queries for input x */
  oracleQueries: (x: number) => number
}

/**
 * Create an oracle TM that decides a language relative to an oracle.
 * P^SAT: polynomial-time with SAT oracle.
 */
export function createOracleTM(
  oracle: (x: number) => boolean,
  decider: (x: number, oracle: (x: number) => boolean) => boolean,
  queryCounter: (x: number) => number
): OracleTM {
  return {
    oracle,
    simulate: (x: number) => decider(x, oracle),
    oracleQueries: queryCounter
  }
}

/**
 * Relativized complexity: check if P^A = NP^A for a given oracle A.
 * Baker-Gill-Solovay: there exist oracles A, B such that P^A = NP^A but P^B != NP^B.
 */
export function oracleSeparates(
  oracle: (x: number) => boolean,
  pDecider: (x: number) => boolean,
  npWitness: (x: number) => number | null,
  npVerify: (x: number, w: number) => boolean
): { pEqualsNP: boolean } {
  // Check if NP can do something P cannot (simplified)
  let pCorrect = true
  let npCorrect = true
  for (let x = 0; x < 100; x++) {
    if (pDecider(x) !== oracle(x)) pCorrect = false
    const w = npWitness(x)
    if (w !== null && npVerify(x, w) !== oracle(x)) npCorrect = false
  }
  return { pEqualsNP: pCorrect && npCorrect }
}

// =============================================================================
// Counting Complexity
// =============================================================================

/**
 * #P: Count the number of accepting paths of an NP machine.
 * Simplified: count the number of satisfying assignments of a CNF formula.
 */
export function countSatisfyingAssignments(
  formula: number[][],
  numVars: number
): number {
  let count = 0
  const totalAssignments = Math.pow(2, numVars)

  for (let mask = 0; mask < totalAssignments; mask++) {
    const assignment = new Map<number, boolean>()
    for (let v = 1; v <= numVars; v++) {
      assignment.set(v, ((mask >> (v - 1)) & 1) === 1)
    }
    if (satCheck(formula, assignment)) count++
  }
  return count
}

/**
 * Check if a CNF formula is satisfied by an assignment.
 */
export function satCheck(
  formula: number[][],
  assignment: Map<number, boolean>
): boolean {
  for (const clause of formula) {
    let satisfied = false
    for (const lit of clause) {
      const varNum = Math.abs(lit)
      const val = assignment.get(varNum) ?? false
      if (lit > 0 ? val : !val) {
        satisfied = true
        break
      }
    }
    if (!satisfied) return false
  }
  return true
}

/**
 * Check if counting problem is #P-complete (by reduction structure).
 * Simplified check for known #P-complete problems.
 */
export function isSharpPComplete(problem: string): boolean {
  const sharpPComplete = ['#SAT', 'Permanent', '#HamiltonianCycles', '#PerfectMatchings']
  return sharpPComplete.includes(problem)
}

// =============================================================================
// Theorem Runner
// =============================================================================

export function runComplexityAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Space complexity bounds
  results.push({
    name: 'constant_space_bounded',
    result: spaceBounded(() => 5, constantSpace)
  })
  results.push({
    name: 'log_space_bounded',
    result: spaceBounded(n => Math.ceil(Math.log2(n)), logSpace, 10, 2)
  })
  results.push({
    name: 'linear_space_bounded',
    result: spaceBounded(n => n, linearSpace)
  })

  // 2. isLogSpace
  results.push({
    name: 'log_is_log_space',
    result: isLogSpace(n => Math.ceil(Math.log2(n + 1)))
  })
  results.push({
    name: 'n_not_log_space',
    result: !isLogSpace(n => n)
  })

  // 3. isPolySpace
  results.push({
    name: 'n_is_poly_space',
    result: isPolySpace(n => n)
  })
  results.push({
    name: 'n2_is_poly_space',
    result: isPolySpace(n => n * n)
  })

  // 4. Complexity class inclusions
  results.push({
    name: 'P_in_NP',
    result: isIncluded('P', 'NP')
  })
  results.push({
    name: 'P_in_PSPACE',
    result: isIncluded('P', 'PSPACE')
  })
  results.push({
    name: 'NP_in_PSPACE',
    result: isIncluded('NP', 'PSPACE')
  })
  results.push({
    name: 'L_in_P',
    result: isIncluded('L', 'P')
  })

  // 5. PSPACE = NPSPACE (Savitch's theorem)
  results.push({
    name: 'PSPACE_eq_NPSPACE',
    result: classesEqual('PSPACE', 'NPSPACE')
  })

  // 6. Reflexivity
  results.push({
    name: 'P_eq_P',
    result: classesEqual('P', 'P')
  })

  // 7. Polynomial Hierarchy
  results.push({
    name: 'Sigma0_in_Sigma1',
    result: phIncluded('Sigma_0', 'Sigma_1')
  })
  results.push({
    name: 'Pi0_in_Pi1',
    result: phIncluded('Pi_0', 'Pi_1')
  })
  results.push({
    name: 'Delta1_in_Sigma1',
    result: phIncluded('Delta_1', 'Sigma_1')
  })

  // 8. PH to class mapping
  results.push({
    name: 'Sigma1_is_NP',
    result: phToClass('Sigma_1') === 'NP'
  })
  results.push({
    name: 'Sigma0_is_P',
    result: phToClass('Sigma_0') === 'P'
  })
  results.push({
    name: 'Pi1_is_coNP',
    result: phToClass('Pi_1') === 'co-NP'
  })

  // 9. Boolean circuit evaluation
  {
    const c = andCircuit(2)
    results.push({
      name: 'and_circuit_tt',
      result: evaluateCircuit(c, [true, true]) === true
    })
    results.push({
      name: 'and_circuit_tf',
      result: evaluateCircuit(c, [true, false]) === false
    })
  }

  {
    const c = orCircuit(2)
    results.push({
      name: 'or_circuit_ff',
      result: evaluateCircuit(c, [false, false]) === false
    })
    results.push({
      name: 'or_circuit_tf',
      result: evaluateCircuit(c, [true, false]) === true
    })
  }

  {
    const c = notCircuit()
    results.push({
      name: 'not_circuit_t',
      result: evaluateCircuit(c, [true]) === false
    })
    results.push({
      name: 'not_circuit_f',
      result: evaluateCircuit(c, [false]) === true
    })
  }

  // 10. Parity circuit
  {
    const c = parityCircuit(3)
    results.push({
      name: 'parity_ttf',
      result: evaluateCircuit(c, [true, true, false]) === false
    })
    results.push({
      name: 'parity_tff',
      result: evaluateCircuit(c, [true, false, false]) === true
    })
  }

  // 11. Circuit size
  results.push({
    name: 'and_circuit_size',
    result: circuitSize(andCircuit(3)) === 4 // 3 inputs + 1 AND gate
  })
  results.push({
    name: 'or_circuit_size',
    result: circuitSize(orCircuit(3)) === 4
  })

  // 12. Circuit depth
  results.push({
    name: 'and_circuit_depth',
    result: circuitDepth(andCircuit(3)) === 1
  })
  results.push({
    name: 'not_circuit_depth',
    result: circuitDepth(notCircuit()) === 1
  })

  // 13. Polynomial-size circuit families
  results.push({
    name: 'and_family_poly_size',
    result: isPolySize(andFamily)
  })
  results.push({
    name: 'or_family_poly_size',
    result: isPolySize(orFamily)
  })

  // 14. Counting complexity
  {
    // (x1 OR x2) has 3 satisfying assignments out of 4
    const formula = [[1, 2]]
    const count = countSatisfyingAssignments(formula, 2)
    results.push({
      name: 'count_sat_2var',
      result: count === 3
    })
  }
  {
    // (x1) AND (x2) has 1 satisfying assignment out of 4
    const formula = [[1], [2]]
    const count = countSatisfyingAssignments(formula, 2)
    results.push({
      name: 'count_sat_conjunction',
      result: count === 1
    })
  }

  // 15. #P-completeness
  results.push({
    name: 'sharp_sat_is_sharp_p_complete',
    result: isSharpPComplete('#SAT')
  })
  results.push({
    name: 'permanent_is_sharp_p_complete',
    result: isSharpPComplete('Permanent')
  })
  results.push({
    name: 'sort_not_sharp_p_complete',
    result: !isSharpPComplete('Sort')
  })

  // 16. Threshold circuit
  {
    const c = thresholdCircuit(3, 2)
    results.push({
      name: 'threshold_3_2_ttf',
      result: evaluateCircuit(c, [true, true, false]) === true
    })
    results.push({
      name: 'threshold_3_2_tff',
      result: evaluateCircuit(c, [true, false, false]) === false
    })
    results.push({
      name: 'threshold_3_2_ttt',
      result: evaluateCircuit(c, [true, true, true]) === false
    })
  }

  // 17. Environment setup
  {
    const env = createComplexityAdvancedEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('PClass') && env.has('NPClass') && env.has('CoNPClass') &&
        env.has('PSPACEClass') && env.has('Circuit') && env.has('OracleTuringMachine')
    })
  }

  return results
}
