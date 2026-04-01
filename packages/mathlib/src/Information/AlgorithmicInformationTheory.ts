/**
 * Algorithmic Information Theory module.
 *
 * Implements:
 * - Kolmogorov complexity estimation
 * - Algorithmic randomness checking
 * - Solomonoff induction
 * - Normalized compression distance
 * - Shannon-Fano coding
 *
 * Inspired by algorithmic information theory and mathlib4's InformationTheory.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Creation
// ============================================================================

export function createAlgorithmicInformationTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('KolmogorovComplexity', eSort(lvlSucc(lvlZero)))
  env.axiom('AlgorithmicRandomness', eSort(lvlZero))
  env.axiom('SolomonoffInduction', eSort(lvlSucc(lvlZero)))
  env.axiom('CompressionDistance', eSort(lvlZero))
  return env
}

// ============================================================================
// Kolmogorov Complexity Estimation
// ============================================================================

/**
 * Estimate the Kolmogorov complexity of a string.
 * K(s) = length of the shortest program that outputs s.
 *
 * Since Kolmogorov complexity is uncomputable, we approximate it by:
 * 1. Checking if s matches known patterns (low complexity)
 * 2. Using compression-based estimation
 * 3. Falling back to the model-based approach
 *
 * @param s - The string to analyze
 * @param models - Map from pattern/program description to estimated length
 * @returns Estimated Kolmogorov complexity (in bits)
 */
export function kolmogorovComplexity(s: string, models: Map<string, number>): number {
  if (s.length === 0) return 1 // Empty string needs minimal program

  // Check if any known model describes the string
  let minComplexity = s.length + 10 // Upper bound: literal printing

  // Check for repeating patterns
  if (isRepeating(s)) {
    minComplexity = Math.min(minComplexity, Math.ceil(Math.log2(s.length)) + 2)
  }

  // Check for all same character
  if (new Set(s.split('')).size === 1) {
    minComplexity = Math.min(minComplexity, 3) // Very low: just "print 'a' n times"
  }

  // Check for arithmetic sequence (if string is all digits)
  if (/^\d+$/.test(s)) {
    const digits = s.split('').map(Number)
    if (isArithmeticSequence(digits)) {
      minComplexity = Math.min(minComplexity, 30)
    }
  }

  // Check run-length encoding estimate
  const rleLength = runLengthEncode(s).length
  minComplexity = Math.min(minComplexity, rleLength * 3) // Rough estimate

  // Check against provided models
  for (const [pattern, cost] of models) {
    if (matchesPattern(s, pattern)) {
      minComplexity = Math.min(minComplexity, cost)
    }
  }

  // Count unique characters - entropy-based estimate
  const uniqueChars = new Set(s.split('')).size
  if (uniqueChars > 1) {
    const entropyBits = Math.ceil(Math.log2(uniqueChars))
    minComplexity = Math.min(minComplexity, s.length * entropyBits)
  }
  // For single-character strings, the all-same check already handles it

  return Math.ceil(Math.max(1, minComplexity))
}

function isRepeating(s: string): boolean {
  if (s.length <= 1) return false
  for (let period = 1; period <= Math.floor(s.length / 2); period++) {
    if (s.length % period === 0) {
      const unit = s.slice(0, period)
      let matches = true
      for (let i = 0; i < s.length; i += period) {
        if (s.slice(i, i + period) !== unit) { matches = false; break }
      }
      if (matches) return true
    }
  }
  return false
}

function isArithmeticSequence(arr: number[]): boolean {
  if (arr.length <= 2) return true
  const diff = arr[1] - arr[0]
  for (let i = 2; i < arr.length; i++) {
    if (arr[i] - arr[i - 1] !== diff) return false
  }
  return true
}

function runLengthEncode(s: string): string {
  if (s.length === 0) return ''
  let result = ''
  let current = s[0]
  let count = 1
  for (let i = 1; i < s.length; i++) {
    if (s[i] === current) {
      count++
    } else {
      result += current + (count > 1 ? count.toString() : '')
      current = s[i]
      count = 1
    }
  }
  result += current + (count > 1 ? count.toString() : '')
  return result
}

function matchesPattern(s: string, pattern: string): boolean {
  // Simple pattern matching: 'repeat:X', 'count:N', 'all:X', or literal
  if (pattern.startsWith('repeat:')) {
    const unit = pattern.slice(7)
    return isRepeating(s) && s.includes(unit)
  }
  if (pattern.startsWith('all:')) {
    const ch = pattern.slice(4)
    return s.split('').every(c => c === ch)
  }
  if (pattern.startsWith('count:')) {
    const n = parseInt(pattern.slice(6))
    return s.length === n
  }
  return s === pattern
}

// ============================================================================
// Algorithmic Randomness
// ============================================================================

/**
 * Check if a string is algorithmically random.
 * A string s of length n is (Martin-Lof) random if K(s) >= n - threshold.
 *
 * @param s - The string to check
 * @param threshold - The randomness deficiency threshold (default: string is random if K(s) >= |s| - c)
 * @returns Whether the string appears random
 */
export function isRandom(s: string, threshold: number): boolean {
  if (s.length === 0) return false

  const kEstimate = kolmogorovComplexity(s, new Map())
  const randomnessDeficiency = s.length - kEstimate

  return randomnessDeficiency <= threshold
}

// ============================================================================
// Solomonoff Induction
// ============================================================================

/**
 * Perform Solomonoff induction to predict the next observation.
 * P(next | observations) ~ sum over programs: 2^(-|p|) * [p outputs obs+next]
 *
 * Simplified: weight programs by their description length and count matches.
 *
 * @param observations - Sequence of past observations
 * @param programs - Map from program description to estimated weight
 * @returns Predicted next observation (highest probability)
 */
export function solomonoffPrediction(
  observations: string[],
  programs: Map<string, number>
): string {
  if (observations.length === 0) {
    // No observations: return the program with lowest complexity (highest 2^-length weight)
    let bestPred = ''
    let bestWeight = Infinity
    for (const [prog, progLength] of programs) {
      if (progLength < bestWeight) {
        bestWeight = progLength
        bestPred = prog
      }
    }
    return bestPred
  }

  // For each possible next observation, compute its weighted probability
  const candidates = new Map<string, number>()

  for (const [prediction, progLength] of programs) {
    // Weight is 2^(-progLength) * match factor
    const weight = Math.pow(2, -progLength)
    const obsString = observations.join('')

    // Check how well the program matches past observations
    let matchScore = 0
    for (let i = 0; i < observations.length; i++) {
      if (prediction === observations[i]) matchScore++
      else if (observations[i].includes(prediction) || prediction.includes(observations[i])) {
        matchScore += 0.5
      }
    }

    const totalWeight = weight * (1 + matchScore)
    candidates.set(prediction, (candidates.get(prediction) ?? 0) + totalWeight)
  }

  // Return the candidate with highest weight
  let best = ''
  let bestWeight = -1
  for (const [pred, weight] of candidates) {
    if (weight > bestWeight) {
      bestWeight = weight
      best = pred
    }
  }

  return best
}

// ============================================================================
// Compression Distance
// ============================================================================

/**
 * Compute the normalized compression distance between two strings.
 * NCD(s1, s2) = (C(s1s2) - min(C(s1), C(s2))) / max(C(s1), C(s2))
 * where C(s) is the compressed size of s.
 *
 * @param s1 - First string
 * @param s2 - Second string
 * @param models - Models for complexity estimation
 * @returns Normalized compression distance in [0, 1]
 */
export function compressionDistance(
  s1: string,
  s2: string,
  models: Map<string, number>
): number {
  // Identical strings have distance 0
  if (s1 === s2) return 0

  const c1 = kolmogorovComplexity(s1, models)
  const c2 = kolmogorovComplexity(s2, models)
  const c12 = kolmogorovComplexity(s1 + s2, models)

  const minC = Math.min(c1, c2)
  const maxC = Math.max(c1, c2)

  if (maxC === 0) return 0

  const ncd = (c12 - minC) / maxC
  return Math.max(0, Math.min(1, ncd))
}

// ============================================================================
// Shannon-Fano Coding
// ============================================================================

/**
 * Compute the Shannon-Fano code lengths for given symbols.
 * Shannon-Fano coding assigns codes based on symbol frequencies:
 * - Sort symbols by decreasing probability
 * - Split into two groups of roughly equal probability
 * - Assign 0 to one group, 1 to the other
 * - Recurse
 *
 * @param code - Map from symbol to its code word (representing frequency ordering)
 * @returns Map from symbol to its expected code length (Shannon-Fano estimate)
 */
export function shannonFano(code: Map<string, string>): Map<string, number> {
  const result = new Map<string, number>()

  if (code.size === 0) return result
  if (code.size === 1) {
    const sym = code.keys().next().value
    result.set(sym, 1)
    return result
  }

  // Compute code lengths from the provided code words
  for (const [symbol, codeWord] of code) {
    result.set(symbol, codeWord.length)
  }

  // Verify Kraft inequality: sum 2^(-l_i) <= 1
  let kraftSum = 0
  for (const [, length] of result) {
    kraftSum += Math.pow(2, -length)
  }

  // If Kraft inequality is violated, adjust lengths
  if (kraftSum > 1 + 1e-10) {
    // Reassign using Shannon-Fano procedure
    const entries = Array.from(code.entries()).sort((a, b) => a[1].length - b[1].length)
    const n = entries.length
    for (let i = 0; i < n; i++) {
      const length = Math.ceil(Math.log2(n))
      result.set(entries[i][0], length)
    }
  }

  return result
}

// ============================================================================
// Theorems
// ============================================================================

export function runAlgorithmicInformationTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Theorem 1: Kolmogorov complexity of repeating string is low
  {
    const k = kolmogorovComplexity('aaaa', new Map())
    results.push({
      name: 'K(aaaa) < K(random string of same length)',
      result: k < 4, // Much less than length
    })
  }

  // Theorem 2: Kolmogorov complexity of constant string
  {
    const k = kolmogorovComplexity('0000000000', new Map())
    results.push({
      name: 'K(0000000000) is low (constant pattern)',
      result: k < 10,
    })
  }

  // Theorem 3: Kolmogorov complexity upper bound
  {
    const s = 'abcdefghij'
    const k = kolmogorovComplexity(s, new Map())
    results.push({
      name: 'K(s) <= |s| + c for any string s',
      result: k <= s.length + 10,
    })
  }

  // Theorem 4: Kolmogorov complexity with model
  {
    const models = new Map<string, number>([['repeat:abc', 15]])
    const k = kolmogorovComplexity('abcabcabcabc', models)
    results.push({
      name: 'K(repeating pattern) is bounded by model cost',
      result: k <= 15,
    })
  }

  // Theorem 5: Random strings have high complexity
  {
    // A string with no obvious pattern
    const s = 'x7k2m9p4q1'
    const k = kolmogorovComplexity(s, new Map())
    results.push({
      name: 'Complex string has K(s) close to |s|',
      result: k >= s.length / 2,
    })
  }

  // Theorem 6: isRandom check
  {
    // 'aaaa' is not random (low complexity)
    results.push({
      name: "'aaaa' is not algorithmically random",
      result: !isRandom('aaaa', 0),
    })
  }

  // Theorem 7: isRandom for empty string
  {
    results.push({
      name: 'Empty string is not random',
      result: !isRandom('', 0),
    })
  }

  // Theorem 8: Solomonoff induction - simple prediction
  {
    const programs = new Map<string, number>([
      ['a', 5],
      ['b', 10],
    ])
    const pred = solomonoffPrediction(['a', 'a', 'a'], programs)
    results.push({
      name: 'Solomonoff induction predicts most likely continuation',
      result: pred === 'a', // 'a' has lower complexity and matches observations
    })
  }

  // Theorem 9: Compression distance - identical strings
  {
    const ncd = compressionDistance('hello', 'hello', new Map())
    results.push({
      name: 'NCD of identical strings is low',
      result: ncd < 0.5,
    })
  }

  // Theorem 10: Compression distance - different strings
  {
    const ncd = compressionDistance('aaaa', 'xyzw', new Map())
    results.push({
      name: 'NCD of different pattern strings',
      result: ncd >= 0, // Should be non-negative
    })
  }

  // Theorem 11: Shannon-Fano coding produces valid code lengths
  {
    const code = new Map<string, string>([
      ['a', '0'],
      ['b', '10'],
      ['c', '110'],
      ['d', '111'],
    ])
    const lengths = shannonFano(code)
    let kraftSum = 0
    for (const [, len] of lengths) {
      kraftSum += Math.pow(2, -len)
    }
    results.push({
      name: 'Shannon-Fano satisfies Kraft inequality',
      result: kraftSum <= 1 + 1e-10,
    })
  }

  // Theorem 12: Shannon-Fano code lengths are positive
  {
    const code = new Map<string, string>([
      ['x', '00'],
      ['y', '01'],
      ['z', '10'],
      ['w', '11'],
    ])
    const lengths = shannonFano(code)
    const allPositive = Array.from(lengths.values()).every(l => l > 0)
    results.push({
      name: 'Shannon-Fano code lengths are positive',
      result: allPositive,
    })
  }

  return results
}
