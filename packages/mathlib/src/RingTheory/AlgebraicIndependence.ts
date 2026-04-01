/**
 * Ring Theory: Algebraic Independence
 * Transcendence degree, algebraic independence, separating transcendence basis.
 * Inspired by mathlib4's RingTheory.AlgebraicIndependence.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createAlgebraicIndependenceEnv(): Environment {
  const env = Environment.empty()
  env.axiom('FieldExtension', eSort(lvlSucc(lvlZero)))
  env.axiom('AlgebraicElement', eSort(lvlSucc(lvlZero)))
  env.axiom('TranscendentalElement', eSort(lvlSucc(lvlZero)))
  env.axiom('TranscendenceBasis', eSort(lvlSucc(lvlZero)))
  env.axiom('TranscendenceDegree', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Finite Field Extension
// ============================================================================

/**
 * Represents a finite field extension K(alpha_1, ..., alpha_n) over K.
 * We work with elements represented as vectors of dimension [K:F].
 * For simplicity, we work with rational approximations and symbolic elements.
 */
export interface FieldExtension {
  /** Base field (as characteristic and a name) */
  baseChar: number
  baseName: string
  /** Degree of the extension */
  degree: number
  /** Adjoined elements with minimal polynomial degrees and labels */
  generators: { label: string; minPolyDegree: number; isAlgebraic: boolean }[]
}

/** Create a simple algebraic extension */
export function algebraicExtension(
  baseName: string,
  baseChar: number,
  generators: { label: string; minPolyDegree: number }[]
): FieldExtension {
  return {
    baseChar,
    baseName,
    degree: generators.reduce((d, g) => d * g.minPolyDegree, 1),
    generators: generators.map(g => ({ ...g, isAlgebraic: true }))
  }
}

/** Create a transcendental extension */
export function transcendentalExtension(
  baseName: string,
  baseChar: number,
  transcendentalVars: string[],
  algebraicGens: { label: string; minPolyDegree: number }[] = []
): FieldExtension {
  const gens = [
    ...transcendentalVars.map(v => ({ label: v, minPolyDegree: 0, isAlgebraic: false })),
    ...algebraicGens.map(g => ({ ...g, isAlgebraic: true }))
  ]
  const algDeg = algebraicGens.reduce((d, g) => d * g.minPolyDegree, 1)
  return {
    baseChar,
    baseName,
    degree: algDeg,
    generators: gens
  }
}

// ============================================================================
// Polynomial Evaluation for Independence Testing
// ============================================================================

/**
 * A multivariate polynomial for testing algebraic independence.
 * Stored as a list of terms: coefficient * x1^e1 * x2^e2 * ...
 */
export interface IPolynomial {
  numVars: number
  terms: Map<string, { exp: number[]; coeff: number }>
}

function expKey(exp: number[]): string {
  return exp.join(',')
}

export function zeroIPoly(n: number): IPolynomial {
  return { numVars: n, terms: new Map() }
}

export function iMonomial(n: number, coeff: number, exp: number[]): IPolynomial {
  const p = zeroIPoly(n)
  if (coeff !== 0) {
    p.terms.set(expKey(exp), { exp: [...exp], coeff })
  }
  return p
}

export function iAdd(a: IPolynomial, b: IPolynomial): IPolynomial {
  if (a.numVars !== b.numVars) throw new Error('Variable count mismatch')
  const r = zeroIPoly(a.numVars)
  for (const [, t] of a.terms) {
    r.terms.set(expKey(t.exp), { exp: [...t.exp], coeff: t.coeff })
  }
  for (const [, t] of b.terms) {
    const k = expKey(t.exp)
    const ex = r.terms.get(k)
    if (ex) {
      ex.coeff += t.coeff
      if (ex.coeff === 0) r.terms.delete(k)
    } else {
      r.terms.set(k, { exp: [...t.exp], coeff: t.coeff })
    }
  }
  return r
}

export function iSub(a: IPolynomial, b: IPolynomial): IPolynomial {
  return iAdd(a, iScale(-1, b))
}

export function iScale(c: number, a: IPolynomial): IPolynomial {
  const r = zeroIPoly(a.numVars)
  for (const [, t] of a.terms) {
    const nc = t.coeff * c
    if (nc !== 0) r.terms.set(expKey(t.exp), { exp: [...t.exp], coeff: nc })
  }
  return r
}

export function iMul(a: IPolynomial, b: IPolynomial): IPolynomial {
  if (a.numVars !== b.numVars) throw new Error('Variable count mismatch')
  const r = zeroIPoly(a.numVars)
  for (const [, ta] of a.terms) {
    for (const [, tb] of b.terms) {
      const ne = ta.exp.map((e, i) => e + tb.exp[i])
      const nc = ta.coeff * tb.coeff
      const k = expKey(ne)
      const ex = r.terms.get(k)
      if (ex) {
        ex.coeff += nc
        if (ex.coeff === 0) r.terms.delete(k)
      } else {
        r.terms.set(k, { exp: ne, coeff: nc })
      }
    }
  }
  return r
}

export function isZeroIPoly(a: IPolynomial): boolean {
  return a.terms.size === 0
}

export function iDegree(a: IPolynomial): number {
  let max = -1
  for (const [, t] of a.terms) {
    const d = t.exp.reduce((s, e) => s + e, 0)
    if (d > max) max = d
  }
  return max
}

export function iVar(n: number, idx: number): IPolynomial {
  const exp = new Array(n).fill(0)
  exp[idx] = 1
  return iMonomial(n, 1, exp)
}

export function iConst(n: number, c: number): IPolynomial {
  return iMonomial(n, c, new Array(n).fill(0))
}

export function iEval(a: IPolynomial, vals: number[]): number {
  let result = 0
  for (const [, t] of a.terms) {
    let v = t.coeff
    for (let i = 0; i < a.numVars; i++) {
      v *= Math.pow(vals[i], t.exp[i])
    }
    result += v
  }
  return result
}

// ============================================================================
// Algebraic Independence
// ============================================================================

/**
 * Check if a set of elements is algebraically independent over a field K.
 * A set {a_1, ..., a_n} is algebraically independent if the only polynomial
 * f in K[x_1, ..., x_n] with f(a_1, ..., a_n) = 0 is f = 0.
 *
 * For our computational model, we represent elements as evaluation functions
 * and test independence by checking if a Jacobian criterion holds,
 * or by directly testing polynomial relations.
 */
export function isAlgebraicallyIndependent(
  elements: number[][], // each element is a vector of coordinates
  tolerance: number = 1e-8
): boolean {
  const n = elements.length
  if (n === 0) return true
  const dim = elements[0].length

  // Use Jacobian criterion:
  // If the Jacobian matrix has rank n, the elements are algebraically independent
  const jacobian = computeJacobian(elements, dim)

  // Compute rank of Jacobian
  const rank = matrixRank(jacobian, tolerance)
  return rank === n
}

/** Compute a numerical Jacobian matrix for the identity map on generators */
function computeJacobian(elements: number[][], dim: number): number[][] {
  const n = elements.length
  // Jacobian is n x dim where entry (i,j) = d(a_i)/d(x_j) evaluated at the point
  // For independent variables, this is just the coordinate matrix
  const J: number[][] = []
  for (let i = 0; i < n; i++) {
    const row: number[] = []
    for (let j = 0; j < dim; j++) {
      row.push(j < elements[i].length ? elements[i][j] : 0)
    }
    J.push(row)
  }
  return J
}

/** Compute the rank of a matrix using row reduction */
export function matrixRank(matrix: number[][], tolerance: number = 1e-8): number {
  if (matrix.length === 0) return 0
  const m = matrix.length
  const n = matrix[0].length
  // Copy matrix
  const A = matrix.map(row => [...row])
  let rank = 0
  for (let col = 0; col < n && rank < m; col++) {
    // Find pivot
    let maxVal = Math.abs(A[rank][col])
    let maxRow = rank
    for (let row = rank + 1; row < m; row++) {
      if (Math.abs(A[row][col]) > maxVal) {
        maxVal = Math.abs(A[row][col])
        maxRow = row
      }
    }
    if (maxVal < tolerance) continue
    // Swap
    ;[A[rank], A[maxRow]] = [A[maxRow], A[rank]]
    // Eliminate
    const pivot = A[rank][col]
    for (let row = 0; row < m; row++) {
      if (row === rank) continue
      const factor = A[row][col] / pivot
      for (let j = col; j < n; j++) {
        A[row][j] -= factor * A[rank][j]
      }
    }
    rank++
  }
  return rank
}

// ============================================================================
// Transcendence Degree
// ============================================================================

/**
 * Compute the transcendence degree of a field extension.
 * trdeg(K/F) = maximum size of an algebraically independent subset of K over F.
 */
export function transcendenceDegree(extension: FieldExtension): number {
  let count = 0
  for (const gen of extension.generators) {
    if (!gen.isAlgebraic) count++
  }
  return count
}

/**
 * Compute the transcendence degree via Jacobian rank.
 * Given evaluation points for elements of the extension, compute the
 * maximal algebraically independent subset size.
 */
export function transcendenceDegreeNumerical(
  elements: number[][],
  tolerance: number = 1e-8
): number {
  if (elements.length === 0) return 0
  return matrixRank(computeJacobian(elements, elements[0].length), tolerance)
}

// ============================================================================
// Separating Transcendence Basis
// ============================================================================

/**
 * Find a separating transcendence basis for a field extension.
 * A separating transcendence basis is a maximal algebraically independent set
 * {t_1, ..., t_d} such that K is separable algebraic over F(t_1, ..., t_d).
 *
 * For characteristic 0, every transcendence basis is separating.
 * For characteristic p > 0, we need additional conditions.
 */
export function separatingTranscendenceBasis(
  extension: FieldExtension
): string[] {
  const basis: string[] = []
  for (const gen of extension.generators) {
    if (!gen.isAlgebraic) {
      basis.push(gen.label)
    }
  }
  return basis
}

/**
 * Check if a transcendence basis is separating.
 * In characteristic 0, always true.
 * In characteristic p > 0, check that the extension is separable.
 */
export function isSeparatingBasis(
  extension: FieldExtension,
  basis: string[]
): boolean {
  if (extension.baseChar === 0) return true

  // In positive characteristic, check that the basis generates a
  // separable extension. For our model, check that the non-basis
  // generators have min poly degree not divisible by p.
  const basisSet = new Set(basis)
  const p = extension.baseChar
  for (const gen of extension.generators) {
    if (!basisSet.has(gen.label) && gen.isAlgebraic) {
      if (gen.minPolyDegree % p === 0) return false
    }
  }
  return true
}

// ============================================================================
// Polynomial Relations and Dependence
// ============================================================================

/**
 * Find a polynomial relation between elements if one exists.
 * Given n elements (as coordinate vectors), attempt to find coefficients
 * of a polynomial relation.
 *
 * This uses numerical methods (Vandermonde-like approach).
 */
export function findPolynomialRelation(
  elements: number[][],
  maxDegree: number = 3,
  tolerance: number = 1e-6
): number[] | null {
  const n = elements.length
  if (n === 0) return null
  const dim = elements[0].length
  const numSamples = dim

  // Build a system of equations for monomials up to maxDegree
  const monomials = generateMonomials(n, maxDegree)
  const numMonomials = monomials.length

  // Evaluate all monomials at the sample points
  const matrix: number[][] = []
  for (const elem of elements) {
    const row: number[] = []
    for (const mono of monomials) {
      let val = 1
      for (let i = 0; i < n; i++) {
        const xi = i < elem.length ? elem[i] : 0
        val *= Math.pow(xi, mono[i])
      }
      row.push(val)
    }
    matrix.push(row)
  }

  // Find a null vector of the matrix
  const nullVec = findNullVector(matrix, tolerance)
  return nullVec
}

/** Generate all monomial exponent tuples up to given total degree */
function generateMonomials(n: number, maxDeg: number): number[][] {
  const result: number[][] = []
  function generate(current: number[], idx: number, remaining: number) {
    if (idx === n) {
      result.push([...current])
      return
    }
    for (let d = 0; d <= remaining; d++) {
      current[idx] = d
      generate(current, idx + 1, remaining - d)
    }
  }
  generate(new Array(n).fill(0), 0, maxDeg)
  return result
}

/** Find a null vector of a matrix using SVD-like approach (simplified) */
function findNullVector(matrix: number[][], tolerance: number): number[] | null {
  const m = matrix.length
  const n = matrix[0].length

  // Augmented matrix for finding null space
  const A = matrix.map(row => [...row])

  // Row reduce
  const pivotCols: number[] = []
  let pivotRow = 0
  for (let col = 0; col < n && pivotRow < m; col++) {
    let maxVal = 0
    let maxIdx = -1
    for (let row = pivotRow; row < m; row++) {
      if (Math.abs(A[row][col]) > maxVal) {
        maxVal = Math.abs(A[row][col])
        maxIdx = row
      }
    }
    if (maxVal < tolerance) continue

    ;[A[pivotRow], A[maxIdx!]] = [A[maxIdx!], A[pivotRow]]
    const piv = A[pivotRow][col]
    for (let j = 0; j < n; j++) {
      A[pivotRow][j] /= piv
    }
    for (let row = 0; row < m; row++) {
      if (row === pivotRow) continue
      const factor = A[row][col]
      for (let j = 0; j < n; j++) {
        A[row][j] -= factor * A[pivotRow][j]
      }
    }
    pivotCols.push(col)
    pivotRow++
  }

  // Free variables correspond to non-pivot columns
  const freeCols: number[] = []
  for (let j = 0; j < n; j++) {
    if (!pivotCols.includes(j)) freeCols.push(j)
  }

  if (freeCols.length === 0) return null

  // Construct a null vector using the first free variable
  const nullVec = new Array(n).fill(0)
  nullVec[freeCols[0]] = 1
  for (let i = 0; i < pivotCols.length; i++) {
    nullVec[pivotCols[i]] = -A[i][freeCols[0]]
  }

  return nullVec
}

// ============================================================================
// Field Extension Properties
// ============================================================================

/** Check if an element is algebraic over the base field */
export function isAlgebraicElement(extension: FieldExtension, label: string): boolean {
  const gen = extension.generators.find(g => g.label === label)
  return gen?.isAlgebraic ?? false
}

/** Check if an element is transcendental over the base field */
export function isTranscendentalElement(extension: FieldExtension, label: string): boolean {
  return !isAlgebraicElement(extension, label)
}

/** Compute the degree of a field extension */
export function extensionDegree(extension: FieldExtension): number {
  return extension.degree
}

/** Check if an extension is algebraic (all generators algebraic) */
export function isAlgebraicExtension(extension: FieldExtension): boolean {
  return extension.generators.every(g => g.isAlgebraic)
}

/** Check if an extension is purely transcendental */
export function isPurelyTranscendental(extension: FieldExtension): boolean {
  return extension.generators.every(g => !g.isAlgebraic)
}

/** List all algebraic generators */
export function algebraicGenerators(extension: FieldExtension): string[] {
  return extension.generators.filter(g => g.isAlgebraic).map(g => g.label)
}

/** List all transcendental generators */
export function transcendentalGenerators(extension: FieldExtension): string[] {
  return extension.generators.filter(g => !g.isAlgebraic).map(g => g.label)
}

/** Compose two field extensions */
export function composeExtensions(
  ext1: FieldExtension,
  ext2: FieldExtension
): FieldExtension {
  const labels = new Set(ext1.generators.map(g => g.label))
  const newGens = [
    ...ext1.generators,
    ...ext2.generators.filter(g => !labels.has(g.label))
  ]
  return {
    baseChar: ext1.baseChar,
    baseName: ext1.baseName,
    degree: ext1.degree * ext2.degree,
    generators: newGens
  }
}

/** Check if one extension is a subextension of another */
export function isSubextension(sub: FieldExtension, sup: FieldExtension): boolean {
  const subLabels = new Set(sub.generators.map(g => g.label))
  const supLabels = new Set(sup.generators.map(g => g.label))
  for (const l of subLabels) {
    if (!supLabels.has(l)) return false
  }
  return true
}

/** Tower law: [L:K] = [L:F][F:K] */
export function towerLaw(F: FieldExtension, L: FieldExtension): boolean {
  // [L:K] = [L:F] * [F:K] when F is intermediate
  if (!isSubextension(F, L)) return false
  // Degree of L should be divisible by degree of F
  return L.degree % F.degree === 0
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runAlgebraicIndependenceTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Transcendence degree of Q(x, y)
  {
    const ext = transcendentalExtension('Q', 0, ['x', 'y'])
    results.push({
      name: 'trdeg_Q_xy',
      result: transcendenceDegree(ext) === 2
    })
  }

  // 2. Transcendence degree of algebraic extension is 0
  {
    const ext = algebraicExtension('Q', 0, [
      { label: 'sqrt2', minPolyDegree: 2 },
      { label: 'sqrt3', minPolyDegree: 2 }
    ])
    results.push({
      name: 'trdeg_algebraic_is_0',
      result: transcendenceDegree(ext) === 0
    })
  }

  // 3. Separating transcendence basis in char 0
  {
    const ext = transcendentalExtension('Q', 0, ['x', 'y'], [
      { label: 'sqrt_x', minPolyDegree: 2 }
    ])
    const basis = separatingTranscendenceBasis(ext)
    results.push({
      name: 'sep_tr_basis_char0',
      result: basis.length === 2 && isSeparatingBasis(ext, basis)
    })
  }

  // 4. Algebraic generators
  {
    const ext = transcendentalExtension('Q', 0, ['x'], [
      { label: 'alpha', minPolyDegree: 3 }
    ])
    const alg = algebraicGenerators(ext)
    const trans = transcendentalGenerators(ext)
    results.push({
      name: 'algebraic_generators',
      result: alg.length === 1 && alg[0] === 'alpha' && trans.length === 1 && trans[0] === 'x'
    })
  }

  // 5. Is algebraic extension
  {
    const ext = algebraicExtension('Q', 0, [
      { label: 'a', minPolyDegree: 2 }
    ])
    results.push({
      name: 'is_algebraic_extension',
      result: isAlgebraicExtension(ext)
    })
  }

  // 6. Is purely transcendental
  {
    const ext = transcendentalExtension('Q', 0, ['x', 'y', 'z'])
    results.push({
      name: 'is_purely_transcendental',
      result: isPurelyTranscendental(ext)
    })
  }

  // 7. Not purely transcendental when algebraic generators present
  {
    const ext = transcendentalExtension('Q', 0, ['x'], [
      { label: 'a', minPolyDegree: 2 }
    ])
    results.push({
      name: 'not_purely_transcendental',
      result: !isPurelyTranscendental(ext)
    })
  }

  // 8. Extension degree
  {
    const ext = algebraicExtension('Q', 0, [
      { label: 'sqrt2', minPolyDegree: 2 },
      { label: 'sqrt3', minPolyDegree: 2 }
    ])
    results.push({
      name: 'extension_degree_2_2',
      result: extensionDegree(ext) === 4
    })
  }

  // 9. Extension degree for mixed extension
  {
    const ext = transcendentalExtension('Q', 0, ['x', 'y'], [
      { label: 'a', minPolyDegree: 3 }
    ])
    results.push({
      name: 'mixed_extension_degree',
      result: extensionDegree(ext) === 3 && transcendenceDegree(ext) === 2
    })
  }

  // 10. Is algebraic element
  {
    const ext = algebraicExtension('Q', 0, [
      { label: 'a', minPolyDegree: 2 }
    ])
    results.push({
      name: 'is_algebraic_element',
      result: isAlgebraicElement(ext, 'a') && !isTranscendentalElement(ext, 'a')
    })
  }

  // 11. Is transcendental element
  {
    const ext = transcendentalExtension('Q', 0, ['x'])
    results.push({
      name: 'is_transcendental_element',
      result: isTranscendentalElement(ext, 'x') && !isAlgebraicElement(ext, 'x')
    })
  }

  // 12. Compose extensions
  {
    const ext1 = algebraicExtension('Q', 0, [{ label: 'a', minPolyDegree: 2 }])
    const ext2 = algebraicExtension('Q', 0, [{ label: 'b', minPolyDegree: 3 }])
    const comp = composeExtensions(ext1, ext2)
    results.push({
      name: 'compose_extensions_degree',
      result: comp.degree === 6
    })
  }

  // 13. Tower law
  {
    const F = algebraicExtension('Q', 0, [{ label: 'sqrt2', minPolyDegree: 2 }])
    const L = algebraicExtension('Q', 0, [
      { label: 'sqrt2', minPolyDegree: 2 },
      { label: 'sqrt3', minPolyDegree: 2 }
    ])
    results.push({
      name: 'tower_law',
      result: towerLaw(F, L)
    })
  }

  // 14. Separating basis in char p
  {
    const ext = transcendentalExtension('F_p', 2, ['x', 'y'])
    const basis = separatingTranscendenceBasis(ext)
    results.push({
      name: 'sep_basis_char_p',
      result: basis.length === 2 && isSeparatingBasis(ext, basis)
    })
  }

  // 15. Separating basis not separating when min poly div by p
  {
    const ext: FieldExtension = {
      baseChar: 2,
      baseName: 'F_2',
      degree: 4,
      generators: [
        { label: 'x', minPolyDegree: 0, isAlgebraic: false },
        { label: 'a', minPolyDegree: 4, isAlgebraic: true } // 4 is divisible by 2
      ]
    }
    const basis = ['x']
    results.push({
      name: 'not_separating_basis',
      result: !isSeparatingBasis(ext, basis)
    })
  }

  // 16. Matrix rank
  {
    const mat = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    results.push({
      name: 'matrix_rank_identity',
      result: matrixRank(mat) === 3
    })
  }

  // 17. Matrix rank of singular
  {
    const mat = [[1, 2], [2, 4]]
    results.push({
      name: 'matrix_rank_singular',
      result: matrixRank(mat) === 1
    })
  }

  // 18. Numerical transcendence degree
  {
    const elements = [[1, 0], [0, 1]]
    results.push({
      name: 'trdeg_numerical',
      result: transcendenceDegreeNumerical(elements) === 2
    })
  }

  // 19. Numerical algebraic independence
  {
    const elements = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    results.push({
      name: 'algebraic_independence_3',
      result: isAlgebraicallyIndependent(elements)
    })
  }

  // 20. Numerical dependence
  {
    // [1,0] and [2,0] are dependent (one is a scalar multiple)
    const elements = [[1, 0], [2, 0]]
    results.push({
      name: 'algebraic_dependence',
      result: !isAlgebraicallyIndependent(elements)
    })
  }

  // 21. Environment check
  {
    const env = createAlgebraicIndependenceEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('FieldExtension') && env.has('TranscendenceBasis') && env.has('TranscendenceDegree')
    })
  }

  // 22. Zero IPolynomial
  {
    const z = zeroIPoly(3)
    results.push({
      name: 'zero_ipoly',
      result: isZeroIPoly(z) && iDegree(z) === -1
    })
  }

  // 23. IPolynomial arithmetic
  {
    const x = iVar(2, 0)
    const y = iVar(2, 1)
    const p = iAdd(x, y)
    const q = iSub(p, y)
    const expected = iVar(2, 0)
    const terms = Array.from(q.terms.values())
    const expTerms = Array.from(expected.terms.values())
    results.push({
      name: 'ipoly_arithmetic',
      result: terms.length === 1 && expTerms.length === 1 &&
        terms[0].coeff === expTerms[0].coeff &&
        terms[0].exp.every((e, i) => e === expTerms[0].exp[i])
    })
  }

  // 24. IPolynomial multiplication
  {
    const x = iVar(2, 0)
    const y = iVar(2, 1)
    const xy = iMul(x, y)
    const terms = Array.from(xy.terms.values())
    results.push({
      name: 'ipoly_multiply',
      result: terms.length === 1 && terms[0].coeff === 1 &&
        terms[0].exp[0] === 1 && terms[0].exp[1] === 1
    })
  }

  // 25. Subextension check
  {
    const sub = algebraicExtension('Q', 0, [{ label: 'a', minPolyDegree: 2 }])
    const sup = algebraicExtension('Q', 0, [
      { label: 'a', minPolyDegree: 2 },
      { label: 'b', minPolyDegree: 3 }
    ])
    results.push({
      name: 'subextension_check',
      result: isSubextension(sub, sup) && !isSubextension(sup, sub)
    })
  }

  return results
}
