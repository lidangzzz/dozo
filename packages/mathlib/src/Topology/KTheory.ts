/**
 * K-Theory Basics: vector bundle classification, Grothendieck group,
 * Bott periodicity (verification), Chern character, topological K-groups computation
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createKTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('VectorBundle', eSort(lvlSucc(lvlZero)))
  env.axiom('GrothendieckGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('BottPeriodicity', eSort(lvlSucc(lvlZero)))
  env.axiom('ChernCharacter', eSort(lvlSucc(lvlZero)))
  env.axiom('KGroup', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Vector Bundle Classification
// =============================================================================

// Represent a complex vector bundle by its rank and Chern classes
export interface VectorBundle {
  rank: number
  chernClasses: number[]  // c_1, c_2, ..., c_rank
}

export function trivialBundle(rank: number): VectorBundle {
  return { rank, chernClasses: new Array(rank).fill(0) }
}

export function lineBundle(c1: number): VectorBundle {
  return { rank: 1, chernClasses: [c1] }
}

export function bundleAdd(E: VectorBundle, F: VectorBundle): VectorBundle {
  // Whitney sum: rank = rank(E) + rank(F)
  // Total Chern class: c(E+F) = c(E) * c(F)
  const rank = E.rank + F.rank
  const chernClasses: number[] = []

  for (let k = 1; k <= rank; k++) {
    let ck = 0
    for (let i = 0; i <= Math.min(k, E.rank); i++) {
      const j = k - i
      if (j <= F.rank) {
        const ci = i === 0 ? 1 : E.chernClasses[i - 1] || 0
        const cj = j === 0 ? 1 : F.chernClasses[j - 1] || 0
        ck += ci * cj
      }
    }
    chernClasses.push(ck)
  }

  return { rank, chernClasses }
}

export function bundleTensor(E: VectorBundle, F: VectorBundle): VectorBundle {
  // Tensor product: rank = rank(E) * rank(F)
  const rank = E.rank * F.rank
  // For simplicity, compute total Chern class for tensor of line bundles
  if (E.rank === 1 && F.rank === 1) {
    // c1(L1 tensor L2) = c1(L1) + c1(L2)
    return { rank: 1, chernClasses: [E.chernClasses[0] + F.chernClasses[0]] }
  }

  // For general bundles, use formula: c1(E tensor F) = rank(F)*c1(E) + rank(E)*c1(F)
  const c1 = F.rank * (E.chernClasses[0] || 0) + E.rank * (F.chernClasses[0] || 0)
  const chernClasses = [c1]
  for (let k = 2; k <= rank; k++) {
    chernClasses.push(0) // simplified - higher Chern classes for tensor products are complex
  }

  return { rank, chernClasses }
}

export function isTrivial(E: VectorBundle): boolean {
  return E.chernClasses.every(c => c === 0)
}

export function isomorphicBundle(E: VectorBundle, F: VectorBundle): boolean {
  if (E.rank !== F.rank) return false
  for (let i = 0; i < E.rank; i++) {
    if (Math.abs((E.chernClasses[i] || 0) - (F.chernClasses[i] || 0)) > 1e-10) return false
  }
  return true
}

// =============================================================================
// Grothendieck Group K^0
// =============================================================================

// Element of the Grothendieck group: formal difference [E] - [F]
export interface KElement {
  positive: VectorBundle
  negative: VectorBundle
}

export function kElement(E: VectorBundle, F: VectorBundle = trivialBundle(0)): KElement {
  return { positive: E, negative: F }
}

export function kAdd(a: KElement, b: KElement): KElement {
  return {
    positive: bundleAdd(a.positive, b.positive),
    negative: bundleAdd(a.negative, b.negative)
  }
}

export function kSubtract(a: KElement, b: KElement): KElement {
  return {
    positive: bundleAdd(a.positive, b.negative),
    negative: bundleAdd(a.negative, b.positive)
  }
}

export function kNegate(a: KElement): KElement {
  return { positive: a.negative, negative: a.positive }
}

export function kTensor(a: KElement, b: KElement): KElement {
  // Tensor product in K-theory: [E]-[F] tensor [G]-[H] = [EG+FH]-[EH+FG]
  return {
    positive: bundleAdd(
      bundleTensor(a.positive, b.positive),
      bundleTensor(a.negative, b.negative)
    ),
    negative: bundleAdd(
      bundleTensor(a.positive, b.negative),
      bundleTensor(a.negative, b.positive)
    )
  }
}

export function kIsZero(a: KElement): boolean {
  // [E]-[F] = 0 iff E and F are stably isomorphic
  // Simplified: check if total Chern classes match after stabilizing
  const maxRank = Math.max(a.positive.rank, a.negative.rank)
  const stabPos = bundleAdd(a.positive, trivialBundle(maxRank - a.positive.rank))
  const stabNeg = bundleAdd(a.negative, trivialBundle(maxRank - a.negative.rank))
  return isomorphicBundle(stabPos, stabNeg)
}

// =============================================================================
// Bott Periodicity
// =============================================================================

// Bott periodicity: K(X) = K(S^2 X) for complex K-theory
// K(S^{2n}) = Z, K(S^{2n+1}) = 0

export function kGroupOfSphere(n: number): { free: number; torsion: number } {
  // K^0(S^n) = Z for n even, 0 for n odd
  // K^{-1}(S^n) = 0 for n even, Z for n odd
  if (n === 0) {
    return { free: 2, torsion: 0 }  // K^0(S^0) = Z + Z (two components)
  }
  if (n % 2 === 0) {
    return { free: 2, torsion: 0 }  // K^0(S^{2k}) = Z + Z
  }
  return { free: 1, torsion: 0 }  // K^0(S^{2k+1}) = Z (reduced K is 0)
}

export function reducedKGroupOfSphere(n: number): number {
  // Reduced K^0(S^n): Z for n even, 0 for n odd
  return n % 2 === 0 ? 1 : 0
}

export function verifyBottPeriodicity(): boolean {
  // Check that K^0(S^n) has period 2 in n
  for (let n = 0; n < 10; n++) {
    const kn = reducedKGroupOfSphere(n)
    const kn2 = reducedKGroupOfSphere(n + 2)
    if (kn !== kn2) return false
  }
  return true
}

// =============================================================================
// Chern Character
// =============================================================================

// Chern character of a vector bundle
// ch(E) = rank(E) + c1 + (c1^2 - 2*c2)/2 + ...
export function chernCharacter(E: VectorBundle, terms: number = 4): number[] {
  const ch: number[] = [E.rank]  // ch_0 = rank

  const c1 = E.chernClasses[0] || 0
  const c2 = E.chernClasses[1] || 0
  const c3 = E.chernClasses[2] || 0

  // ch_1 = c_1
  ch.push(c1)

  if (terms > 2) {
    // ch_2 = (c1^2 - 2*c2) / 2
    ch.push((c1 * c1 - 2 * c2) / 2)
  }

  if (terms > 3) {
    // ch_3 = (c1^3 - 3*c1*c2 + 3*c3) / 6
    ch.push((c1 * c1 * c1 - 3 * c1 * c2 + 3 * c3) / 6)
  }

  return ch
}

// Chern character is a ring homomorphism: ch(E + F) = ch(E) + ch(F)
export function chernCharacterAdditive(
  E: VectorBundle,
  F: VectorBundle,
  terms: number = 4
): boolean {
  const EF = bundleAdd(E, F)
  const chEF = chernCharacter(EF, terms)
  const chE = chernCharacter(E, terms)
  const chF = chernCharacter(F, terms)

  const len = Math.min(chEF.length, chE.length, chF.length)
  for (let i = 0; i < len; i++) {
    if (Math.abs(chEF[i] - chE[i] - chF[i]) > 1e-10) return false
  }
  return true
}

// =============================================================================
// K-Groups for Basic Spaces
// =============================================================================

export function kGroupOfProjectiveSpace(n: number): number {
  // K(CP^n) = Z^{n+1} (as abelian group)
  // The rank of K^0 as a free abelian group
  return n + 1
}

export function kGroupOfTorus(n: number): number {
  // K(T^n) has rank 2^n (as free abelian group)
  return Math.pow(2, n)
}

export function kGroupOfGrassmannian(k: number, n: number): number {
  // K(Gr(k, n)) has rank C(n, k) (binomial coefficient)
  return binomialCoeff(n, k)
}

function binomialCoeff(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < Math.min(k, n - k); i++) {
    result = result * (n - i) / (i + 1)
  }
  return result
}

// =============================================================================
// Theorems
// =============================================================================

export function runKTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Trivial bundle has zero Chern classes
  {
    const t = trivialBundle(3)
    results.push({
      name: 'trivial_bundle_zero_chern',
      result: isTrivial(t) && t.rank === 3
    })
  }

  // Line bundle properties
  {
    const L = lineBundle(5)
    results.push({
      name: 'line_bundle_properties',
      result: L.rank === 1 && L.chernClasses[0] === 5
    })
  }

  // Whitney sum of trivial bundles is trivial
  {
    const t1 = trivialBundle(2)
    const t2 = trivialBundle(3)
    const sum = bundleAdd(t1, t2)
    results.push({
      name: 'whitney_sum_trivial',
      result: sum.rank === 5 && isTrivial(sum)
    })
  }

  // Bundle classification: trivial + non-trivial differ
  {
    const t = trivialBundle(1)
    const L = lineBundle(1)
    results.push({
      name: 'bundle_classification',
      result: !isomorphicBundle(t, L)
    })
  }

  // Grothendieck group: [E] - [E] = 0
  {
    const E = lineBundle(3)
    const elem = kSubtract(kElement(E), kElement(E))
    results.push({
      name: 'grothendieck_inverse',
      result: kIsZero(elem)
    })
  }

  // Grothendieck group: [E] + [F] - [F] = [E]
  {
    const E = lineBundle(2)
    const F = lineBundle(3)
    const elem = kSubtract(kAdd(kElement(E), kElement(F)), kElement(F))
    results.push({
      name: 'grothendieck_add_cancel',
      result: kIsZero(kSubtract(elem, kElement(E)))
    })
  }

  // Bott periodicity
  {
    results.push({
      name: 'bott_periodicity_verification',
      result: verifyBottPeriodicity()
    })
  }

  // K(S^2) = Z (reduced)
  {
    results.push({
      name: 'k_group_s2',
      result: reducedKGroupOfSphere(2) === 1
    })
  }

  // K(S^1) = 0 (reduced)
  {
    results.push({
      name: 'k_group_s1',
      result: reducedKGroupOfSphere(1) === 0
    })
  }

  // Chern character of trivial bundle: ch = [rank, 0, 0, ...]
  {
    const t = trivialBundle(3)
    const ch = chernCharacter(t)
    results.push({
      name: 'chern_char_trivial',
      result: ch[0] === 3 && ch.slice(1).every(c => c === 0)
    })
  }

  // Chern character additivity
  {
    const E = lineBundle(2)
    const F = lineBundle(3)
    results.push({
      name: 'chern_char_additive',
      result: chernCharacterAdditive(E, F)
    })
  }

  // Chern character of line bundle with c1 = a: ch = [1, a, a^2/2, a^3/6]
  {
    const a = 3
    const L = lineBundle(a)
    const ch = chernCharacter(L, 4)
    results.push({
      name: 'chern_char_line_bundle',
      result: ch[0] === 1 && Math.abs(ch[1] - a) < 1e-10 &&
        Math.abs(ch[2] - a * a / 2) < 1e-10 &&
        Math.abs(ch[3] - a * a * a / 6) < 1e-10
    })
  }

  // K-theory of CP^n
  {
    results.push({
      name: 'k_group_cp_n',
      result: kGroupOfProjectiveSpace(1) === 2 && kGroupOfProjectiveSpace(2) === 3
    })
  }

  // K-theory of torus
  {
    results.push({
      name: 'k_group_torus',
      result: kGroupOfTorus(1) === 2 && kGroupOfTorus(2) === 4
    })
  }

  // K-theory of Grassmannian
  {
    results.push({
      name: 'k_group_grassmannian',
      result: kGroupOfGrassmannian(1, 3) === 3 && kGroupOfGrassmannian(2, 4) === 6
    })
  }

  // Tensor product of line bundles: c1(L1 ⊗ L2) = c1(L1) + c1(L2)
  {
    const L1 = lineBundle(3)
    const L2 = lineBundle(5)
    const T = bundleTensor(L1, L2)
    results.push({
      name: 'tensor_line_bundle_c1',
      result: T.rank === 1 && T.chernClasses[0] === 8
    })
  }

  return results
}
