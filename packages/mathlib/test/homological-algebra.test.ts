/**
 * Tests for Homological Algebra (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createHomologicalAlgebraEnv,
  createChainComplex,
  verifyChainCondition,
  homologyGroup,
  allBettiNumbers,
  isExact,
  isExactEverywhere,
  shortExactSequence,
  eulerCharacteristic,
  eulerCharacteristicFromBetti,
  verifySnakeLemma,
  verifyMayerVietoris,
  circleChainComplex,
  pointChainComplex,
  contractibleChainComplex,
  torusChainComplex,
  sphere2ChainComplex,
  runHomologicalAlgebraTheorems
} from '../src/Algebra/HomologicalAlgebra'

describe('Homological Algebra', () => {
  it('should create environment', () => {
    const env = createHomologicalAlgebraEnv()
    expect(env.has('ChainComplex')).toBe(true)
    expect(env.has('ExactSequence')).toBe(true)
    expect(env.has('HomologyGroup')).toBe(true)
  })

  it('should verify chain condition on circle', () => {
    const circle = circleChainComplex()
    expect(verifyChainCondition(circle)).toBe(true)
  })

  it('should verify chain condition on contractible space', () => {
    const contractible = contractibleChainComplex()
    expect(verifyChainCondition(contractible)).toBe(true)
  })

  it('should verify chain condition on torus', () => {
    const torus = torusChainComplex()
    expect(verifyChainCondition(torus)).toBe(true)
  })

  it('should verify chain condition on S^2', () => {
    const s2 = sphere2ChainComplex()
    expect(verifyChainCondition(s2)).toBe(true)
  })

  it('should reject non-chain complex', () => {
    // Create a complex where d_0 ∘ d_1 != 0
    const badComplex = createChainComplex(
      [1, 1, 1],
      [[], [[1]], [[1]]]  // d_0: C_0->0, d_1=[[1]], d_2=[[1]], so d_1∘d_2 = [[1]] ≠ 0
    )
    expect(verifyChainCondition(badComplex)).toBe(false)
  })

  it('should compute circle homology (S^1)', () => {
    const circle = circleChainComplex()
    expect(homologyGroup(circle, 0)).toBe(1)
    expect(homologyGroup(circle, 1)).toBe(1)
  })

  it('should compute point homology', () => {
    const point = pointChainComplex()
    expect(homologyGroup(point, 0)).toBe(1)
  })

  it('should compute contractible space homology', () => {
    const contractible = contractibleChainComplex()
    expect(homologyGroup(contractible, 0)).toBe(1)
    expect(homologyGroup(contractible, 1)).toBe(0)
    expect(homologyGroup(contractible, 2)).toBe(0)
  })

  it('should compute torus homology (T^2)', () => {
    const torus = torusChainComplex()
    expect(homologyGroup(torus, 0)).toBe(1)
    expect(homologyGroup(torus, 1)).toBe(2)
    expect(homologyGroup(torus, 2)).toBe(1)
  })

  it('should compute S^2 homology', () => {
    const s2 = sphere2ChainComplex()
    expect(homologyGroup(s2, 0)).toBe(1)
    expect(homologyGroup(s2, 1)).toBe(0)
    expect(homologyGroup(s2, 2)).toBe(1)
  })

  it('should compute all Betti numbers', () => {
    const torus = torusChainComplex()
    const betti = allBettiNumbers(torus)
    expect(betti).toEqual([1, 2, 1])

    const s2 = sphere2ChainComplex()
    const s2Betti = allBettiNumbers(s2)
    expect(s2Betti).toEqual([1, 0, 1])

    const circle = circleChainComplex()
    const circleBetti = allBettiNumbers(circle)
    expect(circleBetti).toEqual([1, 1])
  })

  it('should detect exactness at specific positions', () => {
    const circle = circleChainComplex()
    // Circle is not exact at position 0 or 1 (both have non-trivial homology)
    expect(isExact(circle, 0)).toBe(false)
    expect(isExact(circle, 1)).toBe(false)

    const contractible = contractibleChainComplex()
    // Contractible: exact at position 1 (H_1 = 0)
    expect(isExact(contractible, 1)).toBe(true)
    // But not at position 0 (H_0 = Z)
    expect(isExact(contractible, 0)).toBe(false)
  })

  it('should verify short exact sequence 0 -> Z -> Z^2 -> Z -> 0', () => {
    const f = [[1], [0]]
    const g = [[0, 1]]
    expect(shortExactSequence(f, g)).toBe(true)
  })

  it('should verify short exact sequence 0 -> Z^2 -> Z^3 -> Z -> 0', () => {
    const f = [[1, 0], [0, 1], [0, 0]]
    const g = [[0, 0, 1]]
    expect(shortExactSequence(f, g)).toBe(true)
  })

  it('should reject non-short-exact sequence', () => {
    // Not exact: f is not injective
    const f = [[0], [0]]
    const g = [[1, 1]]
    expect(shortExactSequence(f, g)).toBe(false)
  })

  it('should reject sequence where composition is not zero', () => {
    // g ∘ f != 0
    const f = [[1], [0]]
    const g = [[1, 0]]
    expect(shortExactSequence(f, g)).toBe(false)
  })

  it('should compute Euler characteristic of circle', () => {
    const circle = circleChainComplex()
    // chi(S^1) = 1 - 1 = 0
    expect(eulerCharacteristic(circle)).toBe(0)
  })

  it('should compute Euler characteristic of point', () => {
    const point = pointChainComplex()
    // chi(point) = 1
    expect(eulerCharacteristic(point)).toBe(1)
  })

  it('should compute Euler characteristic of torus', () => {
    const torus = torusChainComplex()
    // chi(T^2) = 1 - 2 + 1 = 0
    expect(eulerCharacteristic(torus)).toBe(0)
  })

  it('should compute Euler characteristic of S^2', () => {
    const s2 = sphere2ChainComplex()
    // chi(S^2) = 1 - 0 + 1 = 2 (groups [1, 0, 1])
    const chi = eulerCharacteristic(s2)
    expect(chi).toBe(2)
    // Also matches Betti numbers: [1, 0, 1] => 1 - 0 + 1 = 2
    const betti = allBettiNumbers(s2)
    expect(eulerCharacteristicFromBetti(betti)).toBe(2)
  })

  it('should compute Euler characteristic from Betti numbers', () => {
    expect(eulerCharacteristicFromBetti([1, 1])).toBe(0)     // S^1
    expect(eulerCharacteristicFromBetti([1, 2, 1])).toBe(0)  // T^2
    expect(eulerCharacteristicFromBetti([1, 0, 1])).toBe(2)  // S^2
  })

  it('should verify Euler characteristic equals alternating Betti sum for circle', () => {
    const circle = circleChainComplex()
    const circleBetti = allBettiNumbers(circle)
    expect(eulerCharacteristic(circle)).toBe(eulerCharacteristicFromBetti(circleBetti))
  })

  it('should verify Euler characteristic equals alternating Betti sum for torus', () => {
    const torus = torusChainComplex()
    const torusBetti = allBettiNumbers(torus)
    expect(eulerCharacteristic(torus)).toBe(eulerCharacteristicFromBetti(torusBetti))
  })

  it('should verify Snake Lemma with identity vertical maps', () => {
    const f1 = [[1], [0]]
    const g1 = [[0, 1]]
    const f2 = [[1], [0]]
    const g2 = [[0, 1]]
    const alpha = [[1]]
    const beta = [[1, 0], [0, 1]]
    const gamma = [[1]]
    expect(verifySnakeLemma(f1, g1, f2, g2, alpha, beta, gamma)).toBe(true)
  })

  it('should reject Snake Lemma with non-commutative diagram', () => {
    const f1 = [[1], [0]]
    const g1 = [[0, 1]]
    const f2 = [[1], [0]]
    const g2 = [[0, 1]]
    // Non-identity alpha makes the left square non-commutative
    const alpha = [[2]]
    const beta = [[1, 0], [0, 1]]
    const gamma = [[1]]
    expect(verifySnakeLemma(f1, g1, f2, g2, alpha, beta, gamma)).toBe(false)
  })

  it('should verify Mayer-Vietoris for S^2', () => {
    // S^2 = D^2 ∪ D^2, intersection = S^1
    // betti(D^2) = [1], betti(S^1) = [1, 1], betti(S^2) = [1, 0, 1]
    expect(verifyMayerVietoris([1, 1], [1], [1], [1, 0, 1])).toBe(true)
  })

  it('should verify Mayer-Vietoris for S^1', () => {
    // S^1 = arc ∪ arc, intersection = two points
    // betti(arc) = [1], betti(two points) = [2], betti(S^1) = [1, 1]
    expect(verifyMayerVietoris([2], [1], [1], [1, 1])).toBe(true)
  })

  it('should reject invalid Mayer-Vietoris decomposition', () => {
    // Wrong Betti numbers: alternating sum = 1 - 1 - 1 + (1 - 1 + 1) = 0
    // Hmm, this actually sums to 0. Let me pick values that don't.
    // [1] - [1] - [1] + [1, 1, 1]: n=0: 1-1-1+1=0, n=1: 0-0-0+1=1, n=2: 0-0-0+1=1
    // total = 0 + 1 + 1 = 2, not 0 (using even signs for n=1)
    // Actually: n=0: (+1)(1-1-1+1)=0, n=1: (-1)(0-0-0+1)=-1, n=2: (+1)(0-0-0+1)=1
    // total = 0 - 1 + 1 = 0... still 0
    // Try: [1], [2], [2], [1, 1, 1]
    // n=0: 1-2-2+1=-2, n=1: -1*(0-0-0+1)=-1, n=2: 1*(0-0-0+1)=1 => -2-1+1=-2
    expect(verifyMayerVietoris([1], [2], [2], [1, 1, 1])).toBe(false)
  })

  it('should handle boundary cases for homology', () => {
    const circle = circleChainComplex()
    expect(homologyGroup(circle, -1)).toBe(0)
    expect(homologyGroup(circle, 100)).toBe(0)
  })

  it('should detect non-exact complex', () => {
    const circle = circleChainComplex()
    expect(isExactEverywhere(circle)).toBe(false)
  })

  it('should pass all homological algebra theorem tests', () => {
    const results = runHomologicalAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
