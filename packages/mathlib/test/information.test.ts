/**
 * Tests for Information Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createInformationEnv,
  shannonEntropy,
  binaryEntropy,
  klDivergence,
  mutualInformation,
  crossEntropy,
  jensenShannonDivergence,
  conditionalEntropy,
  runInformationTheorems
} from '../src/Information/Basic'

describe('Information Theory', () => {
  it('should create environment', () => {
    const env = createInformationEnv()
    expect(env.has('InformationMeasure')).toBe(true)
    expect(env.has('Entropy')).toBe(true)
  })

  it('should compute Shannon entropy', () => {
    // Fair coin: H = 1 bit
    expect(shannonEntropy([0.5, 0.5])).toBeCloseTo(1, 5)
    // Fair die: H = log2(6) ≈ 2.585
    expect(shannonEntropy([1/6, 1/6, 1/6, 1/6, 1/6, 1/6])).toBeCloseTo(Math.log2(6), 5)
    // Deterministic: H = 0
    expect(shannonEntropy([1])).toBeCloseTo(0, 5)
  })

  it('should compute binary entropy', () => {
    expect(binaryEntropy(0.5)).toBeCloseTo(1, 5)
    expect(binaryEntropy(0)).toBeCloseTo(0, 5)
    expect(binaryEntropy(1)).toBeCloseTo(0, 5)
  })

  it('should compute KL divergence', () => {
    // KL(P || P) = 0
    expect(klDivergence([0.5, 0.5], [0.5, 0.5])).toBeCloseTo(0, 5)
    // KL divergence should be non-negative
    expect(klDivergence([0.5, 0.5], [0.3, 0.7])).toBeGreaterThan(0)
  })

  it('should compute mutual information', () => {
    // Independent: MI = 0
    const joint = [[0.25, 0.25], [0.25, 0.25]]
    const px = [0.5, 0.5]
    const py = [0.5, 0.5]
    expect(mutualInformation(joint, px, py)).toBeCloseTo(0, 3)
  })

  it('should compute cross entropy', () => {
    expect(crossEntropy([0.5, 0.5], [0.5, 0.5])).toBeCloseTo(1, 5)
  })

  it('should compute JS divergence', () => {
    // JS(P || P) = 0
    expect(jensenShannonDivergence([0.5, 0.5], [0.5, 0.5])).toBeCloseTo(0, 5)
  })

  it('should compute conditional entropy', () => {
    // H(X|Y) = H(X,Y) - H(Y)
    const hxy = 2.0
    const hy = 1.0
    expect(conditionalEntropy(hxy, hy)).toBeCloseTo(1.0, 5)
  })

  it('should pass all information theorem tests', () => {
    const results = runInformationTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
