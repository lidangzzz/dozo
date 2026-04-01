/**
 * Tests for Modular Forms
 */

import { describe, it, expect } from 'vitest'
import {
  createModularFormsEnv,
  sigma,
  eisensteinE2,
  eisensteinE4,
  eisensteinE6,
  modularDiscriminant,
  dedekindEta,
  theta3,
  theta2,
  dimModularForms,
  dimCuspForms,
  ramanujanTau,
  heckeOperator,
  runModularFormsTheorems,
} from '../src/NumberTheory/ModularForms'

describe('Modular Forms', () => {
  it('should create environment', () => {
    const env = createModularFormsEnv()
    expect(env.has('ModularForm')).toBe(true)
    expect(env.has('EisensteinSeries')).toBe(true)
    expect(env.has('DedekindEta')).toBe(true)
  })

  it('should compute sigma_1 correctly', () => {
    expect(sigma(1, 1)).toBe(1)
    expect(sigma(6, 1)).toBe(12)
    expect(sigma(12, 1)).toBe(28)
  })

  it('should compute sigma_3 correctly', () => {
    expect(sigma(4, 3)).toBe(73)
  })

  it('should compute E4 at q approaching 0', () => {
    const tau = { re: 0, im: 100 }
    const E4 = eisensteinE4(tau, 20)
    expect(Math.abs(E4.re - 1)).toBeLessThan(1e-6)
    expect(Math.abs(E4.im)).toBeLessThan(1e-6)
  })

  it('should compute E6 at q approaching 0', () => {
    const tau = { re: 0, im: 100 }
    const E6 = eisensteinE6(tau, 20)
    expect(Math.abs(E6.re - 1)).toBeLessThan(1e-6)
    expect(Math.abs(E6.im)).toBeLessThan(1e-6)
  })

  it('should compute E2 at q approaching 0', () => {
    const tau = { re: 0, im: 100 }
    const E2 = eisensteinE2(tau, 20)
    expect(Math.abs(E2.re - 1)).toBeLessThan(1e-6)
    expect(Math.abs(E2.im)).toBeLessThan(1e-6)
  })

  it('should compute Delta vanishing at cusp', () => {
    const tau = { re: 0, im: 100 }
    const delta = modularDiscriminant(tau, 20)
    expect(Math.abs(delta.re)).toBeLessThan(1e-4)
    expect(Math.abs(delta.im)).toBeLessThan(1e-4)
  })

  it('should compute Ramanujan tau values', () => {
    expect(ramanujanTau(1)).toBe(1)
    expect(ramanujanTau(2)).toBe(-24)
    expect(ramanujanTau(3)).toBe(252)
    expect(ramanujanTau(4)).toBe(-1472)
    expect(ramanujanTau(5)).toBe(4830)
    expect(ramanujanTau(6)).toBe(-6048)
    expect(ramanujanTau(7)).toBe(-16744)
  })

  it('should compute Dedekind eta', () => {
    const tau = { re: 0, im: 2 }
    const eta = dedekindEta(tau, 30)
    const magnitude = Math.sqrt(eta.re * eta.re + eta.im * eta.im)
    expect(magnitude).toBeGreaterThan(0)
  })

  it('should compute theta_3 at origin', () => {
    const z = { re: 0, im: 0 }
    const tau = { re: 0, im: 10 }
    const val = theta3(z, tau, 20)
    expect(Math.abs(val.re - 1)).toBeLessThan(1e-6)
    expect(Math.abs(val.im)).toBeLessThan(1e-6)
  })

  it('should compute theta_2 at origin', () => {
    const z = { re: 0, im: 0 }
    const tau = { re: 0, im: 10 }
    const val = theta2(z, tau, 20)
    expect(Math.abs(val.re)).toBeLessThan(1e-2)
    expect(Math.abs(val.im)).toBeLessThan(1e-2)
  })

  it('should compute modular form space dimensions', () => {
    expect(dimModularForms(0)).toBe(1)
    expect(dimModularForms(2)).toBe(0)
    expect(dimModularForms(4)).toBe(1)
    expect(dimModularForms(6)).toBe(1)
    expect(dimModularForms(8)).toBe(1)
    expect(dimModularForms(10)).toBe(1)
    expect(dimModularForms(12)).toBe(2)
    expect(dimModularForms(14)).toBe(1)
    expect(dimModularForms(24)).toBe(3)
    expect(dimModularForms(1)).toBe(0)
    expect(dimModularForms(-1)).toBe(0)
  })

  it('should compute cusp form space dimensions', () => {
    expect(dimCuspForms(0)).toBe(0)
    expect(dimCuspForms(4)).toBe(0)
    expect(dimCuspForms(12)).toBe(1)
    expect(dimCuspForms(16)).toBe(1)
    expect(dimCuspForms(24)).toBe(2)
  })

  it('should apply Hecke operator T_2 correctly', () => {
    const e4Coeffs = [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400]
    const T2 = heckeOperator(e4Coeffs, 2, 4)
    expect(T2[0]).toBe(9)
    expect(T2[1]).toBe(2160)
    expect(T2[2]).toBe(17520 + 1920)
  })

  it('should pass all theorem tests', () => {
    const results = runModularFormsTheorems()
    expect(results.length).toBeGreaterThanOrEqual(8)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) console.log('Failed:', failed.map(r => r.name))
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
