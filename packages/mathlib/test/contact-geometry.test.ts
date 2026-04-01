/**
 * Tests for Contact Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createContactGeometryEnv,
  standardContactForm,
  evaluateContactForm,
  standardContactStructure,
  reebVectorField,
  verifyReebField,
  verifyDarbouxForm,
  isLegendrian,
  legendrianExample,
  runContactGeometryTheorems
} from '../src/Geometry/ContactGeometry'

describe('Contact Geometry', () => {
  it('should create environment', () => {
    const env = createContactGeometryEnv()
    expect(env.has('ContactManifold')).toBe(true)
    expect(env.has('ContactStructure')).toBe(true)
    expect(env.has('ReebVectorField')).toBe(true)
  })

  describe('Contact Forms', () => {
    it('should create standard contact form on R^5 (n=2)', () => {
      const form = standardContactForm(2)
      expect(form.dimension).toBe(5)
    })

    it('should evaluate contact form on vertical vector', () => {
      const form = standardContactForm(1)
      const x = [0, 0, 0] // x, y, z
      const v = [0, 0, 1] // ∂/∂z
      expect(evaluateContactForm(form, x, v)).toBe(1)
    })

    it('should evaluate contact form on horizontal vector', () => {
      const form = standardContactForm(1)
      const x = [0, 2, 0] // x=0, y=2, z=0
      const v = [1, 0, 0] // ∂/∂x
      // α(∂/∂x) = v_z - y * v_x = 0 - 2 * 1 = -2
      expect(evaluateContactForm(form, x, v)).toBe(-2)
    })
  })

  describe('Contact Structure', () => {
    it('should create standard contact structure', () => {
      const structure = standardContactStructure(2)
      expect(structure.dimension).toBe(5)
    })

    it('should identify vectors in contact structure', () => {
      const structure = standardContactStructure(2)
      const x = [0, 0, 0, 0, 0]
      // At origin, ∂/∂x_i are in contact structure
      const v = [1, 0, 0, 0, 0]
      expect(structure.inContact(x, v)).toBe(true)
    })
  })

  describe('Reeb Vector Field', () => {
    it('should compute Reeb vector field', () => {
      const form = standardContactForm(2)
      const R = reebVectorField(form, [0, 0, 0, 0, 0])
      expect(R[4]).toBe(1) // Vertical direction
      expect(R.slice(0, 4).every(v => v === 0)).toBe(true)
    })

    it('should verify Reeb field properties', () => {
      const form = standardContactForm(2)
      expect(verifyReebField(form, [1, 2, 3, 4, 5])).toBe(true)
    })
  })

  describe('Darboux Theorem', () => {
    it('should verify Darboux form', () => {
      expect(verifyDarbouxForm(2)).toBe(true)
    })
  })

  describe('Legendrian Submanifolds', () => {
    it('should have valid Legendrian example', () => {
      const structure = standardContactStructure(2)
      const legend = legendrianExample(2)
      const testParams = [[0, 0], [1, 0], [0, 1]]
      expect(isLegendrian(structure, legend.param, legend.dParam, testParams)).toBe(true)
    })
  })

  it('should pass all contact geometry theorem tests', () => {
    const results = runContactGeometryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
