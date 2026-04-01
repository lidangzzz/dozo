/**
 * Tests for Differential Topology (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDifferentialTopologyEnv,
  degreeOfMap,
  indexAt,
  isTransverseAt,
  findCriticalPoints,
  isMorseFunction,
  classifyCriticalPoint,
  eulerCharacteristicFromMorse,
  runDifferentialTopologyTheorems
} from '../src/Topology/DifferentialTopology'

describe('Differential Topology', () => {
  it('should create environment', () => {
    const env = createDifferentialTopologyEnv()
    expect(env.has('Manifold')).toBe(true)
    expect(env.has('VectorField')).toBe(true)
    expect(env.has('MorseFunction')).toBe(true)
  })

  describe('Degree of Map', () => {
    it('should compute degree 1 for identity map', () => {
      const f = (x: number, y: number): [number, number] => [x, y]
      expect(degreeOfMap(f, 0, 0)).toBe(1)
    })

    it('should compute degree -1 for reflection', () => {
      const f = (x: number, y: number): [number, number] => [-x, y]
      expect(degreeOfMap(f, 1, 1)).toBe(-1)
    })

    it('should return 0 for degenerate Jacobian', () => {
      const f = (_x: number, _y: number): [number, number] => [0, 0]
      expect(degreeOfMap(f, 0, 0)).toBe(0)
    })
  })

  describe('Vector Field Index', () => {
    it('should compute index +1 for radial field at origin', () => {
      const V = (x: number, y: number): [number, number] => [x, y]
      expect(indexAt(V, 0, 0)).toBe(1)
    })

    it('should compute index -1 for saddle field at origin', () => {
      const V = (x: number, y: number): [number, number] => [x, -y]
      expect(indexAt(V, 0, 0)).toBe(-1)
    })
  })

  describe('Transversality', () => {
    it('should be transverse at non-critical point', () => {
      const f = (x: number, y: number) => x * x + y * y
      expect(isTransverseAt(f, 1, 1)).toBe(true)
    })

    it('should not be transverse at critical point', () => {
      const f = (x: number, y: number) => x * x + y * y
      expect(isTransverseAt(f, 0, 0)).toBe(false)
    })
  })

  describe('Critical Points', () => {
    it('should find critical point at origin for x^2 + y^2', () => {
      const f = (x: number, y: number) => x * x + y * y
      const criticals = findCriticalPoints(f, -2, 2, -2, 2)
      const hasOrigin = criticals.some(p => Math.abs(p.x) < 0.2 && Math.abs(p.y) < 0.2)
      expect(hasOrigin).toBe(true)
    })
  })

  describe('Morse Functions', () => {
    it('should identify x^2 + y^2 as Morse function', () => {
      const f = (x: number, y: number) => x * x + y * y
      expect(isMorseFunction(f)).toBe(true)
    })

    it('should classify origin of x^2 + y^2 as minimum', () => {
      const f = (x: number, y: number) => x * x + y * y
      expect(classifyCriticalPoint(f, 0, 0)).toBe('minimum')
    })

    it('should classify origin of -x^2 - y^2 as maximum', () => {
      const f = (x: number, y: number) => -x * x - y * y
      expect(classifyCriticalPoint(f, 0, 0)).toBe('maximum')
    })

    it('should classify origin of x^2 - y^2 as saddle', () => {
      const f = (x: number, y: number) => x * x - y * y
      expect(classifyCriticalPoint(f, 0, 0)).toBe('saddle')
    })
  })

  describe('Euler Characteristic', () => {
    it('should compute Euler characteristic from Morse data', () => {
      const f = (x: number, y: number) => x * x + y * y
      const chi = eulerCharacteristicFromMorse(f)
      expect(typeof chi).toBe('number')
      expect(isNaN(chi)).toBe(false)
    })
  })

  it('should pass all differential topology theorem tests', () => {
    const results = runDifferentialTopologyTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
