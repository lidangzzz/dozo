/**
 * Tests for Module Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createModuleEnv,
  intModuleType,
  modModule,
  realVectorSpace,
  moduleAddZero,
  moduleAddComm,
  moduleAddAssoc,
  moduleNegAdd,
  moduleSmulZero,
  moduleSmulOne,
  moduleSmulAdd,
  moduleAddSmul,
  moduleMulSmul,
  linearlyIndependent,
  basisDimension,
  runModuleTheorems
} from '../src/Algebra/Module'

describe('Module Theory', () => {
  it('should create environment', () => {
    const env = createModuleEnv()
    expect(env.has('Module')).toBe(true)
    expect(env.has('VectorSpace')).toBe(true)
  })

  it('should perform integer module operations', () => {
    expect(intModuleType.add(3, 4)).toBe(7)
    expect(intModuleType.neg(5)).toBe(-5)
    expect(intModuleType.smul(3, 5)).toBe(15)
  })

  it('should perform modular module operations', () => {
    const m5 = modModule(5)
    expect(m5.add(3, 4)).toBe(2)
    expect(m5.smul(3, 4)).toBe(2)
    expect(m5.neg(3)).toBe(2)
  })

  it('should perform vector space operations', () => {
    const v1 = [1, 2]
    const v2 = [3, 4]

    const sum = realVectorSpace.add(v1, v2)
    expect(sum).toEqual([4, 6])

    const neg = realVectorSpace.neg(v1)
    expect(neg).toEqual([-1, -2])

    const scaled = realVectorSpace.smul(3, v1)
    expect(scaled).toEqual([3, 6])
  })

  it('should satisfy integer module laws', () => {
    expect(moduleAddZero(intModuleType, 5)).toBe(true)
    expect(moduleAddComm(intModuleType, 3, 7)).toBe(true)
    expect(moduleAddAssoc(intModuleType, 2, 3, 4)).toBe(true)
    expect(moduleNegAdd(intModuleType, 5)).toBe(true)
    expect(moduleSmulZero(intModuleType, 5)).toBe(true)
    expect(moduleSmulOne(intModuleType, 5)).toBe(true)
  })

  it('should satisfy module scalar laws', () => {
    expect(moduleSmulAdd(intModuleType, 2, 3, 4)).toBe(true)
    expect(moduleAddSmul(intModuleType, 2, 3, 5)).toBe(true)
    expect(moduleMulSmul(intModuleType, 2, 3, 5)).toBe(true)
  })

  it('should satisfy vector space laws', () => {
    const v1 = [1, 0]
    const v2 = [0, 1]
    const v3 = [1, 1]

    expect(moduleAddAssoc(realVectorSpace, v1, v2, v3)).toBe(true)
    expect(moduleSmulOne(realVectorSpace, v1)).toBe(true)
    expect(moduleSmulAdd(realVectorSpace, 2, v1, v2)).toBe(true)
  })

  it('should detect linear independence', () => {
    const v1 = [1, 0]
    const v2 = [0, 1]
    const v3 = [2, 0] // dependent on v1

    expect(linearlyIndependent(realVectorSpace, [v1, v2])).toBe(true)
    expect(linearlyIndependent(realVectorSpace, [[0, 0]])).toBe(false)
  })

  it('should compute basis dimension', () => {
    const v1 = [1, 0]
    const v2 = [0, 1]
    expect(basisDimension(realVectorSpace, [v1, v2])).toBe(2)
  })

  it('should pass all module theorem tests', () => {
    const results = runModuleTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
