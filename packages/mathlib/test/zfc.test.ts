/**
 * Tests for ZFC Set Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createZFCEnv,
  hfSet,
  emptySet,
  hfEqual,
  hfMember,
  hfSubset,
  hfUnion,
  hfPair,
  hfPowerSet,
  verifyExtensionality,
  verifyPairing,
  verifyUnion,
  verifyPowerSet,
  verifyFoundation,
  ordinalAdd,
  ordinalMul,
  ordinalExp,
  verifyOrdinalAddAssociative,
  verifyOrdinalAddIdentity,
  verifyOrdinalMulAssociative,
  verifyOrdinalMulIdentity,
  verifyOrdinalLeftDistributive,
  hfCardinality,
  cardinalAdd,
  cardinalMul,
  cardinalExp,
  verifyCantorsTheorem,
  verifyCardinalAddCommutative,
  verifyCardinalMulCommutative,
  transfiniteInduction,
  cumulativeHierarchy,
  cumulativeHierarchySize,
  verifyCumulativeHierarchySize,
  verifyTransitivity,
  verifyCumulativeHierarchySuccessor,
  verifyConsistencyImplication,
  verifyConsistencyPartialOrder,
  ZFCWithoutInfinity,
  ZFC,
  ZFCPlusInaccessible,
  ZFCPlusMahlo,
  runZFCTheorems,
} from '../src/SetTheory/ZFC'

describe('ZFC Set Theory', () => {
  it('should create environment', () => {
    const env = createZFCEnv()
    expect(env.has('ZFC')).toBe(true)
    expect(env.has('Ordinal')).toBe(true)
    expect(env.has('Cardinal')).toBe(true)
    expect(env.has('V_alpha')).toBe(true)
  })

  // HF Set operations
  it('should handle empty set', () => {
    expect(hfEqual(emptySet, emptySet)).toBe(true)
    expect(emptySet.elements.length).toBe(0)
  })

  it('should build and compare HF sets', () => {
    const a = hfSet(emptySet) // {∅}
    const b = hfSet(emptySet, hfSet(emptySet)) // {∅, {∅}}
    expect(hfEqual(a, a)).toBe(true)
    expect(hfEqual(a, b)).toBe(false)
    expect(hfMember(emptySet, a)).toBe(true)
    expect(hfMember(a, b)).toBe(true)
    expect(hfMember(b, a)).toBe(false)
  })

  it('should handle subset correctly', () => {
    const a = hfSet(emptySet) // {∅}
    const b = hfSet(emptySet, hfSet(emptySet)) // {∅, {∅}}
    expect(hfSubset(emptySet, a)).toBe(true)
    expect(hfSubset(a, b)).toBe(true)
    expect(hfSubset(b, a)).toBe(false)
  })

  it('should compute union', () => {
    const a = hfSet(emptySet) // {∅}
    const b = hfSet(hfSet(emptySet)) // {{∅}}
    const ab = hfSet(a, b) // {{∅}, {{∅}}}
    // Union: take all elements of each element of ab
    // elements of {∅} = [∅], elements of {{∅}} = [{∅}]
    // result = ∅ ∪ {∅} = {∅, {∅}}
    const u = hfUnion(ab)
    expect(hfCardinality(u)).toBe(2)
    expect(hfMember(emptySet, u)).toBe(true)
    expect(hfMember(hfSet(emptySet), u)).toBe(true)
  })

  it('should compute pair', () => {
    const pair = hfPair(emptySet, hfSet(emptySet))
    expect(hfCardinality(pair)).toBe(2)
    expect(hfMember(emptySet, pair)).toBe(true)
    expect(hfMember(hfSet(emptySet), pair)).toBe(true)
  })

  it('should compute power set', () => {
    const a = hfSet(emptySet) // {∅}
    const ps = hfPowerSet(a) // P({∅}) = {∅, {∅}}
    expect(hfCardinality(ps)).toBe(2)
  })

  // ZFC Axioms
  it('should verify extensionality', () => {
    const a = hfSet(emptySet)
    expect(verifyExtensionality(a, a)).toBe(true)
    expect(verifyExtensionality(emptySet, emptySet)).toBe(true)
  })

  it('should verify pairing', () => {
    expect(verifyPairing(emptySet, hfSet(emptySet))).toBe(true)
  })

  it('should verify union', () => {
    const a = hfSet(emptySet)
    const b = hfSet(emptySet, hfSet(emptySet))
    expect(verifyUnion(hfSet(a, b))).toBe(true)
  })

  it('should verify power set', () => {
    const a = hfSet(emptySet)
    expect(verifyPowerSet(a)).toBe(true)
  })

  it('should verify foundation', () => {
    expect(verifyFoundation(hfSet(emptySet, hfSet(emptySet)))).toBe(true)
    expect(verifyFoundation(emptySet)).toBe(true)
  })

  // Ordinal arithmetic
  it('should compute ordinal addition', () => {
    expect(ordinalAdd(3, 5)).toBe(8)
  })

  it('should compute ordinal multiplication', () => {
    expect(ordinalMul(3, 5)).toBe(15)
  })

  it('should compute ordinal exponentiation', () => {
    expect(ordinalExp(2, 3)).toBe(8)
  })

  it('should verify ordinal addition properties', () => {
    expect(verifyOrdinalAddAssociative(3, 5, 7)).toBe(true)
    expect(verifyOrdinalAddIdentity(5)).toBe(true)
  })

  it('should verify ordinal multiplication properties', () => {
    expect(verifyOrdinalMulAssociative(3, 5, 7)).toBe(true)
    expect(verifyOrdinalMulIdentity(5)).toBe(true)
    expect(verifyOrdinalLeftDistributive(3, 5, 7)).toBe(true)
  })

  // Cardinal arithmetic
  it('should compute cardinal arithmetic', () => {
    expect(cardinalAdd(3, 5)).toBe(8)
    expect(cardinalMul(3, 5)).toBe(15)
    expect(cardinalExp(2, 3)).toBe(8)
  })

  it('should verify cardinal commutativity', () => {
    expect(verifyCardinalAddCommutative(5, 7)).toBe(true)
    expect(verifyCardinalMulCommutative(5, 7)).toBe(true)
  })

  it('should verify Cantor\'s theorem', () => {
    expect(verifyCantorsTheorem(0)).toBe(true)
    expect(verifyCantorsTheorem(1)).toBe(true)
    expect(verifyCantorsTheorem(5)).toBe(true)
    expect(verifyCantorsTheorem(10)).toBe(true)
  })

  // Transfinite induction
  it('should verify transfinite induction', () => {
    // Test: all n <= 10 satisfy n >= 0
    expect(transfiniteInduction(10, (n) => n >= 0)).toBe(true)
    // Test: sum formula
    expect(transfiniteInduction(10, (n) => {
      let sum = 0
      for (let i = 0; i <= n; i++) sum += i
      return sum === n * (n + 1) / 2
    })).toBe(true)
  })

  // Cumulative hierarchy
  it('should compute cumulative hierarchy sizes', () => {
    expect(cumulativeHierarchySize(0)).toBe(0)
    expect(cumulativeHierarchySize(1)).toBe(1) // P(∅) = {∅}
    expect(cumulativeHierarchySize(2)).toBe(2) // P({∅}) = {∅, {∅}}
    expect(cumulativeHierarchySize(3)).toBe(4)
    expect(cumulativeHierarchySize(4)).toBe(16)
  })

  it('should verify cumulative hierarchy', () => {
    expect(verifyCumulativeHierarchySize(0)).toBe(true)
    expect(verifyCumulativeHierarchySize(1)).toBe(true)
    expect(verifyCumulativeHierarchySize(2)).toBe(true)
    expect(verifyCumulativeHierarchySize(3)).toBe(true)
  })

  it('should verify cumulative hierarchy transitivity', () => {
    expect(verifyTransitivity(0)).toBe(true)
    expect(verifyTransitivity(1)).toBe(true)
    expect(verifyTransitivity(2)).toBe(true)
  })

  it('should verify cumulative hierarchy successor', () => {
    expect(verifyCumulativeHierarchySuccessor(0)).toBe(true)
    expect(verifyCumulativeHierarchySuccessor(1)).toBe(true)
  })

  // Consistency strength
  it('should verify consistency implications', () => {
    expect(verifyConsistencyImplication(ZFCPlusInaccessible, ZFC)).toBe(true)
    expect(verifyConsistencyImplication(ZFC, ZFCWithoutInfinity)).toBe(true)
    expect(verifyConsistencyImplication(ZFC, ZFCPlusInaccessible)).toBe(false)
  })

  it('should verify consistency partial order', () => {
    expect(verifyConsistencyPartialOrder([
      ZFCWithoutInfinity, ZFC, ZFCPlusInaccessible, ZFCPlusMahlo,
    ])).toBe(true)
  })

  it('should pass all ZFC theorem tests', () => {
    const results = runZFCTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem ${r.name} failed`).toBe(true)
    })
  })
})
