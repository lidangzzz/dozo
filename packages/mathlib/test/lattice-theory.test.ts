/**
 * Tests for Lattice Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createLatticeTheoryEnv,
  isLattice,
  isDistributive,
  isModular,
  isComplemented,
  isBooleanAlgebra,
  complements,
  hasseDiagram,
  findMeet,
  findJoin,
  freeLattice,
  isLatticeHomomorphism,
  knasterTarski,
  greatestFixedPoint,
  galoisConnection,
  closureOperator,
  birkhoffTheorem,
  mobiusFunctionPoset,
  zetaPolynomial,
  downSets,
  booleanLattice,
  divisorLattice,
  diamondLattice,
  pentagonLattice,
  runLatticeTheoryTheorems,
} from '../src/Order/LatticeTheory'
import type { FinitePoset, LatticeOps } from '../src/Order/LatticeTheory'

describe('Lattice Theory', () => {
  it('should create environment with axioms', () => {
    const env = createLatticeTheoryEnv()
    expect(env.has('Lattice')).toBe(true)
    expect(env.has('DistributiveLattice')).toBe(true)
    expect(env.has('BooleanAlgebra')).toBe(true)
    expect(env.has('GaloisConnection')).toBe(true)
    expect(env.has('CompleteLattice')).toBe(true)
    expect(env.has('ClosureOperator')).toBe(true)
  })

  // ---- isLattice ----

  it('should verify boolean lattice on 2 elements is a lattice', () => {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    expect(isLattice(poset)).toBe(true)
  })

  it('should verify boolean lattice on 3 elements is a lattice', () => {
    const bl = booleanLattice(3)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    expect(isLattice(poset)).toBe(true)
  })

  it('should verify divisor lattice is a lattice', () => {
    const dl = divisorLattice(30)
    const poset: FinitePoset<number> = { elements: dl.elements, leq: dl.leq }
    expect(isLattice(poset)).toBe(true)
  })

  // ---- findMeet / findJoin ----

  it('should find meet and join correctly', () => {
    const bl = booleanLattice(2)
    const el = bl.elements
    const empty = el.find(e => e.length === 0)!
    const e0 = el.find(e => e.length === 1 && e[0] === 0)!
    const e1 = el.find(e => e.length === 1 && e[0] === 1)!
    const top = el.find(e => e.length === 2)!

    const m = findMeet(el, bl.leq, e0, e1)!
    const j = findJoin(el, bl.leq, e0, e1)!
    expect(bl.eq(m, empty)).toBe(true)
    expect(bl.eq(j, top)).toBe(true)
    expect(bl.eq(findMeet(el, bl.leq, empty, e0)!, empty)).toBe(true)
    expect(bl.eq(findJoin(el, bl.leq, e0, top)!, top)).toBe(true)
  })

  // ---- isDistributive ----

  it('should verify boolean lattice is distributive', () => {
    const bl = booleanLattice(3)
    expect(isDistributive(bl)).toBe(true)
  })

  it('should verify divisor lattice of squarefree number is distributive', () => {
    const dl = divisorLattice(30) // 30 = 2*3*5, squarefree
    expect(isDistributive(dl)).toBe(true)
  })

  it('should verify divisor lattice of 18 is distributive', () => {
    // 18 = 2 * 3^2: the divisor lattice with GCD/LCM as meet/join is always distributive
    const dl = divisorLattice(18)
    expect(isDistributive(dl)).toBe(true)
  })

  // ---- isModular ----

  it('should verify diamond M3 is modular', () => {
    const m3 = diamondLattice()
    expect(isModular(m3)).toBe(true)
  })

  it('should verify diamond M3 is NOT distributive', () => {
    const m3 = diamondLattice()
    expect(isDistributive(m3)).toBe(false)
  })

  it('should verify pentagon N5 is NOT modular', () => {
    const n5 = pentagonLattice()
    expect(isModular(n5)).toBe(false)
  })

  it('should verify divisor lattice of 18 is modular', () => {
    const dl = divisorLattice(18)
    expect(isModular(dl)).toBe(true)
  })

  // ---- isComplemented ----

  it('should verify boolean lattice is complemented', () => {
    const bl = booleanLattice(3)
    const top = bl.elements[bl.elements.length - 1]
    const bottom = bl.elements[0]
    expect(isComplemented(bl, top, bottom)).toBe(true)
  })

  it('should verify diamond M3 is complemented', () => {
    const m3 = diamondLattice()
    expect(isComplemented(m3, 'top', 'bot')).toBe(true)
  })

  it('should find unique complements in boolean algebra', () => {
    const bl = booleanLattice(3)
    const top = bl.elements[bl.elements.length - 1]
    const bottom = bl.elements[0]
    for (const e of bl.elements) {
      const comps = complements(bl, e, top, bottom)
      expect(comps.length).toBe(1)
    }
  })

  // ---- isBooleanAlgebra ----

  it('should verify boolean lattice is a boolean algebra', () => {
    const bl = booleanLattice(2)
    const top = bl.elements[bl.elements.length - 1]
    const bottom = bl.elements[0]
    expect(isBooleanAlgebra(bl, top, bottom)).toBe(true)
  })

  // ---- Hasse Diagram ----

  it('should construct Hasse diagram for boolean lattice on 2 elements', () => {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    const hd = hasseDiagram(poset)
    expect(hd.elements.length).toBe(4)
    const totalEdges = Array.from(hd.edges.values()).reduce((s, v) => s + v.length, 0)
    expect(totalEdges).toBe(4)
  })

  it('should construct Hasse diagram for chain', () => {
    const chainPoset: FinitePoset<number> = {
      elements: [1, 2, 3, 4, 5],
      leq: (a, b) => a <= b,
    }
    const hd = hasseDiagram(chainPoset)
    expect(hd.elements.length).toBe(5)
    const totalEdges = Array.from(hd.edges.values()).reduce((s, v) => s + v.length, 0)
    expect(totalEdges).toBe(4)
  })

  // ---- Free Lattice ----

  it('should construct free lattice on 2 generators', () => {
    const fl = freeLattice(2)
    expect(fl.elements.length).toBe(4)
    const poset: FinitePoset<string> = { elements: fl.elements, leq: fl.leq }
    expect(isLattice(poset)).toBe(true)
  })

  it('should verify free lattice on 2 generators is distributive', () => {
    const fl = freeLattice(2)
    expect(isDistributive(fl)).toBe(true)
  })

  // ---- Lattice Homomorphism ----

  it('should verify identity is a lattice homomorphism', () => {
    const bl = booleanLattice(2)
    expect(isLatticeHomomorphism(bl, bl, (x) => x)).toBe(true)
  })

  // ---- Knaster-Tarski ----

  it('should compute least fixed point via Knaster-Tarski', () => {
    const bl = booleanLattice(2)
    const bottom = bl.elements[0]
    const f = (s: number[]): number[] => {
      const result = [...s]
      if (!result.includes(0)) result.push(0)
      return result.sort((a, b) => a - b)
    }
    const lfp = knasterTarski(bl, f, bottom)
    expect(bl.eq(lfp, [0])).toBe(true)
  })

  it('should compute greatest fixed point', () => {
    const bl = booleanLattice(2)
    const top = bl.elements[bl.elements.length - 1]
    const gfp = greatestFixedPoint(bl, (x) => x, top)
    expect(bl.eq(gfp, top)).toBe(true)
  })

  // ---- Galois Connection ----

  it('should verify identity Galois connection', () => {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    expect(galoisConnection(poset, poset, (x) => x, (x) => x)).toBe(true)
  })

  // ---- Closure Operator ----

  it('should verify identity is a closure operator', () => {
    const poset: FinitePoset<number> = {
      elements: [1, 2, 3, 6],
      leq: (a, b) => a <= b,
    }
    expect(closureOperator(poset, (x) => x)).toBe(true)
  })

  // ---- Down-sets ----

  it('should compute down-sets of a chain', () => {
    const chainPoset: FinitePoset<number> = {
      elements: [1, 2, 3],
      leq: (a, b) => a <= b,
    }
    const ds = downSets(chainPoset)
    expect(ds.length).toBe(4)
  })

  it('should compute down-sets of antichain', () => {
    const antichain: FinitePoset<number> = {
      elements: [1, 2, 3],
      leq: (a, b) => a === b,
    }
    const ds = downSets(antichain)
    expect(ds.length).toBe(8)
  })

  // ---- Mobius Function ----

  it('should compute Mobius function for a chain', () => {
    const chainPoset: FinitePoset<number> = {
      elements: [1, 2, 3],
      leq: (a, b) => a <= b,
    }
    const mu = mobiusFunctionPoset(chainPoset)
    expect(mu[0][0]).toBe(1)
    expect(mu[0][1]).toBe(-1)
    expect(mu[0][2] === 0).toBe(true)
    expect(mu[1][2]).toBe(-1)
    expect(mu[2][2]).toBe(1)
  })

  it('should compute Mobius function for boolean lattice', () => {
    const bl = booleanLattice(3)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    const mu = mobiusFunctionPoset(poset)
    expect(mu[0][bl.elements.length - 1]).toBe(-1) // (-1)^3 = -1
  })

  // ---- Zeta Polynomial ----

  it('should compute zeta polynomial for a chain', () => {
    const chainPoset: FinitePoset<number> = {
      elements: [1, 2, 3],
      leq: (a, b) => a <= b,
    }
    expect(zetaPolynomial(chainPoset, 2)).toBe(6)
  })

  it('should compute zeta polynomial for antichain', () => {
    const antichain: FinitePoset<number> = {
      elements: [1, 2, 3],
      leq: (a, b) => a === b,
    }
    expect(zetaPolynomial(antichain, 2)).toBe(3)
  })

  // ---- Birkhoff's Theorem ----

  it('should verify Birkhoff theorem for boolean lattice on 2 elements', () => {
    const bl = booleanLattice(2)
    const result = birkhoffTheorem(bl)
    expect(result.isomorphic).toBe(true)
    expect(result.joinIrreducibles.length).toBe(2)
  })

  it('should verify Birkhoff theorem for divisor lattice of 6', () => {
    const dl = divisorLattice(6) // {1,2,3,6}, distributive
    const result = birkhoffTheorem(dl)
    expect(result.isomorphic).toBe(true)
  })

  // ---- Concrete Lattices ----

  it('should create correct boolean lattice on 3 elements', () => {
    const bl = booleanLattice(3)
    expect(bl.elements.length).toBe(8)
  })

  it('should create correct divisor lattice', () => {
    const dl = divisorLattice(12)
    expect(dl.elements).toEqual([1, 2, 3, 4, 6, 12])
  })

  // ---- Run all theorems ----

  it('should pass all lattice theory theorem tests', () => {
    const results = runLatticeTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) {
      console.log('Failed theorems:', failed.map(f => f.name))
    }
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
