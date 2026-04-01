/**
 * Tests for Computational Domain Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDomainTheoryComputationalEnv,
  intervalLattice,
  signLattice,
  Interval,
  Sign,
  GaloisConnection,
  createSignGaloisConnection,
  verifyGaloisConnection,
  intervalWidening,
  verifyWidening,
  verifyWideningTermination,
  intervalNarrowing,
  verifyNarrowing,
  kleeneFixpoint,
  kleeneWithWidening,
  verifyFixpoint,
  createUpperPowerdomain,
  createLowerPowerdomain,
  verifyPowerdomainJoin,
  intervalAdd,
  intervalMul,
  signAdd,
  signMul,
  verifyLatticeProperties,
  runDomainTheoryComputationalTheorems
} from '../src/Order/DomainTheoryComputational'

describe('Computational Domain Theory', () => {
  it('should create environment', () => {
    const env = createDomainTheoryComputationalEnv()
    expect(env.has('AbstractDomain')).toBe(true)
    expect(env.has('GaloisConnection')).toBe(true)
    expect(env.has('WideningOperator')).toBe(true)
    expect(env.has('Powerdomain')).toBe(true)
  })

  // Interval lattice tests
  it('should compute interval join', () => {
    const a: Interval = { lo: 1, hi: 5 }
    const b: Interval = { lo: 3, hi: 7 }
    const joined = intervalLattice.join(a, b)
    expect(joined.lo).toBe(1)
    expect(joined.hi).toBe(7)
  })

  it('should compute interval meet', () => {
    const a: Interval = { lo: 1, hi: 5 }
    const b: Interval = { lo: 3, hi: 7 }
    const met = intervalLattice.meet(a, b)
    expect(met?.lo).toBe(3)
    expect(met?.hi).toBe(5)
  })

  it('should handle empty interval meet', () => {
    const a: Interval = { lo: 1, hi: 2 }
    const b: Interval = { lo: 3, hi: 4 }
    const met = intervalLattice.meet(a, b)
    expect(met).toBeNull()
  })

  it('should compare intervals', () => {
    const a: Interval = { lo: 2, hi: 5 }
    const b: Interval = { lo: 1, hi: 6 }
    expect(intervalLattice.leq(a, b)).toBe(true)
    expect(intervalLattice.leq(b, a)).toBe(false)
  })

  // Sign lattice tests
  it('should compute sign join', () => {
    expect(signLattice.join('neg', 'pos')).toBe('top')
    expect(signLattice.join('neg', 'neg')).toBe('neg')
    expect(signLattice.join('bottom', 'neg')).toBe('neg')
  })

  it('should compute sign meet', () => {
    expect(signLattice.meet('neg', 'pos')).toBe('bottom')
    expect(signLattice.meet('neg', 'neg')).toBe('neg')
    expect(signLattice.meet('neg', 'zero')).toBe('bottom')
  })

  // Galois connection tests
  it('should verify sign Galois connection', () => {
    const gc = createSignGaloisConnection()
    const intervals: (Interval | null)[] = [
      null,
      { lo: -5, hi: -1 },
      { lo: 0, hi: 0 },
      { lo: 1, hi: 10 },
      { lo: -3, hi: 7 },
    ]
    const signs: Sign[] = ['bottom', 'neg', 'zero', 'pos', 'top']
    expect(verifyGaloisConnection(gc, intervals, signs)).toBe(true)
  })

  it('should abstract intervals to signs correctly', () => {
    const gc = createSignGaloisConnection()
    expect(gc.alpha({ lo: -5, hi: -1 })).toBe('neg')
    expect(gc.alpha({ lo: 0, hi: 0 })).toBe('zero')
    expect(gc.alpha({ lo: 1, hi: 10 })).toBe('pos')
    expect(gc.alpha({ lo: -1, hi: 1 })).toBe('top')
  })

  it('should concretize signs to intervals correctly', () => {
    const gc = createSignGaloisConnection()
    expect(gc.gamma('neg')).toEqual({ lo: -Infinity, hi: -1 })
    expect(gc.gamma('zero')).toEqual({ lo: 0, hi: 0 })
    expect(gc.gamma('pos')).toEqual({ lo: 1, hi: Infinity })
  })

  // Widening tests
  it('should widen intervals correctly', () => {
    const old: Interval = { lo: 0, hi: 10 }
    const new_: Interval = { lo: -1, hi: 11 }
    const widened = intervalWidening(old, new_)
    expect(widened?.lo).toBe(-Infinity)
    expect(widened?.hi).toBe(Infinity)
  })

  it('should verify widening is upper bound', () => {
    expect(verifyWidening({ lo: 0, hi: 10 }, { lo: -1, hi: 11 })).toBe(true)
    expect(verifyWidening({ lo: 0, hi: 10 }, { lo: 0, hi: 10 })).toBe(true)
  })

  it('should verify widening terminates', () => {
    const result = verifyWideningTermination([
      { lo: 0, hi: 1 },
      { lo: 0, hi: 2 },
      { lo: 0, hi: 3 },
    ])
    expect(result.stabilizes).toBe(true)
  })

  // Narrowing tests
  it('should narrow intervals correctly', () => {
    const old: Interval = { lo: -Infinity, hi: Infinity }
    const new_: Interval = { lo: 0, hi: 10 }
    const narrowed = intervalNarrowing(old, new_)
    // Narrowing keeps infinity bounds from old
    expect(narrowed?.lo).toBe(-Infinity)
    expect(narrowed?.hi).toBe(Infinity)
  })

  it('should verify narrowing', () => {
    expect(verifyNarrowing({ lo: -Infinity, hi: Infinity }, { lo: 0, hi: 10 })).toBe(true)
  })

  // Fixpoint tests
  it('should find Kleene fixpoint', () => {
    const f = (x: Interval | null): Interval | null => {
      return intervalLattice.join(x, { lo: 0, hi: 5 })
    }
    const { fixpoint, converged } = kleeneFixpoint(intervalLattice, f, 100)
    expect(converged).toBe(true)
    expect(intervalLattice.eq(fixpoint, { lo: 0, hi: 5 })).toBe(true)
  })

  it('should find fixpoint with widening', () => {
    let n = 0
    const f = (x: Interval | null): Interval | null => {
      n++
      return intervalLattice.join(x, { lo: 0, hi: n })
    }
    const { converged } = kleeneWithWidening(f, 50)
    expect(converged).toBe(true)
  })

  // Transfer function tests
  it('should compute interval addition', () => {
    const a: Interval = { lo: 1, hi: 3 }
    const b: Interval = { lo: 2, hi: 4 }
    const result = intervalAdd(a, b)!
    expect(result.lo).toBe(3)
    expect(result.hi).toBe(7)
  })

  it('should compute interval multiplication', () => {
    const a: Interval = { lo: -2, hi: 3 }
    const b: Interval = { lo: 1, hi: 4 }
    const result = intervalMul(a, b)!
    // Products: -2*1=-2, -2*4=-8, 3*1=3, 3*4=12
    // Min: -8, Max: 12
    expect(result.lo).toBe(-8)
    expect(result.hi).toBe(12)
  })

  it('should compute sign multiplication', () => {
    expect(signMul('pos', 'pos')).toBe('pos')
    expect(signMul('neg', 'neg')).toBe('pos')
    expect(signMul('pos', 'neg')).toBe('neg')
    expect(signMul('pos', 'zero')).toBe('zero')
    expect(signMul('bottom', 'pos')).toBe('bottom')
  })

  // Powerdomain tests
  it('should create upper powerdomain', () => {
    const pd = createUpperPowerdomain<number>((a, b) => a <= b)
    const s1 = new Set([1, 2])
    const s2 = new Set([2, 3])
    const joined = pd.join(s1, s2)
    expect(joined.has(1)).toBe(true)
    expect(joined.has(2)).toBe(true)
    expect(joined.has(3)).toBe(true)
  })

  it('should verify powerdomain join', () => {
    const pd = createUpperPowerdomain<number>((a, b) => a <= b)
    expect(verifyPowerdomainJoin(pd)).toBe(true)
  })

  // Lattice properties
  it('should verify interval lattice properties', () => {
    const intervals: (Interval | null)[] = [
      null,
      { lo: 1, hi: 5 },
      { lo: 2, hi: 4 },
      { lo: 0, hi: 10 },
    ]
    expect(verifyLatticeProperties(intervalLattice, intervals)).toBe(true)
  })

  it('should verify sign lattice properties', () => {
    const signs: Sign[] = ['bottom', 'neg', 'zero', 'pos', 'top']
    expect(verifyLatticeProperties(signLattice, signs)).toBe(true)
  })

  it('should pass all computational domain theory theorem tests', () => {
    const results = runDomainTheoryComputationalTheorems()
    expect(results.length).toBeGreaterThan(0)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) console.log('Failed theorems:', failed.map(r => r.name))
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
