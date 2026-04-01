/**
 * Tests for Category Theory - Monads (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMonadEnv,
  maybeMonad,
  listMonad,
  eitherMonad,
  identityMonad,
  stateMonad,
  readerMonad,
  monadRightIdentity,
  monadAssociativity,
  kleisliCompose,
  functorIdentity,
  functorComposition,
  arrayFunctor,
  maybeFunctor,
  runMonadTheorems
} from '../src/Category/Monad'

describe('Category Theory - Monads', () => {
  it('should create environment', () => {
    const env = createMonadEnv()
    expect(env.has('Monad')).toBe(true)
    expect(env.has('Functor')).toBe(true)
  })

  it('should implement Maybe monad', () => {
    const just = maybeMonad.pure(5)
    expect(just).toBe(5)

    const result = maybeMonad.bind(5, (x: unknown) => (x as number) * 2)
    expect(result).toBe(10)

    const nothing = maybeMonad.bind(null, (x: unknown) => (x as number) * 2)
    expect(nothing).toBeNull()
  })

  it('should implement List monad', () => {
    const single = listMonad.pure(5)
    expect(single).toEqual([5])

    const result = listMonad.bind([1, 2, 3], (x: unknown) => [(x as number) * 2])
    expect(result).toEqual([2, 4, 6])

    const result2 = listMonad.bind([1, 2], (x: unknown) => [(x as number), (x as number) * 10])
    expect(result2).toEqual([1, 10, 2, 20])
  })

  it('should implement Either monad', () => {
    const right = eitherMonad.pure(5)
    expect(right).toEqual({ type: 'right', value: 5 })

    const result = eitherMonad.bind(
      { type: 'right', value: 5 } as any,
      (x: unknown) => ({ type: 'right', value: (x as number) * 2 })
    )
    expect(result).toEqual({ type: 'right', value: 10 })

    const left = eitherMonad.bind(
      { type: 'left', value: 'error' } as any,
      (x: unknown) => ({ type: 'right', value: x })
    )
    expect(left).toEqual({ type: 'left', value: 'error' })
  })

  it('should implement Identity monad', () => {
    const val = identityMonad.pure(5)
    expect(val).toBe(5)

    const result = identityMonad.bind(5, (x: unknown) => (x as number) * 2)
    expect(result).toBe(10)
  })

  it('should implement State monad', () => {
    const sm = stateMonad<number>()
    const get = sm.pure(42)
    const result = get(0)
    expect(result).toEqual([42, 0])
  })

  it('should implement Reader monad', () => {
    const rm = readerMonad<number>()
    const ask = rm.pure('hello')
    expect(ask(42)).toBe('hello')
  })

  it('should satisfy Maybe monad right identity', () => {
    expect(monadRightIdentity(maybeMonad, maybeMonad.pure(5))).toBe(true)
  })

  it('should satisfy List monad right identity', () => {
    expect(monadRightIdentity(listMonad, listMonad.pure(5))).toBe(true)
  })

  it('should satisfy Maybe monad associativity', () => {
    expect(
      monadAssociativity(
        maybeMonad,
        maybeMonad.pure(5),
        (x: unknown) => maybeMonad.pure((x as number) * 2),
        (x: unknown) => maybeMonad.pure((x as number) + 1)
      )
    ).toBe(true)
  })

  it('should satisfy Array functor identity', () => {
    expect(functorIdentity(arrayFunctor, [1, 2, 3])).toBe(true)
  })

  it('should satisfy Array functor composition', () => {
    expect(
      functorComposition(
        arrayFunctor,
        [1, 2, 3],
        (x: unknown) => (x as number) * 2,
        (x: unknown) => (x as number) + 1
      )
    ).toBe(true)
  })

  it('should compose Kleisli arrows', () => {
    const f = (x: unknown) => listMonad.pure((x as number) + 1)
    const g = (x: unknown) => listMonad.pure((x as number) * 2)
    const composed = kleisliCompose(listMonad, f, g)
    expect(composed(5)).toEqual([12]) // (5+1)*2 = 12
  })

  it('should pass all monad theorem tests', () => {
    const results = runMonadTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
