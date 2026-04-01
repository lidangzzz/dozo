/**
 * Category Theory: Monads, Adjunctions
 * Inspired by mathlib4's CategoryTheory.Monad.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createMonadEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Monad', eSort(lvlSucc(lvlZero)))
  env.axiom('Functor', eSort(lvlSucc(lvlZero)))
  return env
}

// Monad type (simplified - using any to avoid complex generic issues)
export interface MonadDef<M> {
  pure: <T>(a: T) => M
  bind: <T, U>(ma: M, f: (a: T) => M) => M
}

// Maybe monad
export const maybeMonad: MonadDef<unknown> = {
  pure: <T>(a: T): T | null => a,
  bind: <T, U>(ma: unknown, f: (a: T) => unknown): unknown => {
    const val = ma as T | null
    return val === null ? null : f(val)
  }
}

// List monad
export const listMonad: MonadDef<unknown[]> = {
  pure: <T>(a: T): T[] => [a],
  bind: <T, U>(ma: unknown[], f: (a: T) => unknown[]): unknown[] =>
    (ma as T[]).flatMap(f as (a: T) => unknown[])
}

// Promise monad (simplified)
export const promiseMonad: MonadDef<Promise<unknown>> = {
  pure: <T>(a: T): Promise<T> => Promise.resolve(a),
  bind: <T, U>(ma: Promise<unknown>, f: (a: T) => Promise<unknown>): Promise<unknown> =>
    ma.then(f as (a: unknown) => Promise<unknown>)
}

// State monad type
export type State<S, A> = (s: S) => [A, S]

export function stateMonad<S>(): MonadDef<State<S, unknown>> {
  return {
    pure: <T>(a: T): State<S, T> => (s: S) => [a, s],
    bind: <T, U>(ma: State<S, unknown>, f: (a: T) => State<S, unknown>): State<S, unknown> =>
      (s: S) => {
        const [a, s2] = (ma as State<S, T>)(s)
        return (f(a) as State<S, unknown>)(s2)
      }
  }
}

// Writer monad type
export type Writer<W, A> = [A, W]

export function writerMonad<W>(identity: W, combine: (a: W, b: W) => W) {
  return {
    pure: <T>(a: T): Writer<W, T> => [a, identity],
    bind: <T, U>(ma: Writer<W, T>, f: (a: T) => Writer<W, U>): Writer<W, U> => {
      const [result, w1] = ma
      const [final, w2] = f(result)
      return [final, combine(w1, w2)]
    }
  }
}

// Reader monad type
export type Reader<R, A> = (r: R) => A

export function readerMonad<R>(): MonadDef<Reader<R, unknown>> {
  return {
    pure: <T>(a: T): Reader<R, T> => () => a,
    bind: <T, U>(ma: Reader<R, unknown>, f: (a: T) => Reader<R, unknown>): Reader<R, unknown> =>
      (r: R) => (f((ma as Reader<R, T>)(r)) as Reader<R, unknown>)(r)
  }
}

// Either monad type
export type Either<L, R> = { type: 'left'; value: L } | { type: 'right'; value: R }

export const eitherMonad: MonadDef<Either<unknown, unknown>> = {
  pure: <T>(a: T): Either<never, T> => ({ type: 'right', value: a }),
  bind: <T, U>(ma: Either<unknown, unknown>, f: (a: T) => Either<unknown, unknown>): Either<unknown, unknown> =>
    ma.type === 'left' ? ma : f(ma.value as T)
}

// Identity monad
export const identityMonad: MonadDef<unknown> = {
  pure: <T>(a: T): T => a,
  bind: <T, U>(ma: unknown, f: (a: T) => unknown): unknown => f(ma as T)
}

// Monad laws
export function monadLeftIdentity<M>(
  monad: MonadDef<M>,
  pureVal: unknown,
  f: (a: unknown) => M
): boolean {
  const lhs = monad.bind(monad.pure(pureVal), f)
  const rhs = f(pureVal)
  return JSON.stringify(lhs) === JSON.stringify(rhs)
}

export function monadRightIdentity<M>(
  monad: MonadDef<M>,
  m: M
): boolean {
  const lhs = monad.bind(m, monad.pure)
  const rhs = m
  return JSON.stringify(lhs) === JSON.stringify(rhs)
}

export function monadAssociativity<M>(
  monad: MonadDef<M>,
  m: M,
  f: (a: unknown) => M,
  g: (b: unknown) => M
): boolean {
  const lhs = monad.bind(monad.bind(m, f), g)
  const rhs = monad.bind(m, (x: unknown) => monad.bind(f(x), g))
  return JSON.stringify(lhs) === JSON.stringify(rhs)
}

// Kleisli composition
export function kleisliCompose<M>(
  monad: MonadDef<M>,
  f: (a: unknown) => M,
  g: (b: unknown) => M
): (a: unknown) => M {
  return (a: unknown) => monad.bind(f(a), g)
}

// Functor type
export interface FunctorDef<F> {
  fmap: <T, U>(f: (a: T) => U, fa: F) => F
}

// Array functor
export const arrayFunctor: FunctorDef<any> = {
  fmap: (f: any, fa: any): any => fa.map(f)
}

// Maybe functor
export const maybeFunctor: FunctorDef<any> = {
  fmap: (f: any, fa: any): any => fa === null ? null : f(fa)
}

// Functor laws
export function functorIdentity<F>(
  functor: FunctorDef<F>,
  fa: F
): boolean {
  const lhs = functor.fmap((x: unknown) => x, fa)
  return JSON.stringify(lhs) === JSON.stringify(fa)
}

export function functorComposition<F>(
  functor: FunctorDef<F>,
  fa: F,
  f: (a: unknown) => unknown,
  g: (b: unknown) => unknown
): boolean {
  const lhs = functor.fmap((x: unknown) => g(f(x)), fa)
  const rhs = functor.fmap(g, functor.fmap(f, fa))
  return JSON.stringify(lhs) === JSON.stringify(rhs)
}

// Natural transformation
export type NaturalTransformation<F, G> = <A>(fa: F) => G

// Theorems
export function runMonadTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Maybe monad laws
  results.push({
    name: 'maybe_right_id',
    result: monadRightIdentity(maybeMonad, maybeMonad.pure(5))
  })
  results.push({
    name: 'maybe_assoc',
    result: monadAssociativity(
      maybeMonad,
      maybeMonad.pure(5),
      (x: unknown) => maybeMonad.pure((x as number) * 2),
      (x: unknown) => maybeMonad.pure((x as number) + 1)
    )
  })

  // List monad laws
  results.push({
    name: 'list_right_id',
    result: monadRightIdentity(listMonad, listMonad.pure(5))
  })

  // Array functor laws
  results.push({
    name: 'array_functor_id',
    result: functorIdentity(arrayFunctor, [1, 2, 3])
  })
  results.push({
    name: 'array_functor_comp',
    result: functorComposition(
      arrayFunctor,
      [1, 2, 3],
      (x: unknown) => (x as number) * 2,
      (x: unknown) => (x as number) + 1
    )
  })

  // Maybe functor laws
  results.push({
    name: 'maybe_functor_id',
    result: functorIdentity(maybeFunctor, 5)
  })

  // Either monad
  results.push({
    name: 'either_right',
    result: eitherMonad.bind({ type: 'right', value: 5 }, (x: unknown) => ({ type: 'right', value: (x as number) * 2 } as Either<unknown, unknown>)).type === 'right'
  })

  results.push({
    name: 'either_left',
    result: eitherMonad.bind({ type: 'left', value: 'error' }, (x: unknown) => ({ type: 'right', value: x } as Either<unknown, unknown>)).type === 'left'
  })

  return results
}
