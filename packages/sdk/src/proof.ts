/**
 * Proof builder API for constructing proofs programmatically.
 *
 * Provides a fluent interface for building proof terms.
 */

import {
  type Expr,
  eLam,
  eApp,
  ePi,
  eVar,
  eConst,
  eSort,
  eLet,
  lvlZero,
  lvlSucc,
  type Level,
} from '@dozo/core'
import { Theorem } from './theorem.js'
import type { Environment } from '@dozo/core'

/**
 * Proof builder for constructing proof terms.
 */
export class ProofBuilder {
  private expr: Expr

  private constructor(expr: Expr) {
    this.expr = expr
  }

  /**
   * Start with a variable.
   */
  static var(idx: number): ProofBuilder {
    return new ProofBuilder(eVar(idx))
  }

  /**
   * Start with a constant (reference to definition/axiom).
   */
  static const(name: string): ProofBuilder {
    return new ProofBuilder(eConst(name))
  }

  /**
   * Start with a lambda.
   */
  static lam(dom: Expr, body: ProofBuilder): ProofBuilder {
    return new ProofBuilder(eLam(dom, body.build()))
  }

  /**
   * Start with an application.
   */
  static app(fn: ProofBuilder, arg: ProofBuilder): ProofBuilder {
    return new ProofBuilder(eApp(fn.build(), arg.build()))
  }

  /**
   * Apply this proof builder to an argument.
   */
  apply(arg: ProofBuilder): ProofBuilder {
    return new ProofBuilder(eApp(this.expr, arg.build()))
  }

  /**
   * Apply this proof builder to multiple arguments.
   */
  applyAll(args: ProofBuilder[]): ProofBuilder {
    let result: ProofBuilder = this
    for (const arg of args) {
      result = new ProofBuilder(eApp(result.build(), arg.build()))
    }
    return result
  }

  /**
   * Build the final expression.
   */
  build(): Expr {
    return this.expr
  }

  /**
   * Finalize as a theorem.
   */
  asTheorem(statement: Expr, env: Environment): Theorem | Error {
    return Theorem.check(statement, this.expr, env)
  }
}

/**
 * Type builder for constructing types.
 */
export class TypeBuilder {
  private expr: Expr

  private constructor(expr: Expr) {
    this.expr = expr
  }

  /**
   * Prop (Sort 0).
   */
  static prop(): TypeBuilder {
    return new TypeBuilder(eSort(lvlZero))
  }

  /**
   * Type (Sort 1).
   */
  static type(): TypeBuilder {
    return new TypeBuilder(eSort(lvlSucc(lvlZero)))
  }

  /**
   * Sort at a given level.
   */
  static sort(level: Level): TypeBuilder {
    return new TypeBuilder(eSort(level))
  }

  /**
   * Pi type (dependent function type).
   */
  static pi(dom: TypeBuilder, body: TypeBuilder): TypeBuilder {
    return new TypeBuilder(ePi(dom.build(), body.build()))
  }

  /**
   * Non-dependent arrow.
   */
  static arrow(dom: TypeBuilder, cod: TypeBuilder): TypeBuilder {
    // (x : A) -> B where B doesn't depend on x
    return new TypeBuilder(ePi(dom.build(), cod.build()))
  }

  /**
   * Build the final expression.
   */
  build(): Expr {
    return this.expr
  }
}

/**
 * Common proof terms.
 */
export const Proofs = {
  /** Reflexivity proof for equality */
  rfl: ProofBuilder.const('rfl'),

  /** True introduction */
  trivial: ProofBuilder.const('trivial'),
}

/**
 * Common types.
 */
export const Types = {
  /** The type of propositions */
  Prop: TypeBuilder.prop(),

  /** The type of small types */
  Type: TypeBuilder.type(),

  /** Empty type (false) */
  Empty: ProofBuilder.const('Empty').build(),

  /** Unit type (true) */
  Unit: ProofBuilder.const('Unit').build(),
}
