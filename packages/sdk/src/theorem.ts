/**
 * Theorem type - opaque wrapper around proved statements.
 *
 * The Theorem type is opaque - it can only be created by the kernel
 * through proper type checking. This ensures soundness of proofs.
 */

import { type Expr, type Environment, infer, check, TypeError } from '@dozo/core'

/**
 * A proved theorem.
 *
 * The constructor is private to ensure theorems can only be created
 * through the proper proof-checking machinery.
 */
export class Theorem {
  private constructor(
    /** The statement being proved (the type) */
    public readonly statement: Expr,
    /** The proof term */
    public readonly proof: Expr,
    /** The environment in which the theorem was proved */
    public readonly environment: Environment
  ) {}

  /**
   * Check a proof and create a theorem.
   * Returns null if the proof is invalid.
   */
  static check(
    statement: Expr,
    proof: Expr,
    env: Environment
  ): Theorem | TypeError {
    try {
      // Verify the proof has the stated type
      check(proof, statement, [], env)
      return new Theorem(statement, proof, env)
    } catch (e) {
      if (e instanceof TypeError) {
        return e
      }
      throw e
    }
  }

  /**
   * Create a theorem from a type-checked proof.
   * Use with caution - assumes proof is already validated.
   */
  static unsafe(statement: Expr, proof: Expr, env: Environment): Theorem {
    return new Theorem(statement, proof, env)
  }

  /**
   * Add this theorem to an environment as a definition.
   */
  addTo(env: Environment, name: string): void {
    env.define(name, this.statement, this.proof)
  }
}

/**
 * An axiom - an unproved statement that we assume.
 */
export class Axiom {
  private constructor(
    public readonly name: string,
    public readonly statement: Expr,
    public readonly environment: Environment
  ) {}

  /**
   * Create an axiom.
   */
  static declare(name: string, statement: Expr, env: Environment): Axiom {
    // Verify the statement is a valid type
    const typeOfStatement = infer(statement, [], env)
    // TODO: Check it's a sort

    env.axiom(name, statement)
    return new Axiom(name, statement, env)
  }

  /**
   * Get a reference to this axiom.
   */
  ref(): Expr {
    return { tag: 'const', name: this.name }
  }
}

/**
 * A definition - a named value with a type.
 */
export class Definition {
  private constructor(
    public readonly name: string,
    public readonly type: Expr,
    public readonly value: Expr,
    public readonly environment: Environment
  ) {}

  /**
   * Create and register a definition.
   */
  static define(
    name: string,
    type: Expr,
    value: Expr,
    env: Environment
  ): Definition | TypeError {
    try {
      // Check the value has the stated type
      check(value, type, [], env)
      env.define(name, type, value)
      return new Definition(name, type, value, env)
    } catch (e) {
      if (e instanceof TypeError) {
        return e
      }
      throw e
    }
  }

  /**
   * Get a reference to this definition.
   */
  ref(): Expr {
    return { tag: 'const', name: this.name }
  }
}
