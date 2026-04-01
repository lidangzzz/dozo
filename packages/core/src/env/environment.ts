/**
 * Global environment for definitions, axioms, and theorems.
 *
 * The environment stores global constants that can be referenced
 * by name. Each entry has a type and optionally a value (definition).
 */

import type { Expr } from '../syntax/expr.js'

/**
 * A global entry in the environment.
 */
export interface GlobalEntry {
  readonly name: string
  readonly type: Expr
  readonly value?: Expr
  readonly isAxiom: boolean
}

/**
 * Environment is a map from names to entries.
 */
export class Environment {
  private entries: Map<string, GlobalEntry> = new Map()

  /**
   * Add a definition to the environment.
   */
  define(name: string, type: Expr, value: Expr): this {
    this.entries.set(name, {
      name,
      type,
      value,
      isAxiom: false,
    })
    return this
  }

  /**
   * Add an axiom (declaration without proof) to the environment.
   */
  axiom(name: string, type: Expr): this {
    this.entries.set(name, {
      name,
      type,
      isAxiom: true,
    })
    return this
  }

  /**
   * Get a definition from the environment.
   */
  getDefinition(name: string): GlobalEntry | undefined {
    return this.entries.get(name)
  }

  /**
   * Check if a name is defined.
   */
  has(name: string): boolean {
    return this.entries.has(name)
  }

  /**
   * Get all entries.
   */
  getAll(): GlobalEntry[] {
    return Array.from(this.entries.values())
  }

  /**
   * Get all names.
   */
  names(): string[] {
    return Array.from(this.entries.keys())
  }

  /**
   * Create a copy of this environment.
   */
  clone(): Environment {
    const env = new Environment()
    for (const [name, entry] of this.entries) {
      env.entries.set(name, { ...entry })
    }
    return env
  }

  /**
   * Merge another environment into this one.
   * Entries in the other environment take precedence.
   */
  merge(other: Environment): this {
    for (const [name, entry] of other.entries) {
      this.entries.set(name, { ...entry })
    }
    return this
  }

  /**
   * Create an empty environment.
   */
  static empty(): Environment {
    return new Environment()
  }

  /**
   * Create an environment from entries.
   */
  static from(entries: GlobalEntry[]): Environment {
    const env = new Environment()
    for (const entry of entries) {
      env.entries.set(entry.name, entry)
    }
    return env
  }
}

/**
 * Create a new empty environment.
 */
export function emptyEnv(): Environment {
  return Environment.empty()
}
