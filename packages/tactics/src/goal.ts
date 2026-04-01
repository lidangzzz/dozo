/**
 * Goal management for tactic proofs.
 *
 * A goal represents a sub-problem to solve. Tactics transform goals
 * into new goals (or solve them completely).
 */

import { type Expr, type Context, emptyContext, extend } from '@dozo/core'

/**
 * A goal is a type to construct in a given context.
 */
export interface Goal {
  /** Unique identifier for the goal */
  readonly id: number
  /** The local context */
  readonly context: Context
  /** The type to construct (the "target") */
  readonly target: Expr
  /** Optional name for the goal */
  readonly name?: string | undefined
}

/**
 * Goal ID counter.
 */
let goalIdCounter = 0

/**
 * Create a fresh goal.
 */
export function goal(context: Context, target: Expr, name?: string): Goal {
  return {
    id: goalIdCounter++,
    context,
    target,
    name,
  }
}

/**
 * Create a goal in the empty context.
 */
export function goalEmpty(target: Expr, name?: string): Goal {
  return goal(emptyContext(), target, name)
}

/**
 * Extend a goal's context with a hypothesis.
 */
export function extendGoal(g: Goal, name: string, type: Expr): Goal {
  return goal(extend(g.context, name, type), g.target, g.name)
}

/**
 * Check if two goals are structurally equal.
 */
export function goalEq(g1: Goal, g2: Goal): boolean {
  return g1.id === g2.id
}

/**
 * Goal state - tracks all goals in a proof.
 */
export class GoalState {
  private goals: Goal[] = []
  private solved: Set<number> = new Set()

  /**
   * Add a goal to the state.
   */
  add(g: Goal): void {
    if (!this.solved.has(g.id)) {
      this.goals.push(g)
    }
  }

  /**
   * Add multiple goals.
   */
  addAll(goals: Goal[]): void {
    goals.forEach((g) => this.add(g))
  }

  /**
   * Mark a goal as solved.
   */
  solve(id: number): void {
    this.solved.add(id)
    this.goals = this.goals.filter((g) => g.id !== id)
  }

  /**
   * Get the current unsolved goals.
   */
  unsolved(): Goal[] {
    return this.goals.filter((g) => !this.solved.has(g.id))
  }

  /**
   * Check if all goals are solved.
   */
  isComplete(): boolean {
    return this.unsolved().length === 0
  }

  /**
   * Get the first unsolved goal (the "focused" goal).
   */
  focused(): Goal | undefined {
    return this.unsolved()[0]
  }

  /**
   * Replace a goal with new subgoals.
   */
  replace(id: number, newGoals: Goal[]): void {
    this.solve(id)
    this.addAll(newGoals)
  }

  /**
   * Create a copy of this state.
   */
  clone(): GoalState {
    const state = new GoalState()
    state.goals = [...this.goals]
    state.solved = new Set(this.solved)
    return state
  }
}
