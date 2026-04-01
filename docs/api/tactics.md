# Tactics API Reference

The `@dozo/tactics` package provides the tactic engine for interactive proving.

## Installation

```bash
pnpm add @dozo/tactics
```

## Goals

```typescript
import { goal, goalEmpty, Goal, GoalState } from '@dozo/tactics'

// Create a goal in empty context
const g = goalEmpty(targetType)

// Create a goal with context
const g = goal(context, target, optionalName)
```

## Goal State

```typescript
import { GoalState } from '@dozo/tactics'

const state = new GoalState()

// Add goals
state.add(g1)
state.add(g2)

// Get unsolved goals
const unsolved = state.unsolved()

// Check if complete
if (state.isComplete()) {
  console.log('All goals solved!')
}

// Get focused (first) goal
const focused = state.focused()
```

## Built-in Tactics

### intro

Introduce a hypothesis from a Pi type.

```typescript
import { intro, introNamed, intros } from '@dozo/tactics'

// Basic intro (uses default name)
const result = intro(goal, env, metas)

// Named intro
const result = introNamed('x')(goal, env, metas)

// Multiple intros
const result = intros(['x', 'y', 'z'])(goal, env, metas)
```

### apply

Apply a hypothesis or lemma to the goal.

```typescript
import { apply, applyHyp } from '@dozo/tactics'

// Apply an expression
const result = apply(expr)(goal, env, metas)

// Apply a named hypothesis
const result = applyHyp('h')(goal, env, metas)
```

### exact

Provide an exact proof term.

```typescript
import { exact, exactHyp } from '@dozo/tactics'

// Provide exact term
const result = exact(expr)(goal, env, metas)

// Use exact hypothesis
const result = exactHyp('h')(goal, env, metas)
```

### rfl

Prove reflexivity (equality with same lhs and rhs).

```typescript
import { rfl } from '@dozo/tactics'

const result = rfl(goal, env, metas)
```

## Combining Tactics

```typescript
import { seq, orElse } from '@dozo/tactics'

// Sequence: t1 then t2
const combined = seq(intro, exact(eVar(0)))

// Alternative: try t1, fall back to t2
const combined = orElse(rfl, exact(eConst('trivial')))
```

## Tactic Types

```typescript
import type { Tactic, TacticResult } from '@dozo/tactics'

// Tactic function type
type Tactic = (
  goal: Goal,
  env: Environment,
  metas: MetavarContext
) => TacticResult

// Result type
interface TacticResult {
  success: boolean
  goals: Goal[]
  error?: string
}
```

## Custom Tactics

Create your own tactics:

```typescript
import { Tactic, tacticSuccess, tacticFailure } from '@dozo/tactics'
import { whnf, isPi } from '@dozo/core'

const myTactic: Tactic = (goal, env, metas) => {
  const target = whnf(goal.target, env)

  if (isPi(target)) {
    // Apply intro twice
    const result1 = intro(goal, env, metas)
    if (!result1.success) return result1

    const newGoals: Goal[] = []
    for (const g of result1.goals) {
      const result2 = intro(g, env, metas)
      newGoals.push(...(result2.success ? result2.goals : [g]))
    }

    return tacticSuccess(newGoals)
  }

  return tacticFailure('Target is not a Pi type')
}
```
