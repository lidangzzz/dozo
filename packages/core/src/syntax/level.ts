/**
 * Universe levels for the type hierarchy.
 *
 * In dependent type theory, we have a hierarchy of universes:
 * - Sort 0 = Prop (propositions)
 * - Sort 1 = Type 0 (small types)
 * - Sort 2 = Type 1 (large types)
 * - etc.
 *
 * Levels support operations like succ, max, and can be polymorphic.
 */

export interface LevelZero {
  readonly tag: 'zero'
}

export interface LevelSucc {
  readonly tag: 'succ'
  readonly pred: Level
}

export interface LevelMax {
  readonly tag: 'max'
  readonly left: Level
  readonly right: Level
}

export interface LevelParam {
  readonly tag: 'param'
  readonly name: string
}

export type Level = LevelZero | LevelSucc | LevelMax | LevelParam

// Constructors
export const lvlZero: Level = { tag: 'zero' }

export function lvlSucc(pred: Level): Level {
  return { tag: 'succ', pred }
}

export function lvlMax(left: Level, right: Level): Level {
  return { tag: 'max', left, right }
}

export function lvlParam(name: string): Level {
  return { tag: 'param', name }
}

// Utility functions
export function isLevelZero(l: Level): l is LevelZero {
  return l.tag === 'zero'
}

export function isLevelSucc(l: Level): l is LevelSucc {
  return l.tag === 'succ'
}

export function isLevelMax(l: Level): l is LevelMax {
  return l.tag === 'max'
}

export function isLevelParam(l: Level): l is LevelParam {
  return l.tag === 'param'
}

/**
 * Compare two levels for equality.
 */
export function levelEq(l1: Level, l2: Level): boolean {
  if (l1.tag !== l2.tag) return false

  switch (l1.tag) {
    case 'zero':
      return true
    case 'succ':
      return levelEq(l1.pred, (l2 as LevelSucc).pred)
    case 'max':
      return (
        levelEq(l1.left, (l2 as LevelMax).left) &&
        levelEq(l1.right, (l2 as LevelMax).right)
      )
    case 'param':
      return l1.name === (l2 as LevelParam).name
  }
}

/**
 * Check if l1 <= l2 (level ordering).
 */
export function levelLe(l1: Level, l2: Level): boolean {
  if (isLevelZero(l1)) return true
  if (isLevelZero(l2)) return false

  if (isLevelSucc(l1) && isLevelSucc(l2)) {
    return levelLe(l1.pred, l2.pred)
  }

  if (isLevelMax(l1)) {
    return levelLe(l1.left, l2) && levelLe(l1.right, l2)
  }

  if (isLevelMax(l2)) {
    return levelLe(l1, l2.left) || levelLe(l1, l2.right)
  }

  // For params, we need unification - for now, just check equality
  if (isLevelParam(l1) && isLevelParam(l2)) {
    return l1.name === l2.name
  }

  return false
}

/**
 * Compute the maximum of two levels.
 */
export function levelMax(l1: Level, l2: Level): Level {
  if (isLevelZero(l1)) return l2
  if (isLevelZero(l2)) return l1
  if (levelLe(l1, l2)) return l2
  if (levelLe(l2, l1)) return l1
  return lvlMax(l1, l2)
}

/**
 * Increment a level by 1.
 */
export function levelSucc(l: Level): Level {
  return lvlSucc(l)
}

/**
 * Pretty print a level.
 */
export function levelToString(l: Level): string {
  switch (l.tag) {
    case 'zero':
      return '0'
    case 'succ':
      return `${levelToString(l.pred)} + 1`
    case 'max':
      return `max(${levelToString(l.left)}, ${levelToString(l.right)})`
    case 'param':
      return l.name
  }
}
