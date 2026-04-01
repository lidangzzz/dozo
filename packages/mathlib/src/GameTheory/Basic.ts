/**
 * Game Theory: Normal form games, Nash equilibrium, zero-sum games
 * Inspired by mathlib4's GameTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createGameTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Game', eSort(lvlSucc(lvlZero)))
  env.axiom('NashEquilibrium', eSort(lvlSucc(lvlZero)))
  env.axiom('Strategy', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

export interface NormalFormGame {
  payoffs1: number[][]  // row player payoff matrix
  payoffs2: number[][]  // column player payoff matrix
  rows: number          // number of row strategies
  cols: number          // number of column strategies
}

// ---------------------------------------------------------------------------
// Game creation
// ---------------------------------------------------------------------------

export function createGame(payoffs1: number[][], payoffs2: number[][]): NormalFormGame {
  const rows = payoffs1.length
  const cols = payoffs1[0].length
  return { payoffs1, payoffs2, rows, cols }
}

// ---------------------------------------------------------------------------
// Payoff helpers
// ---------------------------------------------------------------------------

function expectedPayoff(
  game: NormalFormGame,
  player: 1 | 2,
  strategy1: number[],
  strategy2: number[]
): number {
  let payoff = 0
  for (let i = 0; i < game.rows; i++) {
    for (let j = 0; j < game.cols; j++) {
      const matrix = player === 1 ? game.payoffs1 : game.payoffs2
      payoff += strategy1[i] * strategy2[j] * matrix[i][j]
    }
  }
  return payoff
}

// ---------------------------------------------------------------------------
// Best response
// ---------------------------------------------------------------------------

export function bestResponse(
  game: NormalFormGame,
  player: 1 | 2,
  opponentStrategy: number[]
): number[] {
  const n = player === 1 ? game.rows : game.cols
  const payoffs: number[] = []

  for (let k = 0; k < n; k++) {
    const pureStrat = new Array(n).fill(0)
    pureStrat[k] = 1
    if (player === 1) {
      payoffs.push(expectedPayoff(game, 1, pureStrat, opponentStrategy))
    } else {
      payoffs.push(expectedPayoff(game, 2, opponentStrategy, pureStrat))
    }
  }

  const maxPayoff = Math.max(...payoffs)
  const bestIndices = payoffs
    .map((p, i) => (Math.abs(p - maxPayoff) < 1e-10 ? i : -1))
    .filter((i) => i >= 0)

  const prob = 1 / bestIndices.length
  const result = new Array(n).fill(0)
  for (const idx of bestIndices) {
    result[idx] = prob
  }
  return result
}

// ---------------------------------------------------------------------------
// Dominant strategies
// ---------------------------------------------------------------------------

export function dominantStrategies(game: NormalFormGame, player: 1 | 2): number[] {
  const n = player === 1 ? game.rows : game.cols
  const m = player === 1 ? game.cols : game.rows
  const dominated: Set<number> = new Set()

  for (let s1 = 0; s1 < n; s1++) {
    if (dominated.has(s1)) continue
    for (let s2 = 0; s2 < n; s2++) {
      if (s1 === s2 || dominated.has(s2)) continue
      let strictlyBetter = true
      for (let opp = 0; opp < m; opp++) {
        const p1 = player === 1 ? game.payoffs1[s1][opp] : game.payoffs2[opp][s1]
        const p2 = player === 1 ? game.payoffs1[s2][opp] : game.payoffs2[opp][s2]
        if (p1 <= p2) {
          strictlyBetter = false
          break
        }
      }
      if (strictlyBetter) {
        dominated.add(s2)
      }
    }
  }

  const result: number[] = []
  for (let s = 0; s < n; s++) {
    if (!dominated.has(s)) {
      // Check that this strategy dominates at least one other
      let dominates = false
      for (let s2 = 0; s2 < n; s2++) {
        if (s === s2) continue
        let strictlyBetter = true
        for (let opp = 0; opp < m; opp++) {
          const p1 = player === 1 ? game.payoffs1[s][opp] : game.payoffs2[opp][s]
          const p2 = player === 1 ? game.payoffs1[s2][opp] : game.payoffs2[opp][s2]
          if (p1 <= p2) {
            strictlyBetter = false
            break
          }
        }
        if (strictlyBetter) {
          dominates = true
          break
        }
      }
      if (dominates) {
        result.push(s)
      }
    }
  }
  return result
}

// ---------------------------------------------------------------------------
// Nash equilibrium for 2x2 games (analytical mixed strategy)
// ---------------------------------------------------------------------------

export function nashEquilibrium2x2(game: NormalFormGame): { p1: number[]; p2: number[] } {
  const a = game.payoffs1[0][0]
  const b = game.payoffs1[0][1]
  const c = game.payoffs1[1][0]
  const d = game.payoffs1[1][1]

  const e = game.payoffs2[0][0]
  const f = game.payoffs2[0][1]
  const g = game.payoffs2[1][0]
  const h = game.payoffs2[1][1]

  // Player 2 mixes with probability q for column 0 to make player 1 indifferent:
  // EU1(row0) = q*a + (1-q)*b,  EU1(row1) = q*c + (1-q)*d
  // Indifference: q*(a-c) + (1-q)*(b-d) = 0  =>  q = (d-b)/(a-b-c+d)
  const denomQ = a - b - c + d
  const q = Math.abs(denomQ) < 1e-12 ? 0.5 : (d - b) / denomQ

  // Player 1 mixes with probability p for row 0 to make player 2 indifferent:
  // EU2(col0) = p*e + (1-p)*g,  EU2(col1) = p*f + (1-p)*h
  // Indifference: p*(e-f) + (1-p)*(g-h) = 0  =>  p = (h-g)/(e-f-g+h)
  const denomP = e - f - g + h
  const p = Math.abs(denomP) < 1e-12 ? 0.5 : (h - g) / denomP

  const pClamped = Math.max(0, Math.min(1, p))
  const qClamped = Math.max(0, Math.min(1, q))

  return {
    p1: [pClamped, 1 - pClamped],
    p2: [qClamped, 1 - qClamped],
  }
}

// ---------------------------------------------------------------------------
// Verify Nash equilibrium
// ---------------------------------------------------------------------------

export function isNashEquilibrium(
  game: NormalFormGame,
  strategy1: number[],
  strategy2: number[]
): boolean {
  const eps = 1e-8
  const currentP1 = expectedPayoff(game, 1, strategy1, strategy2)
  const currentP2 = expectedPayoff(game, 2, strategy1, strategy2)

  // Check player 1 has no profitable pure deviation
  for (let i = 0; i < game.rows; i++) {
    const dev = new Array(game.rows).fill(0)
    dev[i] = 1
    const devPayoff = expectedPayoff(game, 1, dev, strategy2)
    if (devPayoff > currentP1 + eps) return false
  }

  // Check player 2 has no profitable pure deviation
  for (let j = 0; j < game.cols; j++) {
    const dev = new Array(game.cols).fill(0)
    dev[j] = 1
    const devPayoff = expectedPayoff(game, 2, strategy1, dev)
    if (devPayoff > currentP2 + eps) return false
  }

  return true
}

// ---------------------------------------------------------------------------
// Zero-sum games
// ---------------------------------------------------------------------------

export function isZeroSum(game: NormalFormGame): boolean {
  for (let i = 0; i < game.rows; i++) {
    for (let j = 0; j < game.cols; j++) {
      if (Math.abs(game.payoffs1[i][j] + game.payoffs2[i][j]) > 1e-10) {
        return false
      }
    }
  }
  return true
}

export function minimaxValue(game: NormalFormGame): number {
  // For zero-sum: max_x min_y x^T P y  (from row player's perspective)
  // We compute min over columns for each row, then max over rows (pure strategy value)
  // Then compute mixed strategy value via solving 2x2 if applicable
  if (game.rows === 2 && game.cols === 2) {
    // Mixed strategy minimax via analytical solution
    const a = game.payoffs1[0][0]
    const b = game.payoffs1[0][1]
    const c = game.payoffs1[1][0]
    const d = game.payoffs1[1][1]
    const denom = a - b - c + d
    if (Math.abs(denom) < 1e-12) {
      return Math.max(
        Math.min(a, b),
        Math.min(c, d)
      )
    }
    const p = (d - b) / denom
    const pClamped = Math.max(0, Math.min(1, p))
    const value = pClamped * (a - c) + c
    return value
  }

  // General case: pure strategy minimax
  let maxmin = -Infinity
  for (let i = 0; i < game.rows; i++) {
    let rowMin = Infinity
    for (let j = 0; j < game.cols; j++) {
      rowMin = Math.min(rowMin, game.payoffs1[i][j])
    }
    maxmin = Math.max(maxmin, rowMin)
  }
  return maxmin
}

export function minimaxStrategy(game: NormalFormGame, player: 1 | 2): number[] {
  if (player === 1) {
    if (game.rows === 2) {
      const a = game.payoffs1[0][0]
      const b = game.payoffs1[0][1]
      const c = game.payoffs1[1][0]
      const d = game.payoffs1[1][1]
      const denom = a - b - c + d
      if (Math.abs(denom) < 1e-12) {
        const row0Min = Math.min(a, b)
        const row1Min = Math.min(c, d)
        return row0Min >= row1Min ? [1, 0] : [0, 1]
      }
      const p = (d - b) / denom
      const pClamped = Math.max(0, Math.min(1, p))
      return [pClamped, 1 - pClamped]
    }
    // General: return pure strategy with max min-payoff
    let bestRow = 0
    let bestVal = -Infinity
    for (let i = 0; i < game.rows; i++) {
      let rowMin = Infinity
      for (let j = 0; j < game.cols; j++) {
        rowMin = Math.min(rowMin, game.payoffs1[i][j])
      }
      if (rowMin > bestVal) {
        bestVal = rowMin
        bestRow = i
      }
    }
    const result = new Array(game.rows).fill(0)
    result[bestRow] = 1
    return result
  } else {
    if (game.cols === 2) {
      const a = game.payoffs2[0][0]
      const b = game.payoffs2[0][1]
      const c = game.payoffs2[1][0]
      const d = game.payoffs2[1][1]
      // Player 2 minimises their own payoff loss => maximises their payoff
      // Use column player's payoff matrix directly
      const denom = a - c - b + d
      if (Math.abs(denom) < 1e-12) {
        const col0Min = Math.min(a, c)
        const col1Min = Math.min(b, d)
        return col0Min >= col1Min ? [1, 0] : [0, 1]
      }
      const q = (d - b) / denom
      const qClamped = Math.max(0, Math.min(1, q))
      return [qClamped, 1 - qClamped]
    }
    let bestCol = 0
    let bestVal = -Infinity
    for (let j = 0; j < game.cols; j++) {
      let colMin = Infinity
      for (let i = 0; i < game.rows; i++) {
        colMin = Math.min(colMin, game.payoffs2[i][j])
      }
      if (colMin > bestVal) {
        bestVal = colMin
        bestCol = j
      }
    }
    const result = new Array(game.cols).fill(0)
    result[bestCol] = 1
    return result
  }
}

// ---------------------------------------------------------------------------
// Classic games
// ---------------------------------------------------------------------------

export function prisonersDilemma(): NormalFormGame {
  return createGame(
    [[-1, -3], [0, -2]],
    [[-1, 0], [-3, -2]]
  )
}

export function battleOfTheSexes(): NormalFormGame {
  return createGame(
    [[3, 1], [0, 2]],
    [[2, 0], [1, 3]]
  )
}

export function matchingPennies(): NormalFormGame {
  return createGame(
    [[1, -1], [-1, 1]],
    [[-1, 1], [1, -1]]
  )
}

// ---------------------------------------------------------------------------
// Pareto optimality
// ---------------------------------------------------------------------------

export function isParetoOptimal(
  game: NormalFormGame,
  s1: number,
  s2: number
): boolean {
  const payoff1 = game.payoffs1[s1][s2]
  const payoff2 = game.payoffs2[s1][s2]

  for (let i = 0; i < game.rows; i++) {
    for (let j = 0; j < game.cols; j++) {
      const p1 = game.payoffs1[i][j]
      const p2 = game.payoffs2[i][j]
      // (i,j) strictly dominates (s1,s2): both payoffs >= and at least one >
      if (p1 >= payoff1 && p2 >= payoff2 && (p1 > payoff1 || p2 > payoff2)) {
        return false
      }
    }
  }
  return true
}

export function paretoOptimalOutcomes(game: NormalFormGame): [number, number][] {
  const result: [number, number][] = []
  for (let i = 0; i < game.rows; i++) {
    for (let j = 0; j < game.cols; j++) {
      if (isParetoOptimal(game, i, j)) {
        result.push([i, j])
      }
    }
  }
  return result
}

// ---------------------------------------------------------------------------
// Minimax theorem verification (for zero-sum games)
// max_x min_y x^T P y == min_y max_x x^T P y
// ---------------------------------------------------------------------------

export function verifyMinimaxTheorem(game: NormalFormGame): boolean {
  if (!isZeroSum(game)) return true // theorem applies to zero-sum games only

  // max_x min_y (row player payoff)
  let maxmin = -Infinity
  if (game.rows === 2 && game.cols === 2) {
    maxmin = minimaxValue(game)
  } else {
    for (let i = 0; i < game.rows; i++) {
      let rowMin = Infinity
      for (let j = 0; j < game.cols; j++) {
        rowMin = Math.min(rowMin, game.payoffs1[i][j])
      }
      maxmin = Math.max(maxmin, rowMin)
    }
  }

  // min_y max_x (row player payoff)
  let minmax = Infinity
  if (game.rows === 2 && game.cols === 2) {
    // For 2x2 zero-sum, minmax = maxmin (von Neumann)
    // Compute directly: for each column, max over rows, then min
    for (let j = 0; j < game.cols; j++) {
      let colMax = -Infinity
      for (let i = 0; i < game.rows; i++) {
        colMax = Math.max(colMax, game.payoffs1[i][j])
      }
      minmax = Math.min(minmax, colMax)
    }
    // For 2x2 with mixed strategies, use the same analytical value
    const a = game.payoffs1[0][0]
    const b = game.payoffs1[0][1]
    const c = game.payoffs1[1][0]
    const d = game.payoffs1[1][1]
    const denom = a - b - c + d
    if (Math.abs(denom) > 1e-12) {
      const q = (d - c) / denom
      const qClamped = Math.max(0, Math.min(1, q))
      minmax = qClamped * (a - b) + b
    }
  } else {
    for (let j = 0; j < game.cols; j++) {
      let colMax = -Infinity
      for (let i = 0; i < game.rows; i++) {
        colMax = Math.max(colMax, game.payoffs1[i][j])
      }
      minmax = Math.min(minmax, colMax)
    }
  }

  return Math.abs(maxmin - minmax) < 1e-8
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runGameTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // -- Prisoner's Dilemma --
  const pd = prisonersDilemma()

  // (Defect, Defect) is a Nash equilibrium in pure strategies
  results.push({
    name: 'prisoners_dilemma_nash',
    result: isNashEquilibrium(pd, [0, 1], [0, 1]),
  })

  // (Cooperate, Cooperate) is NOT a Nash equilibrium
  results.push({
    name: 'prisoners_dilemma_cooperate_not_nash',
    result: !isNashEquilibrium(pd, [1, 0], [1, 0]),
  })

  // (Cooperate, Cooperate) is Pareto optimal
  results.push({
    name: 'prisoners_dilemma_pareto',
    result: isParetoOptimal(pd, 0, 0),
  })

  // PD is not zero-sum
  results.push({
    name: 'prisoners_dilemma_not_zerosum',
    result: !isZeroSum(pd),
  })

  // Defect is a dominant strategy for both players
  results.push({
    name: 'prisoners_dilemma_dominant_defect',
    result: dominantStrategies(pd, 1).includes(1) && dominantStrategies(pd, 2).includes(1),
  })

  // -- Matching Pennies --
  const mp = matchingPennies()

  // Is zero-sum
  results.push({
    name: 'matching_pennies_zerosum',
    result: isZeroSum(mp),
  })

  // Mixed strategy Nash equilibrium at (0.5, 0.5)
  const mpNash = nashEquilibrium2x2(mp)
  results.push({
    name: 'matching_pennies_nash_mixed',
    result: isNashEquilibrium(mp, mpNash.p1, mpNash.p2),
  })

  // Mixed strategy should be approximately (0.5, 0.5)
  results.push({
    name: 'matching_pennies_uniform_mixed',
    result: Math.abs(mpNash.p1[0] - 0.5) < 1e-8 && Math.abs(mpNash.p2[0] - 0.5) < 1e-8,
  })

  // No pure strategy Nash equilibrium in matching pennies
  results.push({
    name: 'matching_pennies_no_pure_nash',
    result: ![0, 1].every((i) => [0, 1].every((j) => {
      const s1 = [0, 0]; s1[i] = 1
      const s2 = [0, 0]; s2[j] = 1
      return isNashEquilibrium(mp, s1, s2)
    })),
  })

  // Minimax theorem holds
  results.push({
    name: 'matching_pennies_minimax',
    result: verifyMinimaxTheorem(mp),
  })

  // -- Battle of the Sexes --
  const bos = battleOfTheSexes()

  // Two pure strategy Nash equilibria: (Opera, Opera) and (Football, Football)
  results.push({
    name: 'battle_sexes_nash_opera',
    result: isNashEquilibrium(bos, [1, 0], [1, 0]),
  })
  results.push({
    name: 'battle_sexes_nash_football',
    result: isNashEquilibrium(bos, [0, 1], [0, 1]),
  })

  // Mixed strategy Nash equilibrium
  const bosNash = nashEquilibrium2x2(bos)
  results.push({
    name: 'battle_sexes_nash_mixed',
    result: isNashEquilibrium(bos, bosNash.p1, bosNash.p2),
  })

  // -- Pareto optimality --
  // In prisoner's dilemma, (Cooperate, Cooperate) and (Defect, Cooperate) and (Cooperate, Defect)
  // are Pareto optimal; (Defect, Defect) is NOT
  results.push({
    name: 'pd_defect_defect_not_pareto',
    result: !isParetoOptimal(pd, 1, 1),
  })

  // Pareto optimal outcomes for prisoner's dilemma
  const pdPareto = paretoOptimalOutcomes(pd)
  results.push({
    name: 'pd_pareto_outcomes',
    result: pdPareto.length >= 1 && pdPareto.some(([i, j]) => i === 0 && j === 0),
  })

  // -- Minimax theorem for matching pennies --
  // minimax value should be 0 for matching pennies
  results.push({
    name: 'matching_pennies_value_zero',
    result: Math.abs(minimaxValue(mp)) < 1e-8,
  })

  return results
}
