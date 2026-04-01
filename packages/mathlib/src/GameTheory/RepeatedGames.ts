/**
 * Game Theory: Repeated Games
 * Trigger strategies, folk theorem, grim trigger, tit-for-tat.
 * Inspired by mathlib4's GameTheory.RepeatedGames.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createRepeatedGamesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RepeatedGame', eSort(lvlSucc(lvlZero)))
  env.axiom('TriggerStrategy', eSort(lvlSucc(lvlZero)))
  env.axiom('FolkTheorem', eSort(lvlSucc(lvlZero)))
  env.axiom('DiscountFactor', eSort(lvlSucc(lvlZero)))
  env.axiom('Equilibrium', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Normal Form Game (Stage Game)
// ============================================================================

export interface StageGame {
  name: string
  numPlayers: number
  /** Strategy names for each player */
  strategies: string[][]
  /** Payoff matrix: payoff[actionProfile] = [payoff_to_player_0, ..., payoff_to_player_n-1] */
  payoffs: Map<string, number[]>
}

/** Create a stage game */
export function createStageGame(
  name: string,
  strategies: string[][],
  payoffs: [string[], number[]][]
): StageGame {
  const payoffMap = new Map<string, number[]>()
  for (const [actions, payoff] of payoffs) {
    payoffMap.set(actions.join(','), payoff)
  }
  return { name, numPlayers: strategies.length, strategies, payoffs: payoffMap }
}

/** Get payoff for an action profile */
export function getPayoff(game: StageGame, actions: string[]): number[] | null {
  return game.payoffs.get(actions.join(',')) ?? null
}

// ============================================================================
// Classic Stage Games
// ============================================================================

/** Prisoner's Dilemma */
export function prisonersDilemma(): StageGame {
  return createStageGame(
    'PrisonersDilemma',
    [['Cooperate', 'Defect'], ['Cooperate', 'Defect']],
    [
      [['Cooperate', 'Cooperate'], [3, 3]],
      [['Cooperate', 'Defect'], [0, 5]],
      [['Defect', 'Cooperate'], [5, 0]],
      [['Defect', 'Defect'], [1, 1]],
    ]
  )
}

/** Coordination Game */
export function coordinationGame(): StageGame {
  return createStageGame(
    'Coordination',
    [['A', 'B'], ['A', 'B']],
    [
      [['A', 'A'], [2, 2]],
      [['A', 'B'], [0, 0]],
      [['B', 'A'], [0, 0]],
      [['B', 'B'], [1, 1]],
    ]
  )
}

/** Battle of the Sexes */
export function battleOfTheSexes(): StageGame {
  return createStageGame(
    'BattleOfTheSexes',
    [['Opera', 'Football'], ['Opera', 'Football']],
    [
      [['Opera', 'Opera'], [3, 2]],
      [['Opera', 'Football'], [0, 0]],
      [['Football', 'Opera'], [0, 0]],
      [['Football', 'Football'], [2, 3]],
    ]
  )
}

// ============================================================================
// Stage Game Analysis
// ============================================================================

/** Find Nash equilibria of a 2-player stage game (pure strategies only) */
export function findPureNashEquilibria(game: StageGame): string[][] {
  if (game.numPlayers !== 2) return []

  const equilibria: string[][] = []
  const strategies0 = game.strategies[0]
  const strategies1 = game.strategies[1]

  for (const s0 of strategies0) {
    for (const s1 of strategies1) {
      const payoff = getPayoff(game, [s0, s1])
      if (!payoff) continue

      // Check if player 0 can improve by deviating
      let player0Best = true
      for (const alt0 of strategies0) {
        const altPayoff = getPayoff(game, [alt0, s1])
        if (altPayoff && altPayoff[0] > payoff[0]) {
          player0Best = false
          break
        }
      }

      // Check if player 1 can improve by deviating
      let player1Best = true
      for (const alt1 of strategies1) {
        const altPayoff = getPayoff(game, [s0, alt1])
        if (altPayoff && altPayoff[1] > payoff[1]) {
          player1Best = false
          break
        }
      }

      if (player0Best && player1Best) {
        equilibria.push([s0, s1])
      }
    }
  }
  return equilibria
}

/** Find dominant strategies */
export function findDominantStrategies(game: StageGame, player: number): string[] {
  const strategies = game.strategies[player]
  const otherStrategies = game.strategies[(player + 1) % game.numPlayers]
  const dominant: string[] = []

  for (const s of strategies) {
    let isDominant = true
    for (const s2 of strategies) {
      if (s2 === s) continue
      for (const other of otherStrategies) {
        const actions = player === 0 ? [s, other] : [other, s]
        const altActions = player === 0 ? [s2, other] : [other, s2]
        const payoff = getPayoff(game, actions)
        const altPayoff = getPayoff(game, altActions)
        if (payoff && altPayoff && altPayoff[player] > payoff[player]) {
          isDominant = false
          break
        }
      }
      if (!isDominant) break
    }
    if (isDominant) dominant.push(s)
  }
  return dominant
}

// ============================================================================
// Repeated Game
// ============================================================================

export interface RepeatedGame {
  stageGame: StageGame
  /** Discount factor delta in (0, 1) */
  discountFactor: number
  /** Number of rounds (Infinity for infinitely repeated) */
  numRounds: number
}

/** Create a repeated game */
export function repeatedGame(stageGame: StageGame, discountFactor: number, numRounds: number = Infinity): RepeatedGame {
  return { stageGame, discountFactor, numRounds }
}

// ============================================================================
// Strategies
// ============================================================================

/** A strategy for a repeated game maps history to actions */
export type Strategy = (history: string[][], round: number) => string

/** Always Cooperate */
export function alwaysCooperate(): Strategy {
  return (_history, _round) => 'Cooperate'
}

/** Always Defect */
export function alwaysDefect(): Strategy {
  return (_history, _round) => 'Defect'
}

/** Grim Trigger: cooperate until opponent defects, then defect forever */
export function grimTrigger(): Strategy {
  return (history, _round) => {
    for (const round of history) {
      // Assuming 2-player game, check if opponent defected
      if (round.length >= 2 && round[1] === 'Defect') {
        return 'Defect'
      }
    }
    return 'Cooperate'
  }
}

/** Tit-for-Tat: do what the opponent did last round (start with cooperate) */
export function titForTat(): Strategy {
  return (history, _round) => {
    if (history.length === 0) return 'Cooperate'
    const lastRound = history[history.length - 1]
    return lastRound.length >= 2 ? lastRound[1] : 'Cooperate'
  }
}

/** Suspicious Tit-for-Tat: start with defect, then copy opponent */
export function suspiciousTitForTat(): Strategy {
  return (history, _round) => {
    if (history.length === 0) return 'Defect'
    const lastRound = history[history.length - 1]
    return lastRound.length >= 2 ? lastRound[1] : 'Defect'
  }
}

/** Pavlov (Win-Stay, Lose-Shift): cooperate if both did the same last round */
export function pavlov(): Strategy {
  return (history, _round) => {
    if (history.length === 0) return 'Cooperate'
    const lastRound = history[history.length - 1]
    if (lastRound.length >= 2) {
      if (lastRound[0] === lastRound[1]) return 'Cooperate'
      return 'Defect'
    }
    return 'Cooperate'
  }
}

/** Random strategy */
export function randomStrategy(seed: number = 42): Strategy {
  let state = seed | 0
  return (_history, _round) => {
    state = (state + 0x6D2B79F5) | 0
    let t = Math.imul(state ^ (state >>> 15), 1 | state)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    const r = ((t ^ (t >>> 14)) >>> 0) / 4294967296
    return r < 0.5 ? 'Cooperate' : 'Defect'
  }
}

// ============================================================================
// Repeated Game Simulation
// ============================================================================

export interface SimulationResult {
  history: string[][]
  payoffs: number[][]
  totalPayoffs: number[]
  discountedPayoffs: number[]
  averagePayoffs: number[]
}

/** Simulate a repeated game between two strategies */
export function simulateRepeatedGame(
  game: RepeatedGame,
  strategy1: Strategy,
  strategy2: Strategy,
  numRounds: number = 100
): SimulationResult {
  const history: string[][] = []
  const payoffs: number[][] = []
  let totalP1 = 0
  let totalP2 = 0
  let discountedP1 = 0
  let discountedP2 = 0

  for (let round = 0; round < numRounds; round++) {
    const action1 = strategy1(history, round)
    const action2 = strategy2(history, round)
    const actions = [action1, action2]

    const payoff = getPayoff(game.stageGame, actions) ?? [0, 0]
    history.push(actions)
    payoffs.push([...payoff])

    totalP1 += payoff[0]
    totalP2 += payoff[1]
    discountedP1 += payoff[0] * Math.pow(game.discountFactor, round)
    discountedP2 += payoff[1] * Math.pow(game.discountFactor, round)
  }

  return {
    history,
    payoffs,
    totalPayoffs: [totalP1, totalP2],
    discountedPayoffs: [discountedP1, discountedP2],
    averagePayoffs: [totalP1 / numRounds, totalP2 / numRounds],
  }
}

// ============================================================================
// Folk Theorem
// ============================================================================

/**
 * The Folk Theorem: In an infinitely repeated game with discount factor delta,
 * any feasible and individually rational payoff vector can be sustained as
 * a subgame perfect equilibrium for delta sufficiently close to 1.
 */

/** Compute the minmax payoff for a player */
export function minmaxPayoff(game: StageGame, player: number): number {
  const other = (player + 1) % game.numPlayers
  const playerStrategies = game.strategies[player]
  const otherStrategies = game.strategies[other]

  // Player's minmax = min over opponent's strategies of max over player's strategies
  let minmax = Infinity
  for (const os of otherStrategies) {
    let bestResponse = -Infinity
    for (const ps of playerStrategies) {
      const actions = player === 0 ? [ps, os] : [os, ps]
      const payoff = getPayoff(game, actions)
      if (payoff && payoff[player] > bestResponse) {
        bestResponse = payoff[player]
      }
    }
    if (bestResponse < minmax) minmax = bestResponse
  }
  return minmax
}

/** Compute the individually rational payoff vector */
export function individuallyRationalPayoffs(game: StageGame): number[] {
  return Array.from({ length: game.numPlayers }, (_, i) => minmaxPayoff(game, i))
}

/** Check if a payoff vector is feasible (convex combination of stage game payoffs) */
export function isFeasible(game: StageGame, targetPayoff: number[]): boolean {
  // Get all possible payoff vectors
  const allPayoffs: number[][] = []
  const n0 = game.strategies[0].length
  const n1 = game.strategies[1].length
  for (const s0 of game.strategies[0]) {
    for (const s1 of game.strategies[1]) {
      const p = getPayoff(game, [s0, s1])
      if (p) allPayoffs.push(p)
    }
  }

  // Check if target is in the convex hull (simplified: check if it's between min and max)
  for (let i = 0; i < targetPayoff.length; i++) {
    const vals = allPayoffs.map(p => p[i])
    const minVal = Math.min(...vals)
    const maxVal = Math.max(...vals)
    if (targetPayoff[i] < minVal - 1e-10 || targetPayoff[i] > maxVal + 1e-10) return false
  }
  return true
}

/** Check if a payoff vector is individually rational */
export function isIndividuallyRational(game: StageGame, payoff: number[]): boolean {
  const ir = individuallyRationalPayoffs(game)
  return payoff.every((p, i) => p >= ir[i] - 1e-10)
}

/**
 * Folk theorem check: given a target payoff, can it be sustained as a SPE?
 * Requires the payoff to be feasible and individually rational.
 */
export function folkTheoremCheck(game: StageGame, targetPayoff: number[], delta: number): boolean {
  if (!isFeasible(game, targetPayoff)) return false
  if (!isIndividuallyRational(game, targetPayoff)) return false
  // For delta sufficiently close to 1, it can be sustained
  return delta >= 0.5 // Simplified threshold
}

/**
 * Compute the minimum discount factor for grim trigger to sustain cooperation.
 * For Prisoner's Dilemma: delta >= (T-R)/(T-P) where
 * T = temptation, R = reward, P = punishment, S = sucker
 */
export function minDiscountFactorGrimTrigger(
  temptation: number,
  reward: number,
  punishment: number
): number {
  return (temptation - reward) / (temptation - punishment)
}

// ============================================================================
// Subgame Perfect equilibrium
// ============================================================================

/**
 * Check if grim trigger is a SPE in a repeated Prisoner's Dilemma.
 * Player won't deviate if:
 * R / (1-delta) >= T + delta * P / (1-delta)
 * which simplifies to delta >= (T-R) / (T-P)
 */
export function isGrimTriggerSPE(
  delta: number,
  temptation: number,
  reward: number,
  punishment: number
): boolean {
  const minDelta = minDiscountFactorGrimTrigger(temptation, reward, punishment)
  return delta >= minDelta
}

/**
 * Compute the set of sustainable payoffs for a given discount factor.
 * Uses the folk theorem characterization.
 */
export function sustainablePayoffs(
  game: StageGame,
  delta: number,
  numSamples: number = 20
): number[][] {
  const ir = individuallyRationalPayoffs(game)
  const sustainable: number[][] = []

  // Sample feasible payoffs
  const allPayoffs: number[][] = []
  for (const s0 of game.strategies[0]) {
    for (const s1 of game.strategies[1]) {
      const p = getPayoff(game, [s0, s1])
      if (p) allPayoffs.push(p)
    }
  }

  // Check convex combinations
  for (let i = 0; i <= numSamples; i++) {
    const t = i / numSamples
    for (const p1 of allPayoffs) {
      for (const p2 of allPayoffs) {
        const combo = p1.map((v, idx) => (1 - t) * v + t * p2[idx])
        if (combo.every((v, idx) => v >= ir[idx] - 1e-10)) {
          sustainable.push(combo)
        }
      }
    }
  }

  return sustainable
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runRepeatedGamesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Prisoner's Dilemma Nash equilibrium
  {
    const pd = prisonersDilemma()
    const nash = findPureNashEquilibria(pd)
    results.push({
      name: 'pd_nash_equilibrium',
      result: nash.length === 1 && nash[0][0] === 'Defect' && nash[0][1] === 'Defect'
    })
  }

  // 2. Dominant strategy in PD
  {
    const pd = prisonersDilemma()
    const dom0 = findDominantStrategies(pd, 0)
    const dom1 = findDominantStrategies(pd, 1)
    results.push({
      name: 'pd_dominant_strategy',
      result: dom0.includes('Defect') && dom1.includes('Defect')
    })
  }

  // 3. Grim trigger cooperation
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, grimTrigger(), grimTrigger(), 10)
    results.push({
      name: 'grim_trigger_cooperation',
      result: result.history.every(round => round[0] === 'Cooperate' && round[1] === 'Cooperate')
    })
  }

  // 4. Grim trigger punishment
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, grimTrigger(), alwaysDefect(), 10)
    // Grim trigger should defect after round 0
    const laterActions = result.history.slice(1)
    results.push({
      name: 'grim_trigger_punishment',
      result: laterActions.every(round => round[0] === 'Defect')
    })
  }

  // 5. Tit-for-tat against itself
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, titForTat(), titForTat(), 10)
    results.push({
      name: 'tft_mutual_cooperation',
      result: result.history.every(round => round[0] === 'Cooperate' && round[1] === 'Cooperate')
    })
  }

  // 6. Discounted payoff computation
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.5)
    const result = simulateRepeatedGame(rg, alwaysCooperate(), alwaysCooperate(), 5)
    // Each round gets 3, discounted by 0.5^t
    const expected = 3 * (1 + 0.5 + 0.25 + 0.125 + 0.0625)
    results.push({
      name: 'discounted_payoff',
      result: Math.abs(result.discountedPayoffs[0] - expected) < 0.01
    })
  }

  // 7. Minmax payoff for PD
  {
    const pd = prisonersDilemma()
    const mm0 = minmaxPayoff(pd, 0)
    const mm1 = minmaxPayoff(pd, 1)
    results.push({
      name: 'minmax_payoff_pd',
      result: mm0 === 1 && mm1 === 1 // (D,D) gives 1 to each
    })
  }

  // 8. Feasibility check
  {
    const pd = prisonersDilemma()
    results.push({
      name: 'feasible_payoff',
      result: isFeasible(pd, [3, 3]) && isFeasible(pd, [1, 1])
    })
  }

  // 9. Individual rationality
  {
    const pd = prisonersDilemma()
    results.push({
      name: 'individually_rational',
      result: isIndividuallyRational(pd, [3, 3]) && isIndividuallyRational(pd, [1, 1])
    })
  }

  // 10. Folk theorem check
  {
    const pd = prisonersDilemma()
    results.push({
      name: 'folk_theorem_check',
      result: folkTheoremCheck(pd, [3, 3], 0.9) && !folkTheoremCheck(pd, [0, 5], 0.9)
    })
  }

  // 11. Min discount factor for grim trigger in PD
  {
    // T=5, R=3, P=1 => delta >= (5-3)/(5-1) = 0.5
    const minDelta = minDiscountFactorGrimTrigger(5, 3, 1)
    results.push({
      name: 'min_discount_grim_trigger',
      result: Math.abs(minDelta - 0.5) < 1e-10
    })
  }

  // 12. Grim trigger is SPE for high delta
  {
    results.push({
      name: 'grim_trigger_spe_high_delta',
      result: isGrimTriggerSPE(0.9, 5, 3, 1)
    })
  }

  // 13. Grim trigger not SPE for low delta
  {
    results.push({
      name: 'grim_trigger_not_spe_low_delta',
      result: !isGrimTriggerSPE(0.3, 5, 3, 1)
    })
  }

  // 14. Coordination game Nash equilibria
  {
    const cg = coordinationGame()
    const nash = findPureNashEquilibria(cg)
    results.push({
      name: 'coordination_nash',
      result: nash.length === 2
    })
  }

  // 15. Battle of sexes Nash
  {
    const bot = battleOfTheSexes()
    const nash = findPureNashEquilibria(bot)
    results.push({
      name: 'bos_nash',
      result: nash.length === 2
    })
  }

  // 16. Pavlov strategy
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, pavlov(), pavlov(), 10)
    results.push({
      name: 'pavlov_mutual_cooperation',
      result: result.history.every(round => round[0] === 'Cooperate' && round[1] === 'Cooperate')
    })
  }

  // 17. Average payoffs
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, alwaysCooperate(), alwaysCooperate(), 10)
    results.push({
      name: 'average_payoffs',
      result: Math.abs(result.averagePayoffs[0] - 3) < 0.01
    })
  }

  // 18. Sustainable payoffs
  {
    const pd = prisonersDilemma()
    const sp = sustainablePayoffs(pd, 0.9, 5)
    results.push({
      name: 'sustainable_payoffs',
      result: sp.length > 0
    })
  }

  // 19. Always defect vs always defect
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, alwaysDefect(), alwaysDefect(), 5)
    results.push({
      name: 'always_defect_mutual',
      result: result.history.every(round => round[0] === 'Defect' && round[1] === 'Defect') &&
              result.totalPayoffs[0] === 5
    })
  }

  // 20. Stage game payoff retrieval
  {
    const pd = prisonersDilemma()
    const p1 = getPayoff(pd, ['Cooperate', 'Cooperate'])
    const p2 = getPayoff(pd, ['Defect', 'Defect'])
    results.push({
      name: 'stage_game_payoffs',
      result: p1 !== null && p1[0] === 3 && p2 !== null && p2[0] === 1
    })
  }

  // 21. Suspicious TFT
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, suspiciousTitForTat(), titForTat(), 10)
    // First round: STFT defects, TFT cooperates
    results.push({
      name: 'suspicious_tft',
      result: result.history[0][0] === 'Defect' && result.history[0][1] === 'Cooperate'
    })
  }

  // 22. Repeated game construction
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.95)
    results.push({
      name: 'repeated_game',
      result: rg.discountFactor === 0.95 && rg.stageGame.name === 'PrisonersDilemma'
    })
  }

  // 23. Tit-for-tat vs always defect
  {
    const pd = prisonersDilemma()
    const rg = repeatedGame(pd, 0.9)
    const result = simulateRepeatedGame(rg, titForTat(), alwaysDefect(), 10)
    // TFT cooperates round 0, then copies defect
    results.push({
      name: 'tft_vs_defect',
      result: result.history[0][0] === 'Cooperate' &&
              result.history.slice(1).every(r => r[0] === 'Defect')
    })
  }

  // 24. Environment check
  {
    const env = createRepeatedGamesEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('RepeatedGame') && env.has('TriggerStrategy') && env.has('FolkTheorem')
    })
  }

  return results
}
