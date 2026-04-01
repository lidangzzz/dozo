/**
 * Game Theory: Cooperative Games
 * Shapley value, core, nucleolus, coalitional games, voting power indices
 * (Banzhaf, Shapley-Shubik).
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createCooperativeGamesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CoalitionalGame', eSort(lvlSucc(lvlZero)))
  env.axiom('ShapleyValue', eSort(lvlSucc(lvlZero)))
  env.axiom('Core', eSort(lvlSucc(lvlZero)))
  env.axiom('PowerIndex', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Coalitional Game
// ============================================================================

/**
 * A coalitional (cooperative) game defined by a characteristic function v.
 * v(S) gives the value of coalition S, where S is a subset of {0, 1, ..., n-1}.
 * Represented as a function from a bitmask (number) to value.
 */
export type CharacteristicFunction = (coalition: number) => number

export interface CoalitionalGame {
  n: number                      // number of players
  v: CharacteristicFunction      // characteristic function
}

/**
 * Create a coalitional game from a characteristic function.
 */
export function createCoalitionalGame(n: number, v: CharacteristicFunction): CoalitionalGame {
  return { n, v }
}

/**
 * Simple weighted voting game: a coalition wins (value 1) if the sum of
 * weights meets the quota, otherwise loses (value 0).
 */
export function weightedVotingGame(weights: number[], quota: number): CoalitionalGame {
  return createCoalitionalGame(weights.length, (S) => {
    let totalWeight = 0
    for (let i = 0; i < weights.length; i++) {
      if (S & (1 << i)) totalWeight += weights[i]
    }
    return totalWeight >= quota ? 1 : 0
  })
}

/** Grand coalition bitmask (all players) */
export function grandCoalition(n: number): number {
  return (1 << n) - 1
}

/** Coalition size (number of members) */
export function coalitionSize(S: number): number {
  let count = 0
  let s = S
  while (s !== 0) {
    count += s & 1
    s >>= 1
  }
  return count
}

/** Check if player i is in coalition S */
export function inCoalition(S: number, i: number): boolean {
  return (S & (1 << i)) !== 0
}

/** Add player i to coalition S */
export function addToCoalition(S: number, i: number): number {
  return S | (1 << i)
}

/** Remove player i from coalition S */
export function removeFromCoalition(S: number, i: number): number {
  return S & ~(1 << i)
}

/** Marginal contribution of player i to coalition S: v(S U {i}) - v(S) */
export function marginalContribution(game: CoalitionalGame, i: number, S: number): number {
  return game.v(addToCoalition(S, i)) - game.v(S)
}

// ============================================================================
// Shapley Value
// ============================================================================

/**
 * Compute the Shapley value for player i.
 * phi_i = (1/n!) * sum_{S subset N\{i}} |S|! * (n - |S| - 1)! * [v(S U {i}) - v(S)]
 */
export function shapleyValue(game: CoalitionalGame, player: number): number {
  const n = game.n
  const totalPlayers = grandCoalition(n)
  const nFactorial = factorial(n)
  let value = 0

  // Enumerate all subsets of N \ {player}
  const others = totalPlayers & ~(1 << player)
  for (let S = 0; S <= others; S++) {
    // Only consider subsets that don't include the player
    if (inCoalition(S, player)) continue
    const s = coalitionSize(S)
    const weight = factorial(s) * factorial(n - s - 1)
    value += weight * marginalContribution(game, player, S)
  }

  return value / nFactorial
}

/**
 * Compute Shapley values for all players.
 */
export function shapleyValues(game: CoalitionalGame): number[] {
  const values: number[] = []
  for (let i = 0; i < game.n; i++) {
    values.push(shapleyValue(game, i))
  }
  return values
}

/** Factorial */
function factorial(n: number): number {
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

// ============================================================================
// Core
// ============================================================================

/**
 * Check if an allocation is in the core of the game.
 * An allocation x is in the core iff:
 *   1. Efficiency: sum(x_i) = v(N)
 *   2. Coalitional rationality: sum_{i in S} x_i >= v(S) for all S
 *   3. Individual rationality: x_i >= v({i}) for all i
 */
export function isInCore(game: CoalitionalGame, allocation: number[]): boolean {
  const n = game.n
  if (allocation.length !== n) return false

  // Efficiency: sum = v(N)
  const total = allocation.reduce((s, x) => s + x, 0)
  if (Math.abs(total - game.v(grandCoalition(n))) > 1e-10) return false

  // Individual rationality: x_i >= v({i})
  for (let i = 0; i < n; i++) {
    if (allocation[i] < game.v(1 << i) - 1e-10) return false
  }

  // Coalitional rationality: sum_{i in S} x_i >= v(S) for all non-empty S
  for (let S = 1; S < (1 << n); S++) {
    let allocationSum = 0
    for (let i = 0; i < n; i++) {
      if (inCoalition(S, i)) allocationSum += allocation[i]
    }
    if (allocationSum < game.v(S) - 1e-10) return false
  }

  return true
}

/**
 * Check if the core is non-empty (via checking a few natural candidate allocations).
 * For simple games, tries equal split and proportional splits.
 * Note: this is a heuristic check, not a complete algorithm.
 */
export function coreNonEmpty(game: CoalitionalGame): boolean {
  const n = game.n
  const vN = game.v(grandCoalition(n))

  // Check equal allocation
  const equal = new Array(n).fill(vN / n)
  if (isInCore(game, equal)) return true

  // Check Shapley value allocation
  const shapley = shapleyValues(game)
  if (isInCore(game, shapley)) return true

  // Check proportional to singleton values
  let singletonSum = 0
  const singletonValues: number[] = []
  for (let i = 0; i < n; i++) {
    const vi = game.v(1 << i)
    singletonValues.push(vi)
    singletonSum += vi
  }
  if (singletonSum > 0) {
    const proportional = singletonValues.map(v => (v / singletonSum) * vN)
    if (isInCore(game, proportional)) return true
  }

  return false
}

// ============================================================================
// Nucleolus
// ============================================================================

/**
 * Compute the excess of a coalition under an allocation.
 * excess(S, x) = v(S) - sum_{i in S} x_i
 */
export function excess(game: CoalitionalGame, S: number, allocation: number[]): number {
  let allocationSum = 0
  for (let i = 0; i < game.n; i++) {
    if (inCoalition(S, i)) allocationSum += allocation[i]
  }
  return game.v(S) - allocationSum
}

/**
 * Find the nucleolus (approximate) for a 2-player game.
 * The nucleolus minimizes the maximum excess.
 * For 2 players, it's the unique point where excess({1}) = excess({2}),
 * i.e., v({1}) - x1 = v({2}) - x2, with x1 + x2 = v(N).
 */
export function nucleolus2Player(game: CoalitionalGame): number[] {
  if (game.n !== 2) throw new Error('nucleolus2Player only for 2-player games')
  const vN = game.v(grandCoalition(2))
  const v1 = game.v(1)
  const v2 = game.v(2)
  // x1 + x2 = vN
  // v1 - x1 = v2 - x2 => v1 - x1 = v2 - (vN - x1) => v1 - x1 = v2 - vN + x1
  // => 2*x1 = v1 + vN - v2 => x1 = (v1 + vN - v2) / 2
  const x1 = (v1 + vN - v2) / 2
  const x2 = vN - x1
  return [x1, x2]
}

// ============================================================================
// Voting Power Indices
// ============================================================================

/**
 * Banzhaf Power Index for player i.
 * Count the number of coalitions where player i is critical (swings).
 * Beta_i = (number of swings for i) / (total number of coalitions not including i)
 * Normalized: beta_i = swings_i / sum(swings)
 */
export function banzhafPower(game: CoalitionalGame, player: number): number {
  const n = game.n
  const others = grandCoalition(n) & ~(1 << player)
  let swings = 0
  let totalCoalitions = 0

  for (let S = 0; S <= others; S++) {
    if (inCoalition(S, player)) continue
    totalCoalitions++
    const withPlayer = game.v(addToCoalition(S, player))
    const without = game.v(S)
    if (withPlayer !== without) {
      swings++
    }
  }

  return totalCoalitions > 0 ? swings / totalCoalitions : 0
}

/**
 * Banzhaf Power Index (normalized) for all players.
 */
export function banzhafPowerIndices(game: CoalitionalGame): number[] {
  const raw: number[] = []
  for (let i = 0; i < game.n; i++) {
    const others = grandCoalition(game.n) & ~(1 << i)
    let swings = 0
    for (let S = 0; S <= others; S++) {
      if (inCoalition(S, i)) continue
      if (game.v(addToCoalition(S, i)) !== game.v(S)) {
        swings++
      }
    }
    raw.push(swings)
  }

  const total = raw.reduce((s, x) => s + x, 0)
  if (total === 0) return raw.map(() => 0)
  return raw.map(x => x / total)
}

/**
 * Shapley-Shubik Power Index for player i.
 * This is the Shapley value applied to a simple (voting) game.
 */
export function shapleyShubikIndex(game: CoalitionalGame, player: number): number {
  return shapleyValue(game, player)
}

/**
 * Shapley-Shubik Power Indices for all players.
 */
export function shapleyShubikIndices(game: CoalitionalGame): number[] {
  return shapleyValues(game)
}

// ============================================================================
// Theorems
// ============================================================================

export function runCooperativeGamesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Shapley value: efficiency (sum = v(N)) ---
  {
    // Glove game: 2 left gloves, 1 right glove. v(S) = min(#left, #right)
    const gloveGame = createCoalitionalGame(3, (S: number) => {
      const left = (inCoalition(S, 0) ? 1 : 0) + (inCoalition(S, 1) ? 1 : 0)
      const right = inCoalition(S, 2) ? 1 : 0
      return Math.min(left, right)
    })
    const sv = shapleyValues(gloveGame)
    const vN = gloveGame.v(grandCoalition(3))
    results.push({
      name: 'shapley_efficiency',
      result: Math.abs(sv.reduce((s, x) => s + x, 0) - vN) < 1e-10,
    })
  }

  // --- Shapley value: symmetry ---
  {
    // Symmetric game: v({i}) = 1 for all i, v(N) = 3
    const symGame = createCoalitionalGame(3, (S: number) => {
      if (S === 0) return 0
      if (coalitionSize(S) === 1) return 1
      if (S === grandCoalition(3)) return 3
      return coalitionSize(S)
    })
    const sv = shapleyValues(symGame)
    results.push({
      name: 'shapley_symmetry',
      result: Math.abs(sv[0] - sv[1]) < 1e-10 && Math.abs(sv[1] - sv[2]) < 1e-10,
    })
  }

  // --- Shapley value: dummy player ---
  {
    // Player 2 is a dummy: v(S) = v(S U {2}) for all S
    const dummyGame = createCoalitionalGame(3, (S: number) => {
      // Only player 0 and 1 contribute
      const count = (inCoalition(S, 0) ? 1 : 0) + (inCoalition(S, 1) ? 1 : 0)
      return count * 10
    })
    const sv = shapleyValues(dummyGame)
    results.push({
      name: 'shapley_dummy_player',
      result: Math.abs(sv[2]) < 1e-10,
    })
  }

  // --- Core: equal split for symmetric game ---
  {
    const symGame = createCoalitionalGame(3, (S: number) => {
      if (S === 0) return 0
      return coalitionSize(S) // superadditive, symmetric
    })
    const equalSplit = [1, 1, 1]
    results.push({
      name: 'core_equal_split_symmetric',
      result: isInCore(symGame, equalSplit),
    })
  }

  // --- Core: empty for certain games ---
  {
    // Simple majority game with 3 players, quota = 2, equal weights
    const majGame = weightedVotingGame([1, 1, 1], 2)
    // v(N) = 1, each pair = 1, each singleton = 0
    // Core requires x1+x2 >= 1, x1+x3 >= 1, x2+x3 >= 1, x1+x2+x3 = 1
    // This is impossible, so core is empty
    results.push({
      name: 'core_empty_majority_game',
      result: !coreNonEmpty(majGame),
    })
  }

  // --- Nucleolus for 2-player game ---
  {
    const game2p = createCoalitionalGame(2, (S: number) => {
      if (S === 0) return 0
      if (S === 1) return 2  // v({0}) = 2
      if (S === 2) return 4  // v({1}) = 4
      return 10              // v(N) = 10
    })
    const nuc = nucleolus2Player(game2p)
    // x1 = (2 + 10 - 4) / 2 = 4, x2 = 6
    results.push({
      name: 'nucleolus_2player',
      result: Math.abs(nuc[0] - 4) < 1e-10 && Math.abs(nuc[1] - 6) < 1e-10,
    })
  }

  // --- Banzhaf: equal power for equal weights ---
  {
    const wvg = weightedVotingGame([1, 1, 1], 2)
    const bp = banzhafPowerIndices(wvg)
    results.push({
      name: 'banzhaf_equal_weights',
      result: Math.abs(bp[0] - 1 / 3) < 1e-10 &&
              Math.abs(bp[1] - 1 / 3) < 1e-10 &&
              Math.abs(bp[2] - 1 / 3) < 1e-10,
    })
  }

  // --- Banzhaf: dictator has all power ---
  {
    const wvg = weightedVotingGame([3, 1, 1], 3) // player 0 is dictator
    const bp = banzhafPowerIndices(wvg)
    results.push({
      name: 'banzhaf_dictator',
      result: Math.abs(bp[0] - 1) < 1e-10 &&
              Math.abs(bp[1]) < 1e-10 &&
              Math.abs(bp[2]) < 1e-10,
    })
  }

  // --- Shapley-Shubik: equal power for equal weights ---
  {
    const wvg = weightedVotingGame([1, 1, 1], 2)
    const ssi = shapleyShubikIndices(wvg)
    results.push({
      name: 'shapley_shubik_equal_weights',
      result: Math.abs(ssi[0] - 1 / 3) < 1e-10 &&
              Math.abs(ssi[1] - 1 / 3) < 1e-10 &&
              Math.abs(ssi[2] - 1 / 3) < 1e-10,
    })
  }

  // --- Shapley-Shubik: dictator ---
  {
    const wvg = weightedVotingGame([3, 1, 1], 3)
    const ssi = shapleyShubikIndices(wvg)
    results.push({
      name: 'shapley_shubik_dictator',
      result: Math.abs(ssi[0] - 1) < 1e-10 &&
              Math.abs(ssi[1]) < 1e-10 &&
              Math.abs(ssi[2]) < 1e-10,
    })
  }

  // --- Shapley-Shubik sums to v(N) ---
  {
    const wvg = weightedVotingGame([4, 3, 2, 1], 6)
    const ssi = shapleyShubikIndices(wvg)
    results.push({
      name: 'shapley_shubik_efficiency',
      result: Math.abs(ssi.reduce((s, x) => s + x, 0) - 1) < 1e-10,
    })
  }

  // --- Banzhaf: veto player has positive power ---
  {
    const wvg = weightedVotingGame([2, 1, 1], 3)
    const bp = banzhafPowerIndices(wvg)
    results.push({
      name: 'banzhaf_veto_player',
      result: bp[0] > 0 && bp[1] > 0 && bp[2] > 0,
    })
  }

  return results
}
