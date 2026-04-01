/**
 * Game Theory: Bayesian Games
 * Types, beliefs, Bayes-Nash equilibrium, information sets.
 * Inspired by mathlib4's GameTheory.BayesianGames.*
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

export function createBayesianGamesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('BayesianGame', eSort(lvlSucc(lvlZero)))
  env.axiom('Type', eSort(lvlSucc(lvlZero)))
  env.axiom('Belief', eSort(lvlSucc(lvlZero)))
  env.axiom('BayesNashEquilibrium', eSort(lvlSucc(lvlZero)))
  env.axiom('InformationSet', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types and Beliefs
// ============================================================================

export interface TypeSpace {
  player: string
  types: string[]
  probabilities: number[]
}

export function createTypeSpace(
  player: string,
  types: string[],
  probabilities: number[]
): TypeSpace {
  const total = probabilities.reduce((a, b) => a + b, 0)
  if (Math.abs(total - 1) > 1e-10) {
    throw new Error('Probabilities must sum to 1')
  }
  return { player, types, probabilities }
}

export function typeProbability(ts: TypeSpace, type: string): number {
  const idx = ts.types.indexOf(type)
  return idx >= 0 ? ts.probabilities[idx] : 0
}

export function isValidType(ts: TypeSpace, type: string): boolean {
  return ts.types.includes(type)
}

// ============================================================================
// Bayesian Game
// ============================================================================

export interface BayesianGame {
  name: string
  players: string[]
  typeSpaces: TypeSpace[]
  strategies: Map<string, string[]>
  payoffs: Map<string, number[]>
}

export function createBayesianGame(
  name: string,
  players: string[],
  typeSpaces: TypeSpace[],
  strategies: Map<string, string[]>,
  payoffEntries: { types: string[]; actions: string[]; payoff: number[] }[]
): BayesianGame {
  const payoffMap = new Map<string, number[]>()
  for (const { types, actions, payoff } of payoffEntries) {
    payoffMap.set(types.join('|') + ':' + actions.join(','), payoff)
  }
  return { name, players, typeSpaces, strategies, payoffs: payoffMap }
}

export function getBayesianPayoff(
  game: BayesianGame,
  typeProfile: string[],
  actionProfile: string[]
): number[] | null {
  return game.payoffs.get(typeProfile.join('|') + ':' + actionProfile.join(',')) ?? null
}

// ============================================================================
// Classic Bayesian Games
// ============================================================================

export function simpleBayesianGame(): BayesianGame {
  const typeSpaces = [
    createTypeSpace('Player1', ['Strong', 'Weak'], [0.5, 0.5]),
    createTypeSpace('Player2', ['Strong', 'Weak'], [0.5, 0.5]),
  ]
  const strategies = new Map<string, string[]>()
  strategies.set('Player1', ['Fight', 'Retreat'])
  strategies.set('Player2', ['Fight', 'Retreat'])

  return createBayesianGame(
    'SimpleBayesian',
    ['Player1', 'Player2'],
    typeSpaces,
    strategies,
    [
      { types: ['Strong', 'Strong'], actions: ['Fight', 'Fight'], payoff: [0, 0] },
      { types: ['Strong', 'Strong'], actions: ['Fight', 'Retreat'], payoff: [3, 0] },
      { types: ['Strong', 'Strong'], actions: ['Retreat', 'Fight'], payoff: [0, 3] },
      { types: ['Strong', 'Strong'], actions: ['Retreat', 'Retreat'], payoff: [1, 1] },
      { types: ['Strong', 'Weak'], actions: ['Fight', 'Fight'], payoff: [2, -2] },
      { types: ['Strong', 'Weak'], actions: ['Fight', 'Retreat'], payoff: [3, 0] },
      { types: ['Strong', 'Weak'], actions: ['Retreat', 'Fight'], payoff: [0, 2] },
      { types: ['Strong', 'Weak'], actions: ['Retreat', 'Retreat'], payoff: [1, 1] },
      { types: ['Weak', 'Strong'], actions: ['Fight', 'Fight'], payoff: [-2, 2] },
      { types: ['Weak', 'Strong'], actions: ['Fight', 'Retreat'], payoff: [3, 0] },
      { types: ['Weak', 'Strong'], actions: ['Retreat', 'Fight'], payoff: [0, 3] },
      { types: ['Weak', 'Strong'], actions: ['Retreat', 'Retreat'], payoff: [1, 1] },
      { types: ['Weak', 'Weak'], actions: ['Fight', 'Fight'], payoff: [-1, -1] },
      { types: ['Weak', 'Weak'], actions: ['Fight', 'Retreat'], payoff: [3, 0] },
      { types: ['Weak', 'Weak'], actions: ['Retreat', 'Fight'], payoff: [0, 3] },
      { types: ['Weak', 'Weak'], actions: ['Retreat', 'Retreat'], payoff: [1, 1] },
    ]
  )
}

export function firstPriceAuction(numBidders: number, maxValue: number): BayesianGame {
  const players = Array.from({ length: numBidders }, (_, i) => `Bidder${i + 1}`)
  const types = Array.from({ length: maxValue }, (_, i) => `V${i + 1}`)

  const typeSpaces = players.map(p =>
    createTypeSpace(p, types, types.map(() => 1 / maxValue))
  )

  const strategies = new Map<string, string[]>()
  const bidStrategies = Array.from({ length: maxValue }, (_, i) => `B${i + 1}`)
  for (const p of players) {
    strategies.set(p, bidStrategies)
  }

  const payoffEntries: { types: string[]; actions: string[]; payoff: number[] }[] = []

  function generateProfiles(
    idx: number,
    currentTypes: string[],
    currentActions: string[]
  ): void {
    if (idx === numBidders) {
      const payoff = new Array(numBidders).fill(0)
      const values = currentTypes.map(t => parseInt(t.slice(1)))
      const bids = currentActions.map(a => parseInt(a.slice(1)))
      const maxBid = Math.max(...bids)
      const winners = bids.reduce((acc: number[], b, i) => b === maxBid ? [...acc, i] : acc, [])
      for (const w of winners) {
        payoff[w] = (values[w] - maxBid) / winners.length
      }
      payoffEntries.push({
        types: [...currentTypes],
        actions: [...currentActions],
        payoff,
      })
      return
    }
    for (const t of types) {
      for (const a of bidStrategies) {
        currentTypes[idx] = t
        currentActions[idx] = a
        generateProfiles(idx + 1, currentTypes, currentActions)
      }
    }
  }

  if (numBidders <= 2 && maxValue <= 3) {
    generateProfiles(0, [], [])
  }

  return createBayesianGame(
    'FirstPriceAuction',
    players,
    typeSpaces,
    strategies,
    payoffEntries
  )
}

// ============================================================================
// Bayesian Strategies
// ============================================================================

export type BayesianStrategy = Map<string, string>

export function createBayesianStrategy(mappings: [string, string][]): BayesianStrategy {
  return new Map(mappings)
}

export function getStrategyAction(strategy: BayesianStrategy, type: string): string | undefined {
  return strategy.get(type)
}

/** Generate all pure strategies for a player */
export function generateAllPureStrategies(
  typeSpace: TypeSpace,
  actions: string[]
): BayesianStrategy[] {
  const results: BayesianStrategy[] = []

  function generate(idx: number, current: [string, string][]): void {
    if (idx === typeSpace.types.length) {
      results.push(createBayesianStrategy(current))
      return
    }
    for (const action of actions) {
      generate(idx + 1, [...current, [typeSpace.types[idx], action]])
    }
  }

  generate(0, [])
  return results
}

// ============================================================================
// Expected Utility
// ============================================================================

/** Compute expected utility for a player given their type, all strategies */
export function expectedUtility(
  game: BayesianGame,
  playerIdx: number,
  playerType: string,
  allStrategies: BayesianStrategy[]
): number {
  const opponentIdx = (playerIdx + 1) % game.players.length ?? 1
  const opponentTS = game.typeSpaces[opponentIdx]
  let eu = 0

  for (let oi = 0; oi < opponentTS.types.length; oi++) {
    const oppType = opponentTS.types[oi]
    const oppProb = opponentTS.probabilities[oi]
    const oppAction = allStrategies[opponentIdx]?.get(oppType)
    const playerAction = allStrategies[playerIdx]?.get(playerType)

    if (oppAction !== undefined && playerAction !== undefined) {
      const typeProfile = playerIdx === 0
        ? [playerType, oppType]
        : [oppType, playerType]
      const actionProfile = playerIdx === 0
        ? [playerAction, oppAction]
        : [oppAction, playerAction]

      const payoff = getBayesianPayoff(game, typeProfile, actionProfile)
      if (payoff) {
        eu += oppProb * payoff[playerIdx]
      }
    }
  }

  return eu
}

/** Compute ex-ante expected utility (averaged over own types) */
export function exAnteExpectedUtility(
  game: BayesianGame,
  playerIdx: number,
  allStrategies: BayesianStrategy[]
): number {
  const ts = game.typeSpaces[playerIdx]
  let eu = 0
  for (let i = 0; i < ts.types.length; i++) {
    eu += ts.probabilities[i] * expectedUtility(game, playerIdx, ts.types[i], allStrategies)
  }
  return eu
}

// ============================================================================
// Bayes-Nash Equilibrium
// ============================================================================

/**
 * Find all pure-strategy Bayes-Nash equilibria.
 * A profile of strategies is a BNE if no player wants to deviate for any type.
 */
export function findPureBayesNashEquilibria(
  game: BayesianGame
): BayesianStrategy[][] {
  const numPlayers = game.players.length
  if (numPlayers !== 2) return []

  const strategies0 = generateAllPureStrategies(
    game.typeSpaces[0],
    game.strategies.get(game.players[0])!
  )
  const strategies1 = generateAllPureStrategies(
    game.typeSpaces[1],
    game.strategies.get(game.players[1])!
  )

  const equilibria: BayesianStrategy[][] = []

  for (const s0 of strategies0) {
    for (const s1 of strategies1) {
      const allStrats = [s0, s1]
      let isBNE = true

      // Check player 0 has no profitable deviation for each type
      for (const type0 of game.typeSpaces[0].types) {
        const currentEU = expectedUtility(game, 0, type0, allStrats)
        for (const altAction of game.strategies.get(game.players[0])!) {
          const altStrat = new Map(s0)
          altStrat.set(type0, altAction)
          const altEU = expectedUtility(game, 0, type0, [altStrat, s1])
          if (altEU > currentEU + 1e-10) {
            isBNE = false
            break
          }
        }
        if (!isBNE) break
      }

      if (!isBNE) continue

      // Check player 1 has no profitable deviation for each type
      for (const type1 of game.typeSpaces[1].types) {
        const currentEU = expectedUtility(game, 1, type1, allStrats)
        for (const altAction of game.strategies.get(game.players[1])!) {
          const altStrat = new Map(s1)
          altStrat.set(type1, altAction)
          const altEU = expectedUtility(game, 1, type1, [s0, altStrat])
          if (altEU > currentEU + 1e-10) {
            isBNE = false
            break
          }
        }
        if (!isBNE) break
      }

      if (isBNE) {
        equilibria.push([s0, s1])
      }
    }
  }

  return equilibria
}

// ============================================================================
// Information Sets
// ============================================================================

export interface InformationSet {
  player: number
  type: string
  typeProfiles: string[][]
  probabilities: number[]
}

/** Compute information sets for a player */
export function computeInformationSets(
  game: BayesianGame,
  playerIdx: number
): InformationSet[] {
  const ts = game.typeSpaces[playerIdx]
  const infoSets: InformationSet[] = []

  for (const type of ts.types) {
    const typeProfiles: string[][] = []
    const probabilities: number[] = []

    // Generate all type profiles consistent with this player's type
    function generate(idx: number, current: string[], prob: number): void {
      if (idx === game.typeSpaces.length) {
        typeProfiles.push([...current])
        probabilities.push(prob)
        return
      }
      if (idx === playerIdx) {
        current[idx] = type
        generate(idx + 1, current, prob)
      } else {
        const otherTS = game.typeSpaces[idx]
        for (let i = 0; i < otherTS.types.length; i++) {
          current[idx] = otherTS.types[i]
          generate(idx + 1, current, prob * otherTS.probabilities[i])
        }
      }
    }

    generate(0, [], 1)
    // Normalize probabilities
    const total = probabilities.reduce((a, b) => a + b, 0)
    if (total > 0) {
      for (let i = 0; i < probabilities.length; i++) {
        probabilities[i] /= total
      }
    }

    infoSets.push({
      player: playerIdx,
      type,
      typeProfiles,
      probabilities,
    })
  }

  return infoSets
}

// ============================================================================
// Value of Information
// ============================================================================

/** Compute the value of information for a player */
export function valueOfInformation(
  game: BayesianGame,
  playerIdx: number,
  strategiesWithInfo: BayesianStrategy[],
  strategiesWithoutInfo: BayesianStrategy[]
): number {
  const euWithInfo = exAnteExpectedUtility(game, playerIdx, strategiesWithInfo)
  const euWithoutInfo = exAnteExpectedUtility(game, playerIdx, strategiesWithoutInfo)
  return euWithInfo - euWithoutInfo
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runBayesianGamesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Type space creation
  {
    const ts = createTypeSpace('Player1', ['High', 'Low'], [0.6, 0.4])
    results.push({
      name: 'type_space_creation',
      result: ts.types.length === 2 && Math.abs(ts.probabilities[0] - 0.6) < 1e-10
    })
  }

  // 2. Type probability
  {
    const ts = createTypeSpace('P1', ['A', 'B', 'C'], [0.2, 0.3, 0.5])
    results.push({
      name: 'type_probability',
      result: Math.abs(typeProbability(ts, 'B') - 0.3) < 1e-10 && typeProbability(ts, 'X') === 0
    })
  }

  // 3. Valid type check
  {
    const ts = createTypeSpace('P1', ['High', 'Low'], [0.5, 0.5])
    results.push({
      name: 'valid_type_check',
      result: isValidType(ts, 'High') && !isValidType(ts, 'Medium')
    })
  }

  // 4. Simple Bayesian game payoff
  {
    const game = simpleBayesianGame()
    const payoff = getBayesianPayoff(game, ['Strong', 'Weak'], ['Fight', 'Fight'])
    results.push({
      name: 'bayesian_payoff',
      result: payoff !== null && payoff[0] === 2 && payoff[1] === -2
    })
  }

  // 5. Bayesian strategy creation
  {
    const strat = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    results.push({
      name: 'bayesian_strategy',
      result: getStrategyAction(strat, 'Strong') === 'Fight' &&
              getStrategyAction(strat, 'Weak') === 'Retreat'
    })
  }

  // 6. Expected utility computation
  {
    const game = simpleBayesianGame()
    const s0 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    const s1 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    const eu = expectedUtility(game, 0, 'Strong', [s0, s1])
    results.push({
      name: 'expected_utility',
      result: typeof eu === 'number' && !isNaN(eu)
    })
  }

  // 7. Information sets
  {
    const game = simpleBayesianGame()
    const infoSets = computeInformationSets(game, 0)
    results.push({
      name: 'information_sets',
      result: infoSets.length === 2
    })
  }

  // 8. BNE existence
  {
    const game = simpleBayesianGame()
    const bne = findPureBayesNashEquilibria(game)
    results.push({
      name: 'bne_existence',
      result: bne.length >= 1
    })
  }

  // 9. Ex ante expected utility
  {
    const game = simpleBayesianGame()
    const s0 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    const s1 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    const eu = exAnteExpectedUtility(game, 0, [s0, s1])
    results.push({
      name: 'ex_ante_expected_utility',
      result: typeof eu === 'number' && !isNaN(eu)
    })
  }

  // 10. Game construction
  {
    const game = simpleBayesianGame()
    results.push({
      name: 'game_construction',
      result: game.players.length === 2 && game.typeSpaces.length === 2
    })
  }

  // 11. Strategy generation
  {
    const ts = createTypeSpace('P1', ['A', 'B'], [0.5, 0.5])
    const strats = generateAllPureStrategies(ts, ['X', 'Y'])
    results.push({
      name: 'strategy_generation',
      result: strats.length === 4
    })
  }

  // 12. Type space validation
  {
    let error = false
    try {
      createTypeSpace('P1', ['A', 'B'], [0.5, 0.3])
    } catch {
      error = true
    }
    results.push({
      name: 'type_space_validation',
      result: error
    })
  }

  // 13. First price auction creation
  {
    const auction = firstPriceAuction(2, 2)
    results.push({
      name: 'first_price_auction',
      result: auction.players.length === 2
    })
  }

  // 14. Information set probabilities sum correctly
  {
    const game = simpleBayesianGame()
    const infoSets = computeInformationSets(game, 0)
    const allSumCorrect = infoSets.every(is => {
      const sum = is.probabilities.reduce((a, b) => a + b, 0)
      return Math.abs(sum - 1) < 1e-10
    })
    results.push({
      name: 'info_set_probabilities',
      result: allSumCorrect
    })
  }

  // 15. Multiple BNE can exist
  {
    const typeSpaces = [
      createTypeSpace('P1', ['T1'], [1]),
      createTypeSpace('P2', ['T1'], [1]),
    ]
    const strategies = new Map<string, string[]>()
    strategies.set('P1', ['A', 'B'])
    strategies.set('P2', ['A', 'B'])
    const game = createBayesianGame(
      'Coordination',
      ['P1', 'P2'],
      typeSpaces,
      strategies,
      [
        { types: ['T1', 'T1'], actions: ['A', 'A'], payoff: [2, 2] },
        { types: ['T1', 'T1'], actions: ['A', 'B'], payoff: [0, 0] },
        { types: ['T1', 'T1'], actions: ['B', 'A'], payoff: [0, 0] },
        { types: ['T1', 'T1'], actions: ['B', 'B'], payoff: [1, 1] },
      ]
    )
    const bne = findPureBayesNashEquilibria(game)
    results.push({
      name: 'multiple_bne',
      result: bne.length === 2
    })
  }

  // 16. Value of information
  {
    const game = simpleBayesianGame()
    const informed = [
      createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']]),
      createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']]),
    ]
    const uninformed = [
      createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Fight']]),
      createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Fight']]),
    ]
    const voi = valueOfInformation(game, 0, informed, uninformed)
    results.push({
      name: 'value_of_information',
      result: typeof voi === 'number' && !isNaN(voi)
    })
  }

  // 17. Expected utility specific values
  {
    const game = simpleBayesianGame()
    const s0 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Fight']])
    const s1 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    // Player 0 Strong, opponent Fight/Retreat with 0.5/0.5
    // EU = 0.5 * payoff(Strong,Strong;Fight,Fight) + 0.5 * payoff(Strong,Weak;Fight,Retreat)
    //    = 0.5 * 0 + 0.5 * 3 = 1.5
    const eu = expectedUtility(game, 0, 'Strong', [s0, s1])
    results.push({
      name: 'eu_specific_values',
      result: Math.abs(eu - 1.5) < 1e-10
    })
  }

  // 18. Environment check
  {
    const env = createBayesianGamesEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('BayesianGame') && env.has('Type') && env.has('Belief') && env.has('BayesNashEquilibrium')
    })
  }

  return results
}
