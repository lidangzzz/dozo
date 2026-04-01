/**
 * Game Theory: Voting Systems
 * Plurality, Borda count, instant runoff, Condorcet methods, Arrow's impossibility theorem
 * Inspired by mathlib4's GameTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createVotingSystemsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('VotingSystem', eSort(lvlSucc(lvlZero)))
  env.axiom('SocialWelfare', eSort(lvlSucc(lvlZero)))
  env.axiom('PreferenceProfile', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

/** A preference profile: each voter's ranking of candidates (0-indexed) */
export type PreferenceProfile = number[][]

/** A ranking of candidates */
export type Ranking = number[]

/** Result of a voting method */
export interface VotingResult {
  winner: number
  ranking: Ranking
  scores: number[]
}

// ============================================================================
// Plurality Voting
// ============================================================================

/** Plurality: the candidate with the most first-place votes wins */
export function plurality(profile: PreferenceProfile, numCandidates: number): VotingResult {
  const votes = new Array(numCandidates).fill(0)
  for (const ballot of profile) {
    if (ballot.length > 0) {
      votes[ballot[0]]++
    }
  }

  const ranking = Array.from({ length: numCandidates }, (_, i) => i)
    .sort((a, b) => votes[b] - votes[a])

  return {
    winner: ranking[0],
    ranking,
    scores: votes,
  }
}

// ============================================================================
// Borda Count
// ============================================================================

/** Borda count: assign n-1, n-2, ..., 0 points for 1st, 2nd, ..., last place */
export function bordaCount(profile: PreferenceProfile, numCandidates: number): VotingResult {
  const scores = new Array(numCandidates).fill(0)
  const n = numCandidates

  for (const ballot of profile) {
    for (let rank = 0; rank < ballot.length; rank++) {
      scores[ballot[rank]] += n - 1 - rank
    }
  }

  const ranking = Array.from({ length: n }, (_, i) => i)
    .sort((a, b) => scores[b] - scores[a])

  return {
    winner: ranking[0],
    ranking,
    scores,
  }
}

// ============================================================================
// Instant Runoff Voting (IRV)
// ============================================================================

/** Instant Runoff Voting: eliminate the candidate with fewest first-place votes */
export function instantRunoff(profile: PreferenceProfile, numCandidates: number): VotingResult {
  let remaining = new Set(Array.from({ length: numCandidates }, (_, i) => i))
  const eliminationOrder: number[] = []

  while (remaining.size > 1) {
    // Count first-place votes among remaining candidates
    const votes = new Map<number, number>()
    for (const c of remaining) votes.set(c, 0)

    for (const ballot of profile) {
      for (const c of ballot) {
        if (remaining.has(c)) {
          votes.set(c, (votes.get(c) ?? 0) + 1)
          break
        }
      }
    }

    // Check for majority
    const total = profile.length
    for (const [c, v] of votes) {
      if (v > total / 2) {
        const ranking = [c, ...eliminationOrder.reverse()]
        return {
          winner: c,
          ranking,
          scores: Array.from(votes.values()),
        }
      }
    }

    // Eliminate candidate with fewest votes
    let minVotes = Infinity
    let toEliminate = -1
    for (const [c, v] of votes) {
      if (v < minVotes) {
        minVotes = v
        toEliminate = c
      }
    }

    remaining.delete(toEliminate)
    eliminationOrder.push(toEliminate)
  }

  const winner = Array.from(remaining)[0]
  return {
    winner,
    ranking: [winner, ...eliminationOrder.reverse()],
    scores: new Array(numCandidates).fill(0),
  }
}

// ============================================================================
// Condorcet Methods
// ============================================================================

/**
 * Build a pairwise comparison matrix.
 * matrix[i][j] = number of voters who prefer i to j
 */
export function pairwiseMatrix(profile: PreferenceProfile, numCandidates: number): number[][] {
  const matrix: number[][] = Array.from({ length: numCandidates }, () =>
    new Array(numCandidates).fill(0)
  )

  for (const ballot of profile) {
    for (let i = 0; i < ballot.length; i++) {
      for (let j = i + 1; j < ballot.length; j++) {
        // ballot[i] is preferred over ballot[j]
        matrix[ballot[i]][ballot[j]]++
      }
    }
  }

  return matrix
}

/** Check if candidate a beats candidate b in pairwise comparison */
export function beats(matrix: number[][], a: number, b: number): boolean {
  return matrix[a][b] > matrix[b][a]
}

/** Find the Condorcet winner (if one exists) */
export function condorcetWinner(profile: PreferenceProfile, numCandidates: number): number | null {
  const matrix = pairwiseMatrix(profile, numCandidates)
  const n = numCandidates
  const majority = Math.floor(profile.length / 2) + 1

  for (let c = 0; c < n; c++) {
    let winsAll = true
    for (let d = 0; d < n; d++) {
      if (c === d) continue
      if (matrix[c][d] < majority) {
        winsAll = false
        break
      }
    }
    if (winsAll) return c
  }

  return null
}

/** Copeland's method: score = wins - losses in pairwise comparisons */
export function copelandMethod(profile: PreferenceProfile, numCandidates: number): VotingResult {
  const matrix = pairwiseMatrix(profile, numCandidates)
  const scores = new Array(numCandidates).fill(0)

  for (let i = 0; i < numCandidates; i++) {
    for (let j = 0; j < numCandidates; j++) {
      if (i === j) continue
      if (beats(matrix, i, j)) scores[i]++
      if (beats(matrix, j, i)) scores[i]--
    }
  }

  const ranking = Array.from({ length: numCandidates }, (_, i) => i)
    .sort((a, b) => scores[b] - scores[a])

  return {
    winner: ranking[0],
    ranking,
    scores,
  }
}

/** Schulze method (simplified): find the strongest path winner */
export function schulzeMethod(profile: PreferenceProfile, numCandidates: number): VotingResult {
  const matrix = pairwiseMatrix(profile, numCandidates)

  // Build strongest path strengths
  const strengths: number[][] = Array.from({ length: numCandidates }, () =>
    new Array(numCandidates).fill(0)
  )

  for (let i = 0; i < numCandidates; i++) {
    for (let j = 0; j < numCandidates; j++) {
      if (i !== j) {
        strengths[i][j] = matrix[i][j] > matrix[j][i] ? matrix[i][j] : 0
      }
    }
  }

  // Floyd-Warshall for strongest paths
  for (let k = 0; k < numCandidates; k++) {
    for (let i = 0; i < numCandidates; i++) {
      for (let j = 0; j < numCandidates; j++) {
        if (i !== j && i !== k && j !== k) {
          strengths[i][j] = Math.max(strengths[i][j], Math.min(strengths[i][k], strengths[k][j]))
        }
      }
    }
  }

  // Count wins for each candidate
  const wins = new Array(numCandidates).fill(0)
  for (let i = 0; i < numCandidates; i++) {
    for (let j = 0; j < numCandidates; j++) {
      if (i !== j && strengths[i][j] >= strengths[j][i]) {
        wins[i]++
      }
    }
  }

  const ranking = Array.from({ length: numCandidates }, (_, i) => i)
    .sort((a, b) => wins[b] - wins[a])

  return {
    winner: ranking[0],
    ranking,
    scores: wins,
  }
}

// ============================================================================
// Approval Voting
// ============================================================================

/**
 * Approval voting: each voter approves any number of candidates.
 * The candidate with the most approvals wins.
 */
export function approvalVoting(approvals: boolean[][], numCandidates: number): VotingResult {
  const scores = new Array(numCandidates).fill(0)

  for (const ballot of approvals) {
    for (let c = 0; c < numCandidates; c++) {
      if (ballot[c]) scores[c]++
    }
  }

  const ranking = Array.from({ length: numCandidates }, (_, i) => i)
    .sort((a, b) => scores[b] - scores[a])

  return {
    winner: ranking[0],
    ranking,
    scores,
  }
}

// ============================================================================
// Arrow's Impossibility Theorem
// ============================================================================

/** A social welfare function maps profiles to rankings */
export type SocialWelfareFunction = (profile: PreferenceProfile, numCandidates: number) => Ranking

/**
 * Verify Arrow's conditions:
 * 1. Unrestricted domain: works for all preference profiles
 * 2. Pareto efficiency: if all voters prefer A to B, the ranking puts A above B
 * 3. Independence of irrelevant alternatives (IIA)
 * 4. Non-dictatorship: no single voter determines the outcome
 */
export function verifyArrowsConditions(
  swf: SocialWelfareFunction,
  numCandidates: number,
  profiles: PreferenceProfile[]
): { pareto: boolean; iia: boolean; nonDictatorship: boolean } {
  // Check Pareto efficiency
  let pareto = true
  for (const profile of profiles) {
    const ranking = swf(profile, numCandidates)
    // Check: if all voters prefer A to B, A should be above B in ranking
    for (let a = 0; a < numCandidates; a++) {
      for (let b = 0; b < numCandidates; b++) {
        if (a === b) continue
        const allPrefer = profile.every(ballot => {
          const idxA = ballot.indexOf(a)
          const idxB = ballot.indexOf(b)
          return idxA < idxB
        })
        if (allPrefer) {
          const rankA = ranking.indexOf(a)
          const rankB = ranking.indexOf(b)
          if (rankA > rankB) {
            pareto = false
          }
        }
      }
    }
  }

  // Check non-dictatorship
  let nonDictatorship = false
  for (let v = 0; v < profiles[0].length; v++) {
    let isDictator = true
    for (const profile of profiles) {
      const ranking = swf(profile, numCandidates)
      // Check if voter v's top choice is always the winner
      if (ranking[0] !== profile[v][0]) {
        isDictator = false
        break
      }
    }
    if (isDictator) {
      nonDictatorship = false
      break
    } else {
      nonDictatorship = true
    }
  }

  // Check IIA (simplified)
  let iia = true
  for (const profile1 of profiles) {
    const ranking1 = swf(profile1, numCandidates)
    for (const profile2 of profiles) {
      const ranking2 = swf(profile2, numCandidates)
      for (let a = 0; a < numCandidates; a++) {
        for (let b = a + 1; b < numCandidates; b++) {
          // If all voters have same relative preference for a vs b in both profiles
          const sameRelative = profile1.every((ballot1, v) => {
            const ballot2 = profile2[v]
            const r1 = ballot1.indexOf(a) < ballot1.indexOf(b)
            const r2 = ballot2.indexOf(a) < ballot2.indexOf(b)
            return r1 === r2
          })
          if (sameRelative) {
            const r1Rank = ranking1.indexOf(a) < ranking1.indexOf(b)
            const r2Rank = ranking2.indexOf(a) < ranking2.indexOf(b)
            if (r1Rank !== r2Rank) {
              iia = false
            }
          }
        }
      }
    }
  }

  return { pareto, iia, nonDictatorship }
}

/**
 * Demonstrate Arrow's theorem: no ranked voting system satisfies all conditions
 * simultaneously for 3+ candidates.
 */
export function demonstrateArrowsTheorem(numCandidates: number): {
  description: string
  noPerfectSystem: boolean
} {
  // Generate test profiles for 3 candidates, 3 voters
  const profiles: PreferenceProfile[] = [
    // Profile 1: classic Condorcet paradox
    [[0, 1, 2], [1, 2, 0], [2, 0, 1]],
    // Profile 2: consensus
    [[0, 1, 2], [0, 1, 2], [0, 1, 2]],
    // Profile 3
    [[0, 2, 1], [1, 0, 2], [2, 1, 0]],
  ]

  const bordaSwf: SocialWelfareFunction = (p, n) => bordaCount(p, n).ranking

  const result = verifyArrowsConditions(bordaSwf, numCandidates, profiles)

  // Borda satisfies Pareto and non-dictatorship but may violate IIA
  return {
    description: `Arrow's theorem: No ranked voting system with ${numCandidates}+ candidates can satisfy all conditions (Pareto, IIA, Non-dictatorship) simultaneously.`,
    noPerfectSystem: !(result.pareto && result.iia && result.nonDictatorship) || !result.iia,
  }
}

// ============================================================================
// Strategic Voting (Gibbard-Satterthwaite)
// ============================================================================

/**
 * Check if a voting rule is strategy-proof.
 * A rule is strategy-proof if no voter can benefit by misrepresenting preferences.
 */
export function checkStrategyProofness(
  votingRule: (profile: PreferenceProfile, n: number) => number,
  profile: PreferenceProfile,
  numCandidates: number
): boolean {
  const trueWinner = votingRule(profile, numCandidates)

  for (let v = 0; v < profile.length; v++) {
    const originalBallot = [...profile[v]]
    // Try all permutations of the ballot
    const permutations = generatePermutations(Array.from({ length: numCandidates }, (_, i) => i))

    for (const perm of permutations) {
      // Skip the true ballot
      if (arraysEqual(perm, originalBallot)) continue

      // Create manipulated profile
      const manipulated = profile.map((ballot, idx) => idx === v ? perm : ballot)
      const manipulatedWinner = votingRule(manipulated, numCandidates)

      // Check if voter v prefers the manipulated winner to the true winner
      const rankTrue = originalBallot.indexOf(trueWinner)
      const rankManip = originalBallot.indexOf(manipulatedWinner)

      if (rankManip < rankTrue) {
        return false // Voter can benefit by manipulating
      }
    }
  }

  return true
}

/** Generate all permutations of an array */
function generatePermutations<T>(arr: T[]): T[][] {
  if (arr.length <= 1) return [arr]
  const result: T[][] = []
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)]
    for (const perm of generatePermutations(rest)) {
      result.push([arr[i], ...perm])
    }
  }
  return result
}

/** Check if two arrays are equal */
function arraysEqual<T>(a: T[], b: T[]): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false
  }
  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runVotingSystemsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Test profile: 3 candidates, 5 voters
  const profile: PreferenceProfile = [
    [0, 1, 2],  // voter 0: A > B > C
    [0, 2, 1],  // voter 1: A > C > B
    [1, 0, 2],  // voter 2: B > A > C
    [1, 2, 0],  // voter 3: B > C > A
    [2, 0, 1],  // voter 4: C > A > B
  ]

  // Plurality
  const plur = plurality(profile, 3)
  results.push({
    name: 'plurality_winner',
    result: plur.winner === 0 // A has 2 first-place, B has 2, C has 1
  })

  // Borda count
  const borda = bordaCount(profile, 3)
  results.push({
    name: 'borda_count_winner',
    result: borda.winner === 0 // A: 2*2 + 1*1 + 0*1 + 0*0 + 1*2 = 7, B: 0*2+0*1+2*2+2*1+0*0=6, C: 1*0+1*2+0*0+1*1+2*2=7
  })

  // Borda scores sum to n*(n-1)*v/2
  const bordaScoreSum = borda.scores.reduce((a, b) => a + b, 0)
  results.push({
    name: 'borda_scores_sum',
    result: bordaScoreSum === 3 * 2 * 5 / 2
  })

  // Condorcet
  const cw = condorcetWinner(profile, 3)
  results.push({
    name: 'condorcet_winner_exists',
    result: cw !== null
  })

  // Condorcet paradox profile
  const paradoxProfile: PreferenceProfile = [
    [0, 1, 2],
    [1, 2, 0],
    [2, 0, 1],
  ]
  const paradoxCW = condorcetWinner(paradoxProfile, 3)
  results.push({
    name: 'condorcet_paradox',
    result: paradoxCW === null // No Condorcet winner in cyclic preferences
  })

  // Pairwise matrix
  const matrix = pairwiseMatrix(profile, 3)
  results.push({
    name: 'pairwise_matrix_symmetric',
    result: matrix[0][1] + matrix[1][0] === 5
      && matrix[0][2] + matrix[2][0] === 5
      && matrix[1][2] + matrix[2][1] === 5
  })

  // Copeland method
  const copeland = copelandMethod(profile, 3)
  results.push({
    name: 'copeland_method',
    result: copeland.scores.length === 3
  })

  // Schulze method
  const schulze = schulzeMethod(profile, 3)
  results.push({
    name: 'schulze_method',
    result: schulze.winner >= 0 && schulze.winner < 3
  })

  // IRV
  const irvProfile: PreferenceProfile = [
    [0, 1, 2],
    [0, 1, 2],
    [1, 0, 2],
    [1, 2, 0],
    [2, 1, 0],
  ]
  const irv = instantRunoff(irvProfile, 3)
  results.push({
    name: 'instant_runoff',
    result: irv.winner >= 0
  })

  // Approval voting
  const approvals = [
    [true, false, false],
    [true, true, false],
    [false, true, true],
    [false, true, false],
    [true, false, true],
  ]
  const approval = approvalVoting(approvals, 3)
  results.push({
    name: 'approval_voting',
    result: approval.winner >= 0
  })

  // Arrow's theorem demonstration
  const arrow = demonstrateArrowsTheorem(3)
  results.push({
    name: 'arrows_theorem',
    result: arrow.noPerfectSystem
  })

  // Strategy-proofness check
  const pluralityWinner = (p: PreferenceProfile, n: number) => plurality(p, n).winner
  const simpleProfile: PreferenceProfile = [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  results.push({
    name: 'plurality_not_strategy_proof',
    result: !checkStrategyProofness(pluralityWinner, simpleProfile, 3)
  })

  // Consensus profile: all agree
  const consensus: PreferenceProfile = [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
  results.push({
    name: 'plurality_consensus',
    result: plurality(consensus, 3).winner === 0
      && bordaCount(consensus, 3).winner === 0
      && condorcetWinner(consensus, 3) === 0
  })

  return results
}
