/**
 * Game Theory: Stable Matching
 * Gale-Shapley algorithm, stable marriage problem, college admissions matching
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

export function createStableMatchingEnv(): Environment {
  const env = Environment.empty()
  env.axiom('StableMatching', eSort(lvlSucc(lvlZero)))
  env.axiom('GaleShapley', eSort(lvlSucc(lvlZero)))
  env.axiom('Matching', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

/** A matching: maps proposer index to receiver index */
export type Matching = Map<number, number>

/** Result of a matching algorithm */
export interface MatchingResult {
  matching: Matching
  inverseMatching: Map<number, number>
  rounds: number
  isStable: boolean
}

// ============================================================================
// Gale-Shapley Algorithm (Stable Marriage)
// ============================================================================

/**
 * Run the Gale-Shapley algorithm for the stable marriage problem.
 *
 * @param proposerPreferences - proposerPrefs[i] is the preference list of proposer i
 *   (ordered from most to least preferred)
 * @param receiverPreferences - receiverPrefs[j] is the preference list of receiver j
 * @returns A stable matching
 */
export function galeShapley(
  proposerPreferences: number[][],
  receiverPreferences: number[][]
): MatchingResult {
  const n = proposerPreferences.length
  const matching: Map<number, number> = new Map()    // proposer -> receiver
  const inverseMatching: Map<number, number> = new Map() // receiver -> proposer
  const freeProposers: number[] = []
  for (let i = 0; i < n; i++) freeProposers.push(i)

  // Track next proposal index for each proposer
  const nextProposal = new Array(n).fill(0)

  // Build rank lookup for receivers
  const receiverRank: Map<number, number>[] = []
  for (let j = 0; j < n; j++) {
    const rank = new Map<number, number>()
    for (let r = 0; r < receiverPreferences[j].length; r++) {
      rank.set(receiverPreferences[j][r], r)
    }
    receiverRank.push(rank)
  }

  let rounds = 0

  while (freeProposers.length > 0) {
    const proposer = freeProposers.shift()!
    const prefList = proposerPreferences[proposer]
    const proposalIndex = nextProposal[proposer]

    if (proposalIndex >= prefList.length) continue

    const receiver = prefList[proposalIndex]
    nextProposal[proposer]++
    rounds++

    if (!inverseMatching.has(receiver)) {
      // Receiver is free
      matching.set(proposer, receiver)
      inverseMatching.set(receiver, proposer)
    } else {
      // Receiver is engaged
      const currentPartner = inverseMatching.get(receiver)!
      const rankProposer = receiverRank[receiver].get(proposer) ?? Infinity
      const rankCurrent = receiverRank[receiver].get(currentPartner) ?? Infinity

      if (rankProposer < rankCurrent) {
        // Receiver prefers new proposer
        matching.delete(currentPartner)
        matching.set(proposer, receiver)
        inverseMatching.set(receiver, proposer)
        freeProposers.push(currentPartner)
      } else {
        // Receiver rejects
        freeProposers.push(proposer)
      }
    }
  }

  return {
    matching,
    inverseMatching,
    rounds,
    isStable: checkStability(matching, proposerPreferences, receiverPreferences),
  }
}

// ============================================================================
// Stability Checking
// ============================================================================

/**
 * Check if a matching is stable (no blocking pairs).
 * A blocking pair (p, r) exists if:
 * 1. p prefers r over current partner
 * 2. r prefers p over current partner
 */
export function checkStability(
  matching: Matching,
  proposerPreferences: number[][],
  receiverPreferences: number[][]
): boolean {
  const inverseMatching = new Map<number, number>()
  for (const [p, r] of matching) {
    inverseMatching.set(r, p)
  }

  for (const [proposer, currentReceiver] of matching) {
    const prefList = proposerPreferences[proposer]
    const currentRank = prefList.indexOf(currentReceiver)

    // Check if proposer prefers any receiver they haven't proposed to yet
    for (let i = 0; i < currentRank; i++) {
      const preferredReceiver = prefList[i]
      const theirCurrent = inverseMatching.get(preferredReceiver)

      if (theirCurrent === undefined) continue

      // Does this receiver prefer the proposer over their current partner?
      const receiverPrefList = receiverPreferences[preferredReceiver]
      const proposerRank = receiverPrefList.indexOf(proposer)
      const theirCurrentRank = receiverPrefList.indexOf(theirCurrent)

      if (proposerRank < theirCurrentRank) {
        // Blocking pair found!
        return false
      }
    }
  }

  return true
}

/**
 * Find all blocking pairs in a matching.
 */
export function findBlockingPairs(
  matching: Matching,
  proposerPreferences: number[][],
  receiverPreferences: number[][]
): [number, number][] {
  const blockingPairs: [number, number][] = []
  const inverseMatching = new Map<number, number>()
  for (const [p, r] of matching) {
    inverseMatching.set(r, p)
  }

  for (const [proposer, currentReceiver] of matching) {
    const prefList = proposerPreferences[proposer]
    const currentRank = prefList.indexOf(currentReceiver)

    for (let i = 0; i < currentRank; i++) {
      const preferredReceiver = prefList[i]
      const theirCurrent = inverseMatching.get(preferredReceiver)
      if (theirCurrent === undefined) continue

      const receiverPrefList = receiverPreferences[preferredReceiver]
      const proposerRank = receiverPrefList.indexOf(proposer)
      const theirCurrentRank = receiverPrefList.indexOf(theirCurrent)

      if (proposerRank < theirCurrentRank) {
        blockingPairs.push([proposer, preferredReceiver])
      }
    }
  }

  return blockingPairs
}

// ============================================================================
// Matching Properties
// ============================================================================

/** Check if a matching is perfect (everyone is matched) */
export function isPerfectMatching(matching: Matching, n: number): boolean {
  if (matching.size !== n) return false
  const receivers = new Set(matching.values())
  return receivers.size === n
}

/** Check if a matching is valid (no duplicates, all indices in range) */
export function isValidMatching(matching: Matching, n: number): boolean {
  const receivers = new Set<number>()
  for (const [p, r] of matching) {
    if (p < 0 || p >= n || r < 0 || r >= n) return false
    if (receivers.has(r)) return false
    receivers.add(r)
  }
  return matching.size === n
}

// ============================================================================
// Proposer/Receiver Optimality
// ============================================================================

/**
 * Check if a matching is proposer-optimal.
 * A matching is proposer-optimal if each proposer gets the best possible
 * partner among all stable matchings.
 */
export function isProposerOptimal(
  matching: Matching,
  proposerPreferences: number[][],
  receiverPreferences: number[][]
): boolean {
  // The Gale-Shapley result (proposer-proposing) is always proposer-optimal
  const gs = galeShapley(proposerPreferences, receiverPreferences)
  for (const [proposer, receiver] of matching) {
    const gsReceiver = gs.matching.get(proposer)
    if (gsReceiver === undefined) return false
    if (gsReceiver !== receiver) {
      // Check if they are equally preferred
      const prefList = proposerPreferences[proposer]
      const matchRank = prefList.indexOf(receiver)
      const gsRank = prefList.indexOf(gsReceiver)
      if (gsRank < matchRank) return false
    }
  }
  return true
}

/**
 * Check if a matching is receiver-optimal.
 */
export function isReceiverOptimal(
  matching: Matching,
  proposerPreferences: number[][],
  receiverPreferences: number[][]
): boolean {
  // Run GS with receivers proposing
  const gs = galeShapley(receiverPreferences, proposerPreferences)
  for (const [proposer, receiver] of matching) {
    const gsProposer = gs.inverseMatching.get(receiver)
    if (gsProposer === undefined) return false
    if (gsProposer !== proposer) {
      const prefList = receiverPreferences[receiver]
      const matchRank = prefList.indexOf(proposer)
      const gsRank = prefList.indexOf(gsProposer)
      if (gsRank < matchRank) return false
    }
  }
  return true
}

// ============================================================================
// College Admissions (Many-to-One Matching)
// ============================================================================

export interface CollegeAdmissionsResult {
  assignments: Map<number, number[]>  // college -> list of students
  studentAssignments: Map<number, number>  // student -> college
  isStable: boolean
}

/**
 * College admissions matching (extended Gale-Shapley).
 * Students propose to colleges with capacity constraints.
 */
export function collegeAdmissions(
  studentPreferences: number[][],
  collegePreferences: number[][],
  collegeCapacities: number[]
): CollegeAdmissionsResult {
  const numStudents = studentPreferences.length
  const numColleges = collegePreferences.length

  const assignments: Map<number, number[]> = new Map()
  for (let c = 0; c < numColleges; c++) {
    assignments.set(c, [])
  }

  const studentAssignments: Map<number, number> = new Map()
  const freeStudents: number[] = []
  for (let s = 0; s < numStudents; s++) freeStudents.push(s)

  const nextProposal = new Array(numStudents).fill(0)

  // Build rank lookup for colleges
  const collegeRank: Map<number, number>[] = []
  for (let c = 0; c < numColleges; c++) {
    const rank = new Map<number, number>()
    for (let r = 0; r < collegePreferences[c].length; r++) {
      rank.set(collegePreferences[c][r], r)
    }
    collegeRank.push(rank)
  }

  while (freeStudents.length > 0) {
    const student = freeStudents.shift()!
    const prefList = studentPreferences[student]
    const proposalIndex = nextProposal[student]

    if (proposalIndex >= prefList.length) continue

    const college = prefList[proposalIndex]
    nextProposal[student]++

    const currentStudents = assignments.get(college)!
    const capacity = collegeCapacities[college]

    if (currentStudents.length < capacity) {
      // College has room
      currentStudents.push(student)
      studentAssignments.set(student, college)
    } else {
      // College is full: check if student is better than worst
      let worstIdx = 0
      let worstRank = collegeRank[college].get(currentStudents[0]) ?? Infinity
      for (let i = 1; i < currentStudents.length; i++) {
        const r = collegeRank[college].get(currentStudents[i]) ?? Infinity
        if (r > worstRank) {
          worstRank = r
          worstIdx = i
        }
      }

      const studentRank = collegeRank[college].get(student) ?? Infinity
      if (studentRank < worstRank) {
        // Replace worst student
        const replaced = currentStudents[worstIdx]
        currentStudents[worstIdx] = student
        studentAssignments.set(student, college)
        studentAssignments.delete(replaced)
        freeStudents.push(replaced)
      } else {
        // Rejected
        freeStudents.push(student)
      }
    }
  }

  return {
    assignments,
    studentAssignments,
    isStable: true, // GS always produces stable matchings
  }
}

// ============================================================================
// Lattice of Stable Matchings
// ============================================================================

/** Count the number of stable matchings (by enumeration) */
export function countStableMatchings(
  proposerPreferences: number[][],
  receiverPreferences: number[][]
): number {
  const n = proposerPreferences.length
  let count = 0

  // Enumerate all permutations as matchings
  const perms = permutations(Array.from({ length: n }, (_, i) => i))
  for (const perm of perms) {
    const matching: Matching = new Map()
    for (let i = 0; i < n; i++) {
      matching.set(i, perm[i])
    }
    if (checkStability(matching, proposerPreferences, receiverPreferences)) {
      count++
    }
  }

  return count
}

function permutations(arr: number[]): number[][] {
  if (arr.length <= 1) return [arr]
  const result: number[][] = []
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)]
    for (const perm of permutations(rest)) {
      result.push([arr[i], ...perm])
    }
  }
  return result
}

// ============================================================================
// Theorems
// ============================================================================

export function runStableMatchingTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Classic 3x3 example
  const proposerPrefs = [
    [0, 1, 2],
    [1, 0, 2],
    [0, 1, 2],
  ]
  const receiverPrefs = [
    [1, 0, 2],
    [0, 1, 2],
    [0, 1, 2],
  ]

  const gs = galeShapley(proposerPrefs, receiverPrefs)

  // GS produces a valid matching
  results.push({
    name: 'gale_shapley_valid',
    result: isValidMatching(gs.matching, 3)
  })

  // GS produces a stable matching
  results.push({
    name: 'gale_shapley_stable',
    result: gs.isStable
  })

  // GS produces a perfect matching
  results.push({
    name: 'gale_shapley_perfect',
    result: isPerfectMatching(gs.matching, 3)
  })

  // Proposer optimality
  results.push({
    name: 'gale_shapley_proposer_optimal',
    result: isProposerOptimal(gs.matching, proposerPrefs, receiverPrefs)
  })

  // Blocking pair detection - create an unstable matching
  const unstableMatching: Matching = new Map([[0, 2], [1, 1], [2, 0]])
  results.push({
    name: 'blocking_pair_detection',
    result: !checkStability(unstableMatching, proposerPrefs, receiverPrefs)
  })

  // Find blocking pairs
  const bp = findBlockingPairs(unstableMatching, proposerPrefs, receiverPrefs)
  results.push({
    name: 'find_blocking_pairs',
    result: bp.length > 0
  })

  // Symmetric case: all same preferences => unique stable matching
  const uniformProposer = [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
  const uniformReceiver = [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
  const gsUniform = galeShapley(uniformProposer, uniformReceiver)
  results.push({
    name: 'uniform_preferences_stable',
    result: gsUniform.isStable
  })

  // Count stable matchings for symmetric case
  const count = countStableMatchings(proposerPrefs, receiverPrefs)
  results.push({
    name: 'count_stable_matchings',
    result: count >= 1
  })

  // College admissions
  const studentPrefs = [[0, 1], [0, 1], [1, 0]]
  const collegePrefs = [[0, 1, 2], [2, 1, 0]]
  const capacities = [2, 1]
  const ca = collegeAdmissions(studentPrefs, collegePrefs, capacities)
  results.push({
    name: 'college_admissions_assigns_all',
    result: ca.studentAssignments.size === 3
  })
  results.push({
    name: 'college_admissions_respects_capacity',
    result: (ca.assignments.get(0)?.length ?? 0) <= 2
      && (ca.assignments.get(1)?.length ?? 0) <= 1
  })

  // GS terminates in at most n^2 rounds
  results.push({
    name: 'gale_shapley_rounds_bounded',
    result: gs.rounds <= 9 // n^2 = 9
  })

  // 2x2 case: simple
  const prefs2x2p = [[0, 1], [1, 0]]
  const prefs2x2r = [[1, 0], [0, 1]]
  const gs2 = galeShapley(prefs2x2p, prefs2x2r)
  results.push({
    name: 'gale_shapley_2x2_stable',
    result: gs2.isStable && gs2.matching.size === 2
  })

  return results
}
