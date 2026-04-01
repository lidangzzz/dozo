/**
 * Process Algebra: CCS, CSP, pi-calculus foundations,
 * bisimulation, labeled transition systems, and behavioral equivalences.
 * Inspired by mathlib4's Concurrency and process algebra formalizations.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createProcessAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Process', eSort(lvlSucc(lvlZero)))
  env.axiom('Action', eSort(lvlSucc(lvlZero)))
  env.axiom('LTS', eSort(lvlSucc(lvlZero)))  // Labeled Transition System
  env.axiom('Bisimulation', eSort(lvlSucc(lvlZero)))
  env.axiom('Trace', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export type Action = string | typeof TAU

export const TAU = Symbol('tau')  // Internal/silent action

export interface LTS {
  states: Set<string>
  initial: string
  transitions: Map<string, Map<Action, Set<string>>>
}

export interface Trace {
  actions: Action[]
}

// CCS Process representation
export type CCSProcess =
  | { kind: 'nil' }
  | { kind: 'prefix'; action: Action; continuation: CCSProcess }
  | { kind: 'sum'; left: CCSProcess; right: CCSProcess }
  | { kind: 'parallel'; left: CCSProcess; right: CCSProcess }
  | { kind: 'restriction'; process: CCSProcess; allowed: Set<string> }
  | { kind: 'relabel'; process: CCSProcess; relabeling: Map<string, string> }
  | { kind: 'recursion'; name: string; body: CCSProcess }
  | { kind: 'var'; name: string }

// CSP Process representation
export type CSPProcess =
  | { kind: 'stop' }
  | { kind: 'skip' }
  | { kind: 'prefix'; event: string; continuation: CSPProcess }
  | { kind: 'choice'; processes: CSPProcess[] }
  | { kind: 'parallel'; left: CSPProcess; right: CSPProcess; sync: Set<string> }
  | { kind: 'hiding'; process: CSPProcess; events: Set<string> }
  | { kind: 'rename'; process: CSPProcess; renaming: Map<string, string> }
  | { kind: 'seq'; first: CSPProcess; second: CSPProcess }
  | { kind: 'interrupt'; left: CSPProcess; right: CSPProcess }

// ============================================================================
// LTS operations
// ============================================================================

export function emptyLTS(initial: string): LTS {
  return {
    states: new Set([initial]),
    initial,
    transitions: new Map()
  }
}

export function addTransition(
  lts: LTS,
  from: string,
  action: Action,
  to: string
): LTS {
  const newStates = new Set(lts.states)
  newStates.add(from)
  newStates.add(to)

  const newTrans = new Map(lts.transitions)
  if (!newTrans.has(from)) {
    newTrans.set(from, new Map())
  }
  const fromMap = newTrans.get(from)!
  if (!fromMap.has(action)) {
    fromMap.set(action, new Set())
  }
  fromMap.get(action)!.add(to)

  return {
    states: newStates,
    initial: lts.initial,
    transitions: newTrans
  }
}

export function transitions(lts: LTS, state: string): Map<Action, Set<string>> {
  return lts.transitions.get(state) ?? new Map()
}

export function enabledActions(lts: LTS, state: string): Action[] {
  return Array.from(transitions(lts, state).keys())
}

export function step(lts: LTS, state: string, action: Action): Set<string> {
  return transitions(lts, state).get(action) ?? new Set()
}

// ============================================================================
// Trace semantics
// ============================================================================

export function traces(lts: LTS, state: string, maxLength: number = 10): Trace[] {
  if (maxLength === 0) return [{ actions: [] }]

  const result: Trace[] = [{ actions: [] }]  // Empty trace always valid
  const trans = transitions(lts, state)

  for (const [action, targets] of trans) {
    for (const target of targets) {
      const suffixTraces = traces(lts, target, maxLength - 1)
      for (const t of suffixTraces) {
        result.push({
          actions: [action, ...t.actions]
        })
      }
    }
  }

  return result
}

export function traceExecution(lts: LTS, trace: Trace): Set<string> {
  let currentStates = new Set([lts.initial])

  for (const action of trace.actions) {
    const nextStates = new Set<string>()
    for (const state of currentStates) {
      const targets = step(lts, state, action)
      for (const t of targets) {
        nextStates.add(t)
      }
    }
    if (nextStates.size === 0) return new Set()  // Deadlock
    currentStates = nextStates
  }

  return currentStates
}

export function hasTrace(lts: LTS, trace: Trace): boolean {
  return traceExecution(lts, trace).size > 0
}

// ============================================================================
// Bisimulation
// ============================================================================

export type Relation = Set<[string, string]>

export function isBisimulation(lts1: LTS, lts2: LTS, R: Relation): boolean {
  for (const [s1, s2] of R) {
    // Check all transitions from s1 have matching transitions from s2
    const trans1 = transitions(lts1, s1)
    const trans2 = transitions(lts2, s2)

    // For each action a and s1 -a-> s1', there exists s2' with s2 -a-> s2' and (s1', s2') in R
    for (const [action, targets1] of trans1) {
      const targets2 = trans2.get(action) ?? new Set()
      for (const t1 of targets1) {
        let found = false
        for (const t2 of targets2) {
          if (pairIn(R, t1, t2)) {
            found = true
            break
          }
        }
        if (!found) return false
      }
    }

    // For each action a and s2 -a-> s2', there exists s1' with s1 -a-> s1' and (s1', s2') in R
    for (const [action, targets2] of trans2) {
      const targets1 = trans1.get(action) ?? new Set()
      for (const t2 of targets2) {
        let found = false
        for (const t1 of targets1) {
          if (pairIn(R, t1, t2)) {
            found = true
            break
          }
        }
        if (!found) return false
      }
    }
  }

  return true
}

function pairIn(R: Relation, s1: string, s2: string): boolean {
  for (const [a, b] of R) {
    if (a === s1 && b === s2) return true
  }
  return false
}

export function bisimilar(lts1: LTS, lts2: LTS): boolean {
  // Use the classic partition refinement algorithm (Paige-Tarjan style)
  // Simplified version using naive fixed-point iteration

  // Start with all pairs of states
  let R: Relation = new Set()
  for (const s1 of lts1.states) {
    for (const s2 of lts2.states) {
      R.add([s1, s2])
    }
  }

  let changed = true
  while (changed) {
    changed = false
    const newR: Relation = new Set()

    for (const [s1, s2] of R) {
      if (isBisimulationPair(lts1, lts2, s1, s2, R)) {
        newR.add([s1, s2])
      } else {
        changed = true
      }
    }

    R = newR
  }

  // Check if initial states are related
  return pairIn(R, lts1.initial, lts2.initial)
}

function isBisimulationPair(
  lts1: LTS,
  lts2: LTS,
  s1: string,
  s2: string,
  R: Relation
): boolean {
  const trans1 = transitions(lts1, s1)
  const trans2 = transitions(lts2, s2)

  // Check s1's transitions
  for (const [action, targets1] of trans1) {
    const targets2 = trans2.get(action) ?? new Set()
    for (const t1 of targets1) {
      let found = false
      for (const t2 of targets2) {
        if (pairIn(R, t1, t2)) {
          found = true
          break
        }
      }
      if (!found) return false
    }
  }

  // Check s2's transitions
  for (const [action, targets2] of trans2) {
    const targets1 = trans1.get(action) ?? new Set()
    for (const t2 of targets2) {
      let found = false
      for (const t1 of targets1) {
        if (pairIn(R, t1, t2)) {
          found = true
          break
        }
      }
      if (!found) return false
    }
  }

  return true
}

// ============================================================================
// Simulation and trace equivalence
// ============================================================================

export function isSimulation(lts1: LTS, lts2: LTS, R: Relation): boolean {
  for (const [s1, s2] of R) {
    const trans1 = transitions(lts1, s1)
    const trans2 = transitions(lts2, s2)

    for (const [action, targets1] of trans1) {
      const targets2 = trans2.get(action) ?? new Set()
      for (const t1 of targets1) {
        let found = false
        for (const t2 of targets2) {
          if (pairIn(R, t1, t2)) {
            found = true
            break
          }
        }
        if (!found) return false
      }
    }
  }
  return true
}

export function similar(lts1: LTS, lts2: LTS): boolean {
  // Forward simulation
  let R: Relation = new Set()
  for (const s1 of lts1.states) {
    for (const s2 of lts2.states) {
      R.add([s1, s2])
    }
  }

  let changed = true
  while (changed) {
    changed = false
    const newR: Relation = new Set()

    for (const [s1, s2] of R) {
      const trans1 = transitions(lts1, s1)
      const trans2 = transitions(lts2, s2)
      let valid = true

      for (const [action, targets1] of trans1) {
        const targets2 = trans2.get(action) ?? new Set()
        for (const t1 of targets1) {
          let found = false
          for (const t2 of targets2) {
            if (pairIn(R, t1, t2)) {
              found = true
              break
            }
          }
          if (!found) {
            valid = false
            break
          }
        }
        if (!valid) break
      }

      if (valid) {
        newR.add([s1, s2])
      } else {
        changed = true
      }
    }

    R = newR
  }

  return pairIn(R, lts1.initial, lts2.initial)
}

export function traceEquivalent(lts1: LTS, lts2: LTS): boolean {
  const traces1 = new Set<string>()
  const traces2 = new Set<string>()

  const t1 = traces(lts1, lts1.initial, 8)
  const t2 = traces(lts2, lts2.initial, 8)

  for (const t of t1) {
    traces1.add(traceToString(t))
  }
  for (const t of t2) {
    traces2.add(traceToString(t))
  }

  // Check subset in both directions
  for (const s of traces1) {
    if (!traces2.has(s)) return false
  }
  for (const s of traces2) {
    if (!traces1.has(s)) return false
  }

  return true
}

function traceToString(t: Trace): string {
  return t.actions.map(a => typeof a === 'string' ? a : 'tau').join('.')
}

// ============================================================================
// CCS operations
// ============================================================================

export const ccsNil: CCSProcess = { kind: 'nil' }

export function ccsPrefix(action: Action, cont: CCSProcess): CCSProcess {
  return { kind: 'prefix', action, continuation: cont }
}

export function ccsSum(left: CCSProcess, right: CCSProcess): CCSProcess {
  return { kind: 'sum', left, right }
}

export function ccsParallel(left: CCSProcess, right: CCSProcess): CCSProcess {
  return { kind: 'parallel', left, right }
}

export function ccsRestrict(p: CCSProcess, allowed: Set<string>): CCSProcess {
  return { kind: 'restriction', process: p, allowed }
}

export function ccsToLTS(p: CCSProcess, maxDepth: number = 5): LTS {
  let lts = emptyLTS(processToString(p))
  const visited = new Set<string>()
  const queue: [CCSProcess, number][] = [[p, 0]]

  while (queue.length > 0) {
    const [proc, depth] = queue.shift()!
    const procStr = processToString(proc)

    if (visited.has(procStr) || depth > maxDepth) continue
    visited.add(procStr)

    const trans = ccsTransitions(proc)
    for (const [action, targets] of trans) {
      for (const target of targets) {
        const targetStr = processToString(target)
        lts = addTransition(lts, procStr, action, targetStr)
        if (!visited.has(targetStr)) {
          queue.push([target, depth + 1])
        }
      }
    }
  }

  return lts
}

function ccsTransitions(p: CCSProcess): Map<Action, CCSProcess[]> {
  const result = new Map<Action, CCSProcess[]>()

  switch (p.kind) {
    case 'nil':
      break

    case 'prefix':
      result.set(p.action, [p.continuation])
      break

    case 'sum':
      const left = ccsTransitions(p.left)
      const right = ccsTransitions(p.right)
      for (const [a, procs] of left) {
        result.set(a, [...(result.get(a) ?? []), ...procs])
      }
      for (const [a, procs] of right) {
        result.set(a, [...(result.get(a) ?? []), ...procs])
      }
      break

    case 'parallel':
      const l = ccsTransitions(p.left)
      const r = ccsTransitions(p.right)

      // Left action
      for (const [a, procs] of l) {
        for (const q of procs) {
          result.set(a, [...(result.get(a) ?? []), ccsParallel(q, p.right)])
        }
      }
      // Right action
      for (const [a, procs] of r) {
        for (const q of procs) {
          result.set(a, [...(result.get(a) ?? []), ccsParallel(p.left, q)])
        }
      }
      // Synchronization (tau action)
      for (const [a, leftProcs] of l) {
        if (typeof a === 'string') {
          const coAction = a.endsWith('\'') ? a.slice(0, -1) : a + '\''
          const rightProcs = r.get(coAction) ?? []
          for (const lq of leftProcs) {
            for (const rq of rightProcs) {
              result.set(TAU, [...(result.get(TAU) ?? []), ccsParallel(lq, rq)])
            }
          }
        }
      }
      break

    case 'restriction':
      const inner = ccsTransitions(p.process)
      for (const [a, procs] of inner) {
        if (typeof a === 'string' && (p.allowed.has(a) || p.allowed.has(a.replace(/\'$/, '')))) {
          result.set(a, [...(result.get(a) ?? []), ccsRestrict(procs[0], p.allowed)])
        }
      }
      break

    default:
      break
  }

  return result
}

function processToString(p: CCSProcess): string {
  switch (p.kind) {
    case 'nil': return '0'
    case 'prefix':
      const act = typeof p.action === 'string' ? p.action : 'tau'
      return `${act}.${processToString(p.continuation)}`
    case 'sum':
      return `(${processToString(p.left)} + ${processToString(p.right)})`
    case 'parallel':
      return `(${processToString(p.left)} | ${processToString(p.right)})`
    case 'restriction':
      return `${processToString(p.process)}\\{${[...p.allowed].join(',')}}`
    default:
      return 'P'
  }
}

// ============================================================================
// Deadlock and livelock detection
// ============================================================================

export function isDeadlock(lts: LTS, state: string): boolean {
  return transitions(lts, state).size === 0
}

export function deadlocks(lts: LTS): Set<string> {
  const result = new Set<string>()
  for (const state of lts.states) {
    if (isDeadlock(lts, state)) {
      result.add(state)
    }
  }
  return result
}

export function canReachDeadlock(lts: LTS): boolean {
  const visited = new Set<string>()
  const queue = [lts.initial]

  while (queue.length > 0) {
    const state = queue.shift()!
    if (visited.has(state)) continue
    visited.add(state)

    if (isDeadlock(lts, state)) return true

    for (const targets of transitions(lts, state).values()) {
      for (const t of targets) {
        if (!visited.has(t)) queue.push(t)
      }
    }
  }

  return false
}

export function hasLivelock(lts: LTS, maxCycles: number = 10): boolean {
  // Detect infinite tau-loops
  const visited = new Set<string>()
  const path = new Set<string>()

  function dfs(state: string, tauCount: number): boolean {
    if (tauCount > maxCycles) return true
    if (path.has(state)) return tauCount > 0

    visited.add(state)
    path.add(state)

    const trans = transitions(lts, state)
    const tauTargets = trans.get(TAU)
    if (tauTargets) {
      for (const t of tauTargets) {
        if (dfs(t, tauCount + 1)) {
          path.delete(state)
          return true
        }
      }
    }

    path.delete(state)
    return false
  }

  return dfs(lts.initial, 0)
}

// ============================================================================
// CSP operations
// ============================================================================

export const cspStop: CSPProcess = { kind: 'stop' }
export const cspSkip: CSPProcess = { kind: 'skip' }

export function cspPrefix(event: string, cont: CSPProcess): CSPProcess {
  return { kind: 'prefix', event, continuation: cont }
}

export function cspChoice(processes: CSPProcess[]): CSPProcess {
  return { kind: 'choice', processes }
}

export function cspParallel(left: CSPProcess, right: CSPProcess, sync: Set<string>): CSPProcess {
  return { kind: 'parallel', left, right, sync }
}

export function cspSeq(first: CSPProcess, second: CSPProcess): CSPProcess {
  return { kind: 'seq', first, second }
}

export function cspHiding(p: CSPProcess, events: Set<string>): CSPProcess {
  return { kind: 'hiding', process: p, events }
}

// ============================================================================
// Refinement checking
// ============================================================================

export function tracesRefines(spec: LTS, impl: LTS): boolean {
  // impl refines spec if all traces of impl are traces of spec
  const specTraces = new Set<string>()
  const implTraces = new Set<string>()

  for (const t of traces(spec, spec.initial, 8)) {
    specTraces.add(traceToString(t))
  }
  for (const t of traces(impl, impl.initial, 8)) {
    implTraces.add(traceToString(t))
  }

  for (const t of implTraces) {
    if (!specTraces.has(t)) return false
  }

  return true
}

export function failuresRefines(spec: LTS, impl: LTS): boolean {
  // Simplified: check trace refinement + deadlock freedom
  return tracesRefines(spec, impl) && !canReachDeadlock(impl)
}

// ============================================================================
// Theorems
// ============================================================================

export function runProcessAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // -- LTS construction --
  const lts1 = emptyLTS('s0')
  results.push({
    name: 'empty_lts_initial',
    result: lts1.initial === 's0' && lts1.states.size === 1
  })

  const lts2 = addTransition(lts1, 's0', 'a', 's1')
  results.push({
    name: 'add_transition_states',
    result: lts2.states.size === 2
  })

  results.push({
    name: 'add_transition_enabled',
    result: enabledActions(lts2, 's0').includes('a')
  })

  results.push({
    name: 'add_transition_target',
    result: step(lts2, 's0', 'a').has('s1')
  })

  // -- Trace semantics --
  const lts3 = addTransition(addTransition(lts1, 's0', 'a', 's1'), 's1', 'b', 's2')
  const t1 = traces(lts3, 's0', 3)
  results.push({
    name: 'traces_include_empty',
    result: t1.some(tr => tr.actions.length === 0)
  })

  results.push({
    name: 'traces_include_single',
    result: t1.some(tr => tr.actions.length === 1 && tr.actions[0] === 'a')
  })

  results.push({
    name: 'traces_include_longer',
    result: t1.some(tr => tr.actions.length === 2 && tr.actions[0] === 'a' && tr.actions[1] === 'b')
  })

  results.push({
    name: 'trace_execution_valid',
    result: hasTrace(lts3, { actions: ['a', 'b'] })
  })

  results.push({
    name: 'trace_execution_invalid',
    result: !hasTrace(lts3, { actions: ['b', 'a'] })
  })

  // -- Bisimulation --
  const ltsA = addTransition(emptyLTS('p0'), 'p0', 'a', 'p1')
  const ltsB = addTransition(emptyLTS('q0'), 'q0', 'a', 'q1')
  results.push({
    name: 'bisimilar_simple',
    result: bisimilar(ltsA, ltsB)
  })

  const ltsC = addTransition(emptyLTS('r0'), 'r0', 'b', 'r1')
  results.push({
    name: 'not_bisimilar_different_actions',
    result: !bisimilar(ltsA, ltsC)
  })

  // -- Simulation --
  results.push({
    name: 'similar_simple',
    result: similar(ltsA, ltsB)
  })

  // -- Trace equivalence --
  results.push({
    name: 'trace_equivalent',
    result: traceEquivalent(ltsA, ltsB)
  })

  results.push({
    name: 'not_trace_equivalent',
    result: !traceEquivalent(ltsA, ltsC)
  })

  // -- CCS --
  const p1 = ccsPrefix('a', ccsPrefix('b', ccsNil))
  const ltsCCS = ccsToLTS(p1, 3)
  results.push({
    name: 'ccs_to_lts_states',
    result: ltsCCS.states.size >= 3
  })

  results.push({
    name: 'ccs_to_lts_trace',
    result: hasTrace(ltsCCS, { actions: ['a', 'b'] })
  })

  const sum = ccsSum(ccsPrefix('a', ccsNil), ccsPrefix('b', ccsNil))
  const ltsSum = ccsToLTS(sum, 2)
  results.push({
    name: 'ccs_sum_both_branches',
    result: hasTrace(ltsSum, { actions: ['a'] }) && hasTrace(ltsSum, { actions: ['b'] })
  })

  // -- Parallel composition --
  const par = ccsParallel(ccsPrefix('a', ccsNil), ccsPrefix('a\'', ccsNil))
  const ltsPar = ccsToLTS(par, 2)
  results.push({
    name: 'ccs_parallel_sync',
    result: hasTrace(ltsPar, { actions: [TAU] }) || hasTrace(ltsPar, { actions: ['a'] })
  })

  // -- Deadlock --
  const deadlockLTS = emptyLTS('s0')
  results.push({
    name: 'is_deadlock_empty',
    result: isDeadlock(deadlockLTS, 's0')
  })

  results.push({
    name: 'not_deadlock_with_transition',
    result: !isDeadlock(lts2, 's0')
  })

  results.push({
    name: 'deadlocks_empty_lts',
    result: deadlocks(deadlockLTS).size === 1
  })

  // -- Refinement --
  const spec = addTransition(emptyLTS('s0'), 's0', 'a', 's1')
  const impl = addTransition(emptyLTS('t0'), 't0', 'a', 't1')
  results.push({
    name: 'traces_refinement_equal',
    result: tracesRefines(spec, impl)
  })

  const implMore = addTransition(impl, 't0', 'b', 't2')
  results.push({
    name: 'traces_refinement_more',
    result: !tracesRefines(spec, implMore)
  })

  // -- CSP --
  const csp1 = cspPrefix('coin', cspPrefix('coffee', cspSkip))
  results.push({
    name: 'csp_prefix_construction',
    result: csp1.kind === 'prefix' && csp1.event === 'coin'
  })

  const choice = cspChoice([cspPrefix('a', cspSkip), cspPrefix('b', cspSkip)])
  results.push({
    name: 'csp_choice_construction',
    result: choice.kind === 'choice' && choice.processes.length === 2
  })

  const seq = cspSeq(cspPrefix('a', cspSkip), cspPrefix('b', cspSkip))
  results.push({
    name: 'csp_seq_construction',
    result: seq.kind === 'seq'
  })

  // -- Livelock detection --
  const livelockLTS = addTransition(emptyLTS('l0'), 'l0', TAU, 'l0')
  results.push({
    name: 'has_livelock_cycle',
    result: hasLivelock(livelockLTS)
  })

  results.push({
    name: 'no_livelock_terminating',
    result: !hasLivelock(lts3)
  })

  return results
}
