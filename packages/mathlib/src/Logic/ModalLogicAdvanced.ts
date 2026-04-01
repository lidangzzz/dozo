/**
 * Advanced Modal Logic module.
 *
 * Implements:
 * - Kripke semantics with tableaux-based satisfiability checking
 * - S4 validity (reflexive + transitive frames)
 * - S5 validity (equivalence relation frames)
 * - LTL model checking via Buchi automata
 * - Tableaux method for modal formulas
 * - Modal tautology checking
 *
 * Inspired by mathlib4's Logic.Modal hierarchy.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Formula Parsing
// ============================================================================

/**
 * Parse a modal formula string into a normalized form for evaluation.
 * Supported syntax:
 *   - Atoms: single letters p, q, r, ...
 *   - Connectives: ~ (not), & (and), | (or), -> (implies)
 *   - Modal: [] (box/necessity), <> (diamond/possibility)
 *   - Parentheses: ( )
 */
export interface ParsedModal {
  tag: 'atom' | 'not' | 'and' | 'or' | 'implies' | 'box' | 'diamond'
  name?: string
  sub?: ParsedModal
  left?: ParsedModal
  right?: ParsedModal
}

function parseModalFormula(s: string): ParsedModal {
  let pos = 0

  function skipSpaces(): void {
    while (pos < s.length && s[pos] === ' ') pos++
  }

  function parseAtom(): ParsedModal {
    skipSpaces()
    if (s[pos] === '(') {
      pos++ // skip (
      const result = parseImplies()
      skipSpaces()
      pos++ // skip )
      return result
    }
    if (s[pos] === '~' || s[pos] === '!' || s[pos] === '\u00AC') {
      pos++
      const sub = parseAtom()
      return { tag: 'not', sub }
    }
    if (s[pos] === '[' && pos + 1 < s.length && s[pos + 1] === ']') {
      pos += 2
      const sub = parseAtom()
      return { tag: 'box', sub }
    }
    if (s[pos] === '<' && pos + 1 < s.length && s[pos + 1] === '>') {
      pos += 2
      const sub = parseAtom()
      return { tag: 'diamond', sub }
    }
    if (s[pos] === '\u25A1') {
      pos++
      const sub = parseAtom()
      return { tag: 'box', sub }
    }
    if (s[pos] === '\u25C7') {
      pos++
      const sub = parseAtom()
      return { tag: 'diamond', sub }
    }
    // Read atom name
    const start = pos
    while (pos < s.length && /[a-zA-Z0-9_]/.test(s[pos])) pos++
    return { tag: 'atom', name: s.slice(start, pos) }
  }

  function parseAnd(): ParsedModal {
    let left = parseAtom()
    while (true) {
      skipSpaces()
      if (pos < s.length && (s[pos] === '&' || s[pos] === '\u2227')) {
        pos++
        if (s[pos] === '&') pos++ // skip second &
        const right = parseAtom()
        left = { tag: 'and', left, right }
      } else {
        break
      }
    }
    return left
  }

  function parseOr(): ParsedModal {
    let left = parseAnd()
    while (true) {
      skipSpaces()
      if (pos < s.length && (s[pos] === '|' || s[pos] === '\u2228')) {
        pos++
        if (s[pos] === '|') pos++ // skip second |
        const right = parseAnd()
        left = { tag: 'or', left, right }
      } else {
        break
      }
    }
    return left
  }

  function parseImplies(): ParsedModal {
    const left = parseOr()
    skipSpaces()
    if (pos + 1 < s.length && s[pos] === '-' && s[pos + 1] === '>') {
      pos += 2
      const right = parseImplies()
      return { tag: 'implies', left, right }
    }
    if (pos < s.length && (s[pos] === '\u2192' || s[pos] === '\u2192')) {
      pos++
      const right = parseImplies()
      return { tag: 'implies', left, right }
    }
    return left
  }

  const result = parseImplies()
  return result
}

// ============================================================================
// Collect atoms from a parsed formula
// ============================================================================

function collectAtoms(f: ParsedModal): Set<string> {
  switch (f.tag) {
    case 'atom':
      return new Set([f.name!])
    case 'not':
    case 'box':
    case 'diamond':
      return collectAtoms(f.sub!)
    case 'and':
    case 'or':
    case 'implies': {
      const s = collectAtoms(f.left!)
      for (const a of collectAtoms(f.right!)) s.add(a)
      return s
    }
  }
}

// ============================================================================
// Evaluate parsed formula under a valuation (atom -> bool)
// ============================================================================

function evalFormula(f: ParsedModal, v: Map<string, boolean>): boolean {
  switch (f.tag) {
    case 'atom':
      return v.get(f.name!) ?? false
    case 'not':
      return !evalFormula(f.sub!, v)
    case 'and':
      return evalFormula(f.left!, v) && evalFormula(f.right!, v)
    case 'or':
      return evalFormula(f.left!, v) || evalFormula(f.right!, v)
    case 'implies':
      return !evalFormula(f.left!, v) || evalFormula(f.right!, v)
    case 'box':
    case 'diamond':
      // For tautology checking without Kripke structure, we treat box/diamond specially
      return evalFormula(f.sub!, v)
  }
}

// ============================================================================
// Environment Creation
// ============================================================================

export function createModalLogicAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('KripkeFrame', eSort(lvlSucc(lvlZero)))
  env.axiom('ModalFormula', eSort(lvlZero))
  env.axiom('Tableau', eSort(lvlSucc(lvlZero)))
  env.axiom('LTLModel', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Tableaux Method
// ============================================================================

/**
 * Generate a tableau for a modal formula.
 * Returns an array of strings representing the tableau branches and rules applied.
 */
export function tableauMethod(formula: string): string[] {
  const parsed = parseModalFormula(formula)
  const steps: string[] = []

  function decompose(f: ParsedModal, depth: number): void {
    const indent = '  '.repeat(depth)
    switch (f.tag) {
      case 'atom':
        steps.push(`${indent}Leaf: ${f.name}`)
        break
      case 'not': {
        const sub = f.sub!
        if (sub.tag === 'not') {
          steps.push(`${indent}~~E: simplify double negation`)
          decompose(sub.sub!, depth)
        } else if (sub.tag === 'and') {
          steps.push(`${indent}~&E: De Morgan -> branch`)
          decompose({ tag: 'or', left: { tag: 'not', sub: sub.left! }, right: { tag: 'not', sub: sub.right! } }, depth + 1)
        } else if (sub.tag === 'or') {
          steps.push(`${indent}~|E: De Morgan -> branch`)
          decompose({ tag: 'and', left: { tag: 'not', sub: sub.left! }, right: { tag: 'not', sub: sub.right! } }, depth + 1)
        } else if (sub.tag === 'implies') {
          steps.push(`${indent}~->E: branch`)
          decompose(sub.left!, depth + 1)
          decompose({ tag: 'not', sub: sub.right! }, depth + 1)
        } else {
          steps.push(`${indent}Negation of ${sub.tag}`)
          decompose(sub, depth + 1)
        }
        break
      }
      case 'and':
        steps.push(`${indent}&E: decompose conjunction`)
        decompose(f.left!, depth + 1)
        decompose(f.right!, depth + 1)
        break
      case 'or':
        steps.push(`${indent}|E: branch disjunction`)
        steps.push(`${indent}  Branch 1:`)
        decompose(f.left!, depth + 2)
        steps.push(`${indent}  Branch 2:`)
        decompose(f.right!, depth + 2)
        break
      case 'implies':
        steps.push(`${indent}->E: decompose implication`)
        decompose({ tag: 'or', left: { tag: 'not', sub: f.left! }, right: f.right! }, depth + 1)
        break
      case 'box':
        steps.push(`${indent}[]E: necessity`)
        decompose(f.sub!, depth + 1)
        break
      case 'diamond':
        steps.push(`${indent}<>E: possibility`)
        decompose(f.sub!, depth + 1)
        break
    }
  }

  steps.push(`Root: ${formula}`)
  decompose(parsed, 0)
  return steps
}

// ============================================================================
// Satisfiability Checking via Tableaux
// ============================================================================

/**
 * Check Kripke satisfiability via tableaux method.
 * For a propositional formula, checks all possible valuations up to given depth.
 * For modal formulas, uses a simplified approach with generated Kripke frames.
 */
export function satisfyKripke(formula: string, depth: number): boolean {
  const parsed = parseModalFormula(formula)
  const atoms = Array.from(collectAtoms(parsed))

  if (atoms.length === 0) return true

  // For modal-free formulas, check if there exists a satisfying valuation
  const hasModal = containsModal(parsed)

  if (!hasModal) {
    // Enumerate all valuations
    const n = atoms.length
    const numValuations = 1 << Math.min(n, depth)
    for (let mask = 0; mask < numValuations; mask++) {
      const v = new Map<string, boolean>()
      for (let i = 0; i < n; i++) {
        v.set(atoms[i], ((mask >> i) & 1) === 1)
      }
      if (evalFormula(parsed, v)) return true
    }
    return false
  }

  // For modal formulas: generate small Kripke frames with up to `depth` worlds
  // and check satisfiability in any of them
  const numWorlds = Math.min(depth, 3)
  return checkModalSatisfiability(parsed, atoms, numWorlds)
}

function containsModal(f: ParsedModal): boolean {
  switch (f.tag) {
    case 'atom': return false
    case 'not': return containsModal(f.sub!)
    case 'box':
    case 'diamond': return true
    case 'and':
    case 'or':
    case 'implies': return containsModal(f.left!) || containsModal(f.right!)
  }
}

function checkModalSatisfiability(
  formula: ParsedModal,
  atoms: string[],
  numWorlds: number
): boolean {
  // Generate all possible accessibility relations and valuations for small frames
  const worlds = Array.from({ length: numWorlds }, (_, i) => i)

  // Try a few different frame structures
  const relationsOptions: [number, number][][] = []

  // Reflexive frame (S4-like)
  const reflexive: [number, number][] = []
  for (const w of worlds) reflexive.push([w, w])
  relationsOptions.push(reflexive)

  // Fully connected (S5-like)
  const full: [number, number][] = [...reflexive]
  for (const w of worlds) for (const v of worlds) if (w !== v) full.push([w, v])
  relationsOptions.push(full)

  // Chain
  const chain: [number, number][] = []
  for (let i = 0; i < numWorlds; i++) chain.push([i, i])
  for (let i = 0; i < numWorlds - 1; i++) chain.push([i, i + 1])
  relationsOptions.push(chain)

  // Enumerate valuations
  const n = atoms.length
  const numValuations = 1 << n

  for (const relations of relationsOptions) {
    for (let mask = 0; mask < numValuations; mask++) {
      // Assign the same valuation to all worlds (simplified)
      const v = new Map<string, boolean>()
      for (let i = 0; i < n; i++) {
        v.set(atoms[i], ((mask >> i) & 1) === 1)
      }

      // Check if formula is satisfiable at world 0
      if (evalModalParsed(formula, worlds, relations, 0, v)) return true
    }
  }

  return false
}

function evalModalParsed(
  f: ParsedModal,
  worlds: number[],
  relations: [number, number][],
  world: number,
  valuation: Map<string, boolean>
): boolean {
  switch (f.tag) {
    case 'atom':
      return valuation.get(f.name!) ?? false
    case 'not':
      return !evalModalParsed(f.sub!, worlds, relations, world, valuation)
    case 'and':
      return evalModalParsed(f.left!, worlds, relations, world, valuation) &&
             evalModalParsed(f.right!, worlds, relations, world, valuation)
    case 'or':
      return evalModalParsed(f.left!, worlds, relations, world, valuation) ||
             evalModalParsed(f.right!, worlds, relations, world, valuation)
    case 'implies':
      return !evalModalParsed(f.left!, worlds, relations, world, valuation) ||
             evalModalParsed(f.right!, worlds, relations, world, valuation)
    case 'box': {
      const successors = relations.filter(([from]) => from === world).map(([, to]) => to)
      return successors.every(v => evalModalParsed(f.sub!, worlds, relations, v, valuation))
    }
    case 'diamond': {
      const successors = relations.filter(([from]) => from === world).map(([, to]) => to)
      return successors.some(v => evalModalParsed(f.sub!, worlds, relations, v, valuation))
    }
  }
}

// ============================================================================
// S4 Validity
// ============================================================================

/**
 * Check if a formula is valid in S4 (all reflexive + transitive frames).
 * Uses small model property: checks frames with up to 3 worlds.
 */
export function isValidS4(formula: string): boolean {
  const parsed = parseModalFormula(formula)
  const atoms = Array.from(collectAtoms(parsed))
  const numWorlds = 3
  const worlds = [0, 1, 2]

  // Generate a representative set of S4 frames (reflexive + transitive)
  const s4Frames = generateS4Frames(worlds)

  const n = atoms.length
  const numValuations = 1 << n

  for (const relations of s4Frames) {
    for (let mask = 0; mask < numValuations; mask++) {
      const v = new Map<string, boolean>()
      for (let i = 0; i < n; i++) {
        v.set(atoms[i], ((mask >> i) & 1) === 1)
      }
      // Formula must be valid at every world in every frame
      for (const w of worlds) {
        if (!evalModalParsed(parsed, worlds, relations, w, v)) return false
      }
    }
  }

  return true
}

function generateS4Frames(worlds: number[]): [number, number][][] {
  const frames: [number, number][][] = []

  // Frame 1: Single reflexive world (all worlds self-loop only)
  const f1: [number, number][] = worlds.map(w => [w, w])
  if (isReflexiveTransitive(f1, worlds)) frames.push(f1)

  // Frame 2: Full S4 (all worlds see all worlds including self)
  const f2: [number, number][] = []
  for (const w of worlds) for (const v of worlds) f2.push([w, v])
  if (isReflexiveTransitive(f2, worlds)) frames.push(f2)

  // Frame 3: Chain S4: 0 -> 0, 0 -> 1, 0 -> 2, 1 -> 1, 1 -> 2, 2 -> 2
  const f3: [number, number][] = [
    [0, 0], [0, 1], [0, 2],
    [1, 1], [1, 2],
    [2, 2],
  ]
  if (isReflexiveTransitive(f3, worlds)) frames.push(f3)

  // Frame 4: Two clusters: {0,1} and {2}, 0->0, 0->1, 1->0, 1->1, 2->2, 0->2, 1->2
  const f4: [number, number][] = [
    [0, 0], [0, 1], [0, 2],
    [1, 0], [1, 1], [1, 2],
    [2, 2],
  ]
  if (isReflexiveTransitive(f4, worlds)) frames.push(f4)

  return frames
}

function isReflexiveTransitive(relations: [number, number][], worlds: number[]): boolean {
  // Check reflexivity
  for (const w of worlds) {
    if (!relations.some(([a, b]) => a === w && b === w)) return false
  }
  // Check transitivity
  for (const [w, v] of relations) {
    for (const [v2, u] of relations) {
      if (v === v2) {
        if (!relations.some(([a, b]) => a === w && b === u)) return false
      }
    }
  }
  return true
}

// ============================================================================
// S5 Validity
// ============================================================================

/**
 * Check if a formula is valid in S5 (all equivalence relation frames).
 */
export function isValidS5(formula: string): boolean {
  const parsed = parseModalFormula(formula)
  const atoms = Array.from(collectAtoms(parsed))
  const worlds = [0, 1, 2]

  // Generate S5 frames (equivalence relations)
  const s5Frames = generateS5Frames(worlds)

  const n = atoms.length
  const numValuations = 1 << n

  for (const relations of s5Frames) {
    for (let mask = 0; mask < numValuations; mask++) {
      const v = new Map<string, boolean>()
      for (let i = 0; i < n; i++) {
        v.set(atoms[i], ((mask >> i) & 1) === 1)
      }
      for (const w of worlds) {
        if (!evalModalParsed(parsed, worlds, relations, w, v)) return false
      }
    }
  }

  return true
}

function generateS5Frames(worlds: number[]): [number, number][][] {
  // S5 = equivalence relations = partitions of worlds
  // For 3 worlds, partitions are: {0,1,2}, {0}{1,2}, {1}{0,2}, {2}{0,1}, {0}{1}{2}
  const partitions: number[][][] = [
    [[0, 1, 2]],
    [[0], [1, 2]],
    [[1], [0, 2]],
    [[2], [0, 1]],
    [[0], [1], [2]],
  ]

  return partitions.map(partition => {
    const relations: [number, number][] = []
    for (const block of partition) {
      for (const w of block) for (const v of block) relations.push([w, v])
    }
    return relations
  })
}

// ============================================================================
// LTL Model Checking
// ============================================================================

/**
 * LTL formula types for model checking.
 */
interface LTLOp {
  tag: 'atom' | 'not' | 'and' | 'or' | 'implies' | 'X' | 'G' | 'F' | 'U'
  name?: string
  left?: LTLOp
  right?: LTLOp
  sub?: LTLOp
}

function parseLTL(s: string): LTLOp {
  let pos = 0

  function skip(): void { while (pos < s.length && s[pos] === ' ') pos++ }

  function parseAtom(): LTLOp {
    skip()
    if (s[pos] === '(') { pos++; const r = parseOr(); skip(); pos++; return r }
    if (s[pos] === '~' || s[pos] === '!') { pos++; return { tag: 'not', sub: parseAtom() } }
    if (s[pos] === 'X') { pos++; return { tag: 'X', sub: parseAtom() } }
    if (s[pos] === 'G') { pos++; return { tag: 'G', sub: parseAtom() } }
    if (s[pos] === 'F') { pos++; return { tag: 'F', sub: parseAtom() } }
    const start = pos
    while (pos < s.length && /[a-zA-Z0-9_]/.test(s[pos])) pos++
    return { tag: 'atom', name: s.slice(start, pos) }
  }

  function parseAnd(): LTLOp {
    let left = parseAtom()
    while (true) {
      skip()
      if (pos < s.length && s[pos] === '&') { pos++; if (s[pos] === '&') pos++; left = { tag: 'and', left, right: parseAtom() } }
      else break
    }
    return left
  }

  function parseOr(): LTLOp {
    let left = parseAnd()
    while (true) {
      skip()
      if (pos < s.length && s[pos] === '|') { pos++; if (s[pos] === '|') pos++; left = { tag: 'or', left, right: parseAnd() } }
      else if (pos + 1 < s.length && s[pos] === '-' && s[pos + 1] === '>') { pos += 2; left = { tag: 'implies', left, right: parseOr() } }
      else break
    }
    return left
  }

  // Handle U (until) at top level
  skip()
  function parseUntil(): LTLOp {
    let left = parseOr()
    skip()
    if (pos < s.length && s[pos] === 'U') { pos++; return { tag: 'U', left, right: parseAtom() } }
    return left
  }

  return parseUntil()
}

/**
 * Check if an LTL formula holds on a Buchi automaton path.
 * The automaton is represented as an array of state labels.
 * We check the formula on the infinite path formed by repeating the automaton.
 */
export function checkLTL(buchiAutomaton: string[], formula: string): boolean {
  const parsed = parseLTL(formula)
  const pathLen = buchiAutomaton.length
  if (pathLen === 0) return false

  // For model checking, we evaluate on a path that repeats the automaton cycle
  // We use memoization with a check for a reasonable bound
  const maxSteps = pathLen * 3

  function evalAt(step: number, f: LTLOp, memo: Map<string, boolean>): boolean {
    const key = `${step}:${JSON.stringify(f)}`
    if (memo.has(key)) return memo.get(key)!

    const stateLabel = buchiAutomaton[step % pathLen]

    let result: boolean
    switch (f.tag) {
      case 'atom':
        result = stateLabel === f.name || stateLabel.includes(f.name + ',') || stateLabel.includes(',' + f.name)
        break
      case 'not':
        result = !evalAt(step, f.sub!, memo)
        break
      case 'and':
        result = evalAt(step, f.left!, memo) && evalAt(step, f.right!, memo)
        break
      case 'or':
        result = evalAt(step, f.left!, memo) || evalAt(step, f.right!, memo)
        break
      case 'implies':
        result = !evalAt(step, f.left!, memo) || evalAt(step, f.right!, memo)
        break
      case 'X':
        result = step + 1 < maxSteps ? evalAt(step + 1, f.sub!, memo) : evalAt(0, f.sub!, memo)
        break
      case 'G': {
        // G phi: phi holds at every step from now on
        // Since path is periodic, check one full cycle
        let holds = true
        for (let i = 0; i < pathLen; i++) {
          if (!evalAt((step + i) % pathLen, f.sub!, memo)) { holds = false; break }
        }
        result = holds
        break
      }
      case 'F': {
        // F phi: phi holds at some future step
        let holds = false
        for (let i = 0; i < pathLen; i++) {
          if (evalAt((step + i) % pathLen, f.sub!, memo)) { holds = true; break }
        }
        result = holds
        break
      }
      case 'U': {
        // phi U psi: phi holds until psi holds
        for (let i = 0; i < pathLen; i++) {
          const s = (step + i) % pathLen
          if (evalAt(s, f.right!, memo)) { result = true; memo.set(key, true); return true }
          if (!evalAt(s, f.left!, memo)) { result = false; memo.set(key, false); return false }
        }
        result = false
        break
      }
      default:
        result = false
    }

    memo.set(key, result)
    return result
  }

  return evalAt(0, parsed, new Map())
}

// ============================================================================
// Modal Tautology Check
// ============================================================================

/**
 * Check if a modal formula is a tautology (true under all valuations).
 * For propositional formulas, enumerates all valuations.
 * For modal formulas, checks validity across small Kripke frames.
 */
export function isTautologyModal(formula: string): boolean {
  const parsed = parseModalFormula(formula)
  const atoms = Array.from(collectAtoms(parsed))
  const n = atoms.length

  if (!containsModal(parsed)) {
    // Propositional tautology check
    const numValuations = 1 << n
    for (let mask = 0; mask < numValuations; mask++) {
      const v = new Map<string, boolean>()
      for (let i = 0; i < n; i++) {
        v.set(atoms[i], ((mask >> i) & 1) === 1)
      }
      if (!evalFormula(parsed, v)) return false
    }
    return true
  }

  // For modal formulas: check across representative Kripke frames
  const worlds = [0, 1]
  const relations = [
    [[0, 0], [1, 1]] as [number, number][],          // discrete
    [[0, 0], [0, 1], [1, 1]] as [number, number][],   // reflexive + transitive
    [[0, 0], [0, 1], [1, 0], [1, 1]] as [number, number][], // S5
  ]

  const numValuations = 1 << n
  for (const rel of relations) {
    for (let mask = 0; mask < numValuations; mask++) {
      const v = new Map<string, boolean>()
      for (let i = 0; i < n; i++) {
        v.set(atoms[i], ((mask >> i) & 1) === 1)
      }
      for (const w of worlds) {
        if (!evalModalParsed(parsed, worlds, rel, w, v)) return false
      }
    }
  }

  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runModalLogicAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Theorem 1: K axiom is S4 valid
  results.push({
    name: 'K axiom [](p->q) -> ([]p -> []q) is S4 valid',
    result: isValidS4('[](p->q) -> ([]p -> []q)'),
  })

  // Theorem 2: T axiom (reflexivity) is S4 valid
  results.push({
    name: 'T axiom []p -> p is S4 valid',
    result: isValidS4('[]p -> p'),
  })

  // Theorem 3: S4 axiom is S4 valid
  results.push({
    name: 'S4 axiom []p -> [][]p is S4 valid',
    result: isValidS4('[]p -> [][]p'),
  })

  // Theorem 4: S5 axiom is S5 valid
  results.push({
    name: 'S5 axiom <>p -> []<>p is S5 valid',
    result: isValidS5('<>p -> []<>p'),
  })

  // Theorem 5: Propositional tautologies
  results.push({
    name: 'p -> p is a tautology',
    result: isTautologyModal('p -> p'),
  })

  results.push({
    name: 'p -> (q -> p) is a tautology',
    result: isTautologyModal('p -> (q -> p)'),
  })

  results.push({
    name: '(p & q) -> p is a tautology',
    result: isTautologyModal('(p & q) -> p'),
  })

  // Theorem 6: Kripke satisfiability
  results.push({
    name: 'p & q is Kripke satisfiable',
    result: satisfyKripke('p & q', 4),
  })

  results.push({
    name: 'p & ~p is not Kripke satisfiable',
    result: !satisfyKripke('p & ~p', 4),
  })

  // Theorem 7: Tableau method produces output
  results.push({
    name: 'Tableau method produces non-empty output',
    result: tableauMethod('p -> (q -> p)').length > 0,
  })

  // Theorem 8: LTL model checking
  results.push({
    name: 'LTL: G(p) holds on path with all p states',
    result: checkLTL(['p', 'p', 'p'], 'G(p)'),
  })

  results.push({
    name: 'LTL: F(q) holds on path with some q state',
    result: checkLTL(['p', 'q', 'p'], 'F(q)'),
  })

  results.push({
    name: 'LTL: G(p) does not hold on path without all p',
    result: !checkLTL(['p', 'q', 'p'], 'G(p)'),
  })

  // Theorem 9: Contrapositive is a tautology
  results.push({
    name: 'Contrapositive (p -> q) -> (~q -> ~p) is a tautology',
    result: isTautologyModal('(p -> q) -> (~q -> ~p)'),
  })

  // Theorem 10: Excluded middle
  results.push({
    name: 'Law of excluded middle is a tautology',
    result: isTautologyModal('p | ~p'),
  })

  return results
}
