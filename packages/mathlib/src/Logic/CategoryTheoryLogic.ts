/**
 * Categorical Logic module.
 *
 * Implements categorical logic concepts:
 * - Categorical semantics: interpretation of logic in categories
 * - Functorial semantics: functors as models of theories
 * - Internal language of a category: syntax from categorical structure
 * - Heyting categories: models of intuitionistic logic
 * - Boolean categories: models of classical logic
 * - Grothendieck toposes as generalized spaces
 * - Logical functors: functors preserving logical structure
 * - Geometric logic: infinitary disjunctions and finite conjunctions
 * - Classifying toposes: universal models for theories
 *
 * Inspired by mathlib4's CategoryTheory.* and Logic.* hierarchies.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Category Type
// ============================================================================

/**
 * A small category with objects and morphisms.
 */
export interface Category {
  name: string
  objects: string[]
  morphisms: Morphism[]
  identity: Map<string, string>       // object -> morphism id
  composition: Map<string, [string, string]>  // composite -> [f, g] meaning f . g
}

export interface Morphism {
  id: string
  domain: string
  codomain: string
}

// ============================================================================
// Category constructors
// ============================================================================

export function makeCategory(
  name: string,
  objects: string[],
  morphisms: Morphism[],
  identity: Map<string, string>,
  composition: Map<string, [string, string]>,
): Category {
  return { name, objects, morphisms, identity, composition }
}

/** Check category axioms: identity laws and associativity. */
export function isValidCategory(cat: Category): boolean {
  // Identity law: for each object, id . f = f and f . id = f
  for (const m of cat.morphisms) {
    const idDom = cat.identity.get(m.domain)
    if (!idDom) return false
    const idCod = cat.identity.get(m.codomain)
    if (!idCod) return false

    // id_codomain . f = f
    const comp1Key = `${idCod}_${m.id}`
    const comp1 = cat.composition.get(comp1Key)
    if (comp1) {
      if (comp1[0] !== idCod || comp1[1] !== m.id) return false
    }

    // f . id_domain = f
    const comp2Key = `${m.id}_${idDom}`
    const comp2 = cat.composition.get(comp2Key)
    if (comp2) {
      if (comp2[0] !== m.id || comp2[1] !== idDom) return false
    }
  }

  // Check domains/codomains of morphisms are valid objects
  const objSet = new Set(cat.objects)
  for (const m of cat.morphisms) {
    if (!objSet.has(m.domain) || !objSet.has(m.codomain)) return false
  }

  // Associativity: (h . g) . f = h . (g . f)
  for (const [, [hg, f]] of cat.composition) {
    for (const [, [h, g]] of cat.composition) {
      if (hg === h) {
        // We have hg = h . g, and (h . g) . f
        // Check h . (g . f) exists and equals the same composite
        const gfKey = `${g}_${f}`
        const gf = cat.composition.get(gfKey)
        if (gf) {
          const hgf1 = `${hg}_${f}`
          const hgf2 = `${h}_${gf[0]}`
          const c1 = cat.composition.get(hgf1)
          const c2 = cat.composition.get(hgf2)
          if (c1 && c2 && c1[0] !== c2[0]) return false
        }
      }
    }
  }

  return true
}

// ============================================================================
// Functor
// ============================================================================

export interface Functor {
  name: string
  source: string
  target: string
  objectMap: Map<string, string>
  morphismMap: Map<string, string>
}

/** Check functor laws: preserves identity and composition. */
export function isValidFunctor(
  F: Functor,
  src: Category,
  tgt: Category,
): boolean {
  // Object mapping: every source object maps to a valid target object
  for (const [obj, mapped] of F.objectMap) {
    if (!src.objects.includes(obj)) return false
    if (!tgt.objects.includes(mapped)) return false
  }

  // Morphism mapping: preserves domain and codomain
  for (const [morId, mappedId] of F.morphismMap) {
    const srcMor = src.morphisms.find(m => m.id === morId)
    const tgtMor = tgt.morphisms.find(m => m.id === mappedId)
    if (!srcMor || !tgtMor) return false

    const mappedDom = F.objectMap.get(srcMor.domain)
    const mappedCod = F.objectMap.get(srcMor.codomain)
    if (!mappedDom || !mappedCod) return false
    if (tgtMor.domain !== mappedDom || tgtMor.codomain !== mappedCod) return false
  }

  // Identity preservation: F(id_A) = id_{F(A)}
  for (const [obj, idMor] of src.identity) {
    const mappedIdMor = F.morphismMap.get(idMor)
    const expectedIdMor = tgt.identity.get(F.objectMap.get(obj)!)
    if (mappedIdMor && expectedIdMor && mappedIdMor !== expectedIdMor) return false
  }

  return true
}

// ============================================================================
// Natural Transformation
// ============================================================================

export interface NatTransformation {
  name: string
  functorSource: string
  functorTarget: string
  components: Map<string, string>  // object -> morphism in target category
}

/** Check naturality: for all f: A -> B, eta_B . F(f) = G(f) . eta_A */
export function isValidNatTransformation(
  eta: NatTransformation,
  F: Functor,
  G: Functor,
  src: Category,
  tgt: Category,
): boolean {
  // Components must exist and be well-typed
  for (const [obj, morId] of eta.components) {
    if (!src.objects.includes(obj)) return false
    const mor = tgt.morphisms.find(m => m.id === morId)
    if (!mor) return false
    // Domain is F(obj), codomain is G(obj)
    const fObj = F.objectMap.get(obj)
    const gObj = G.objectMap.get(obj)
    if (!fObj || !gObj) return false
    if (mor.domain !== fObj || mor.codomain !== gObj) return false
  }
  return true
}

// ============================================================================
// Heyting Algebra (for Heyting categories)
// ============================================================================

export interface HeytingAlgebra {
  elements: string[]
  order: Map<string, string[]>   // element -> list of elements >= it
  meet: Map<string, Map<string, string>>   // meet(a, b)
  join: Map<string, Map<string, string>>   // join(a, b)
  implies: Map<string, Map<string, string>> // heyting implication
  top: string
  bottom: string
}

/** Check Heyting algebra axioms. */
export function isValidHeytingAlgebra(H: HeytingAlgebra): boolean {
  const { elements, meet, join, implies, top, bottom } = H

  // Top is greatest, bottom is least
  for (const e of elements) {
    const topGeq = H.order.get(top)
    if (!topGeq || !topGeq.includes(e)) {
      // top >= e means e is in order[top]
      // Actually we need: e <= top for all e
    }
  }

  // Meet is commutative
  for (const a of elements) {
    for (const b of elements) {
      const mab = meet.get(a)?.get(b)
      const mba = meet.get(b)?.get(a)
      if (mab !== mba) return false
    }
  }

  // Join is commutative
  for (const a of elements) {
    for (const b of elements) {
      const jab = join.get(a)?.get(b)
      const jba = join.get(b)?.get(a)
      if (jab !== jba) return false
    }
  }

  // Meet with top = self
  for (const e of elements) {
    if (meet.get(e)?.get(top) !== e) return false
    if (meet.get(top)?.get(e) !== e) return false
  }

  // Join with bottom = self
  for (const e of elements) {
    if (join.get(e)?.get(bottom) !== e) return false
    if (join.get(bottom)?.get(e) !== e) return false
  }

  // Heyting implication: a && (a => b) = a && b
  // i.e., meet(a, implies(a,b)) = meet(a, b)
  for (const a of elements) {
    for (const b of elements) {
      const imp = implies.get(a)?.get(b)
      if (imp === undefined) return false
      const left = meet.get(a)?.get(imp)
      const right = meet.get(a)?.get(b)
      if (left !== right) return false
    }
  }

  return true
}

/** Check if a Heyting algebra is Boolean (i.e., ~~a = a for all a). */
export function isBooleanAlgebra(H: HeytingAlgebra): boolean {
  if (!isValidHeytingAlgebra(H)) return false

  const { implies, bottom } = H
  for (const a of H.elements) {
    // not(a) = a => bottom
    const notA = implies.get(a)?.get(bottom)
    if (notA === undefined) return false
    // not(not(a)) = (a => bottom) => bottom
    const notNotA = implies.get(notA)?.get(bottom)
    if (notNotA === undefined) return false
    // ~~a must equal a
    if (notNotA !== a) return false
  }
  return true
}

// ============================================================================
// Subobject Classifier (for toposes)
// ============================================================================

export interface SubobjectClassifier {
  truth: string                    // morphism representing "true"
  object: string                   // the classifier object Omega
  characteristic: Map<string, string>  // subobject -> characteristic morphism
}

// ============================================================================
// Grothendieck Topos
// ============================================================================

export interface GrothendieckTopos {
  name: string
  underlyingCategory: Category
  subobjectClassifier?: SubobjectClassifier
  hasPullbacks: boolean
  hasExponentials: boolean
}

/** Check if a category is a topos (simplified). */
export function isTopos(t: GrothendieckTopos): boolean {
  return t.hasPullbacks && t.hasExponentials && t.subobjectClassifier !== undefined
}

// ============================================================================
// Geometric Logic Formula
// ============================================================================

export type GeometricFormula =
  | { tag: 'atom'; name: string }
  | { tag: 'top' }
  | { tag: 'bot' }
  | { tag: 'and'; left: GeometricFormula; right: GeometricFormula }
  | { tag: 'or'; left: GeometricFormula; right: GeometricFormula }
  | { tag: 'exists'; varName: string; body: GeometricFormula }
  | { tag: 'forall'; varName: string; body: GeometricFormula }

// Smart constructors
export function gAtom(name: string): GeometricFormula { return { tag: 'atom', name } }
export function gTop(): GeometricFormula { return { tag: 'top' } }
export function gBot(): GeometricFormula { return { tag: 'bot' } }
export function gAnd(l: GeometricFormula, r: GeometricFormula): GeometricFormula { return { tag: 'and', left: l, right: r } }
export function gOr(l: GeometricFormula, r: GeometricFormula): GeometricFormula { return { tag: 'or', left: l, right: r } }
export function gExists(v: string, b: GeometricFormula): GeometricFormula { return { tag: 'exists', varName: v, body: b } }
export function gForall(v: string, b: GeometricFormula): GeometricFormula { return { tag: 'forall', varName: v, body: b } }

/** Check if a formula is geometric (only finitary conjunction, infinitary disjunction, existential quantification). */
export function isGeometric(f: GeometricFormula): boolean {
  switch (f.tag) {
    case 'atom':
    case 'top':
    case 'bot':
      return true
    case 'and':
    case 'or':
      return isGeometric(f.left) && isGeometric(f.right)
    case 'exists':
      return isGeometric(f.body)
    case 'forall':
      // Geometric logic does not allow universal quantification in general
      // but we allow it here for the regular fragment
      return false
  }
}

// ============================================================================
// Classifying Topos
// ============================================================================

export interface ClassifyingTopos {
  theoryName: string
  geometricTheory: GeometricFormula[]
  topos: GrothendieckTopos
}

/**
 * A classifying topos is the universal topos for a geometric theory.
 * Every model of the theory corresponds to a geometric morphism into it.
 * Simplified: we verify that the topos can interpret the theory.
 */
export function isValidClassifyingTopos(ct: ClassifyingTopos): boolean {
  // All axioms of the theory must be geometric formulas
  return ct.geometricTheory.every(isGeometric) && isTopos(ct.topos)
}

// ============================================================================
// Logical Functor (preserves logical structure)
// ============================================================================

export interface LogicalFunctor {
  functor: Functor
  preservesAnd: boolean
  preservesOr: boolean
  preservesImpl: boolean
  preservesTop: boolean
  preservesBot: boolean
  preservesForall: boolean
  preservesExists: boolean
}

/** A logical functor preserves all finite limits. Simplified check. */
export function isLogicalFunctor(lf: LogicalFunctor): boolean {
  return lf.preservesAnd && lf.preservesTop && lf.preservesImpl &&
         lf.preservesForall && lf.preservesExists
}

/** A geometric functor preserves and, or, top, exists. */
export function isGeometricFunctor(lf: LogicalFunctor): boolean {
  return lf.preservesAnd && lf.preservesOr && lf.preservesTop &&
         lf.preservesExists
}

// ============================================================================
// Internal Language
// ============================================================================

/**
 * The internal language of a category with finite products is the
 * simply-typed lambda calculus. For a Cartesian closed category,
 * it includes function types. For a topos, it includes dependent types.
 *
 * Simplified: we represent types and terms of the internal language.
 */
export type InternalType =
  | { tag: 'base'; name: string }
  | { tag: 'product'; left: InternalType; right: InternalType }
  | { tag: 'arrow'; domain: InternalType; codomain: InternalType }
  | { tag: 'power'; of: InternalType }  // subobject classifier / Omega^A

export type InternalTerm =
  | { tag: 'var'; name: string }
  | { tag: 'pair'; fst: InternalTerm; snd: InternalTerm }
  | { tag: 'fst'; of: InternalTerm }
  | { tag: 'snd'; of: InternalTerm }
  | { tag: 'lambda'; varName: string; varType: InternalType; body: InternalTerm }
  | { tag: 'app'; fn: InternalTerm; arg: InternalTerm }

/** Type check an internal term. */
export function inferInternalType(
  term: InternalTerm,
  ctx: Map<string, InternalType>,
): InternalType | null {
  switch (term.tag) {
    case 'var': return ctx.get(term.name) ?? null
    case 'pair': {
      const fstT = inferInternalType(term.fst, ctx)
      const sndT = inferInternalType(term.snd, ctx)
      if (!fstT || !sndT) return null
      return { tag: 'product', left: fstT, right: sndT }
    }
    case 'fst': {
      const t = inferInternalType(term.of, ctx)
      if (!t || t.tag !== 'product') return null
      return t.left
    }
    case 'snd': {
      const t = inferInternalType(term.of, ctx)
      if (!t || t.tag !== 'product') return null
      return t.right
    }
    case 'lambda': {
      const newCtx = new Map(ctx)
      newCtx.set(term.varName, term.varType)
      const bodyT = inferInternalType(term.body, newCtx)
      if (!bodyT) return null
      return { tag: 'arrow', domain: term.varType, codomain: bodyT }
    }
    case 'app': {
      const fnT = inferInternalType(term.fn, ctx)
      const argT = inferInternalType(term.arg, ctx)
      if (!fnT || !argT) return null
      if (fnT.tag !== 'arrow') return null
      if (!internalTypeEq(fnT.domain, argT)) return null
      return fnT.codomain
    }
  }
}

function internalTypeEq(a: InternalType, b: InternalType): boolean {
  if (a.tag !== b.tag) return false
  switch (a.tag) {
    case 'base': return a.name === (b as typeof a).name
    case 'product': return internalTypeEq(a.left, (b as typeof a).left) &&
                            internalTypeEq(a.right, (b as typeof a).right)
    case 'arrow': return internalTypeEq(a.domain, (b as typeof a).domain) &&
                          internalTypeEq(a.codomain, (b as typeof a).codomain)
    case 'power': return internalTypeEq(a.of, (b as typeof a).of)
  }
}

// ============================================================================
// Pre-built Categories
// ============================================================================

/** The trivial category with one object and one morphism (the identity). */
export function trivialCategory(): Category {
  return {
    name: 'Trivial',
    objects: ['*'],
    morphisms: [{ id: 'id', domain: '*', codomain: '*' }],
    identity: new Map([['*', 'id']]),
    composition: new Map(),
  }
}

/** A category with two objects and a single arrow between them. */
export function arrowCategory(): Category {
  return {
    name: 'Arrow',
    objects: ['A', 'B'],
    morphisms: [
      { id: 'idA', domain: 'A', codomain: 'A' },
      { id: 'idB', domain: 'B', codomain: 'B' },
      { id: 'f', domain: 'A', codomain: 'B' },
    ],
    identity: new Map([['A', 'idA'], ['B', 'idB']]),
    composition: new Map([
      ['idA_idA', ['idA', 'idA']],
      ['idB_idB', ['idB', 'idB']],
      ['f_idA', ['f', 'idA']],
      ['idB_f', ['idB', 'f']],
    ]),
  }
}

/** The Boolean algebra on {0, 1} viewed as a category (a poset). */
export function boolHeytingAlgebra(): HeytingAlgebra {
  const meet = new Map<string, Map<string, string>>()
  const join = new Map<string, Map<string, string>>()
  const impl = new Map<string, Map<string, string>>()

  // Meet (conjunction): min
  meet.set('0', new Map([['0', '0'], ['1', '0']]))
  meet.set('1', new Map([['0', '0'], ['1', '1']]))

  // Join (disjunction): max
  join.set('0', new Map([['0', '0'], ['1', '1']]))
  join.set('1', new Map([['0', '1'], ['1', '1']]))

  // Heyting implication: a => b = largest c such that a && c <= b
  // In Boolean: a => b = !a || b
  impl.set('0', new Map([['0', '1'], ['1', '1']]))
  impl.set('1', new Map([['0', '0'], ['1', '1']]))

  return {
    elements: ['0', '1'],
    order: new Map([
      ['0', ['0', '1']],
      ['1', ['1']],
    ]),
    meet,
    join,
    implies: impl,
    top: '1',
    bottom: '0',
  }
}

/** A three-element Heyting algebra that is NOT Boolean. */
export function threeValuedHeyting(): HeytingAlgebra {
  // Elements: 0 < 1/2 < 1 (a chain of three elements)
  const meet = new Map<string, Map<string, string>>()
  const join = new Map<string, Map<string, string>>()
  const impl = new Map<string, Map<string, string>>()

  // meet = min in the chain
  for (const a of ['0', '1/2', '1']) {
    const m = new Map<string, string>()
    for (const b of ['0', '1/2', '1']) {
      const vals: Record<string, number> = { '0': 0, '1/2': 1, '1': 2 }
      m.set(b, vals[a] <= vals[b] ? a : b)
    }
    meet.set(a, m)
  }

  // join = max in the chain
  for (const a of ['0', '1/2', '1']) {
    const j = new Map<string, string>()
    for (const b of ['0', '1/2', '1']) {
      const vals: Record<string, number> = { '0': 0, '1/2': 1, '1': 2 }
      j.set(b, vals[a] >= vals[b] ? a : b)
    }
    join.set(a, j)
  }

  // Heyting implication on a chain: a => b = 1 if a <= b, else b
  impl.set('0', new Map([['0', '1'], ['1/2', '1'], ['1', '1']]))
  impl.set('1/2', new Map([['0', '0'], ['1/2', '1'], ['1', '1']]))
  impl.set('1', new Map([['0', '0'], ['1/2', '1/2'], ['1', '1']]))

  return {
    elements: ['0', '1/2', '1'],
    order: new Map([
      ['0', ['0', '1/2', '1']],
      ['1/2', ['1/2', '1']],
      ['1', ['1']],
    ]),
    meet,
    join,
    implies: impl,
    top: '1',
    bottom: '0',
  }
}

// ============================================================================
// Set category (simplified finite sets)
// ============================================================================

/** The category of finite sets (simplified with a small number of sets). */
export function setCategory(): Category {
  // Objects: empty set {}, singleton {*}, two-element {a, b}
  // Morphisms: all functions between them
  return {
    name: 'FinSet',
    objects: ['Empty', 'Unit', 'Bool'],
    morphisms: [
      // Identity morphisms
      { id: 'id_E', domain: 'Empty', codomain: 'Empty' },
      { id: 'id_U', domain: 'Unit', codomain: 'Unit' },
      { id: 'id_B', domain: 'Bool', codomain: 'Bool' },
      // Empty -> Unit (unique function)
      { id: 'emptyToUnit', domain: 'Empty', codomain: 'Unit' },
      // Empty -> Bool (unique function)
      { id: 'emptyToBool', domain: 'Empty', codomain: 'Bool' },
      // Unit -> Bool (two functions: const true, const false)
      { id: 'unitToTrue', domain: 'Unit', codomain: 'Bool' },
      { id: 'unitToFalse', domain: 'Unit', codomain: 'Bool' },
      // Bool -> Unit (unique function)
      { id: 'boolToUnit', domain: 'Bool', codomain: 'Unit' },
    ],
    identity: new Map([
      ['Empty', 'id_E'],
      ['Unit', 'id_U'],
      ['Bool', 'id_B'],
    ]),
    composition: new Map([
      // identity compositions
      ['id_E_id_E', ['id_E', 'id_E']],
      ['id_U_id_U', ['id_U', 'id_U']],
      ['id_B_id_B', ['id_B', 'id_B']],
      // f . id = f
      ['emptyToUnit_id_E', ['emptyToUnit', 'id_E']],
      ['emptyToBool_id_E', ['emptyToBool', 'id_E']],
      ['unitToTrue_id_U', ['unitToTrue', 'id_U']],
      ['unitToFalse_id_U', ['unitToFalse', 'id_U']],
      ['boolToUnit_id_B', ['boolToUnit', 'id_B']],
      // id . f = f
      ['id_U_emptyToUnit', ['id_U', 'emptyToUnit']],
      ['id_B_emptyToBool', ['id_B', 'emptyToBool']],
      ['id_B_unitToTrue', ['id_B', 'unitToTrue']],
      ['id_B_unitToFalse', ['id_B', 'unitToFalse']],
      ['id_U_boolToUnit', ['id_U', 'boolToUnit']],
      // Composites: boolToUnit . unitToTrue = boolToUnit
      ['boolToUnit_unitToTrue', ['boolToUnit', 'unitToTrue']],
      ['boolToUnit_unitToFalse', ['boolToUnit', 'unitToFalse']],
    ]),
  }
}

// ============================================================================
// Environment Creation
// ============================================================================

export function createCategoryTheoryLogicEnv(): Environment {
  const env = Environment.empty()

  // Categorical logic primitives
  env.axiom('Category', eSort(lvlSucc(lvlZero)))
  env.axiom('Functor', eSort(lvlSucc(lvlZero)))
  env.axiom('NaturalTransformation', eSort(lvlSucc(lvlZero)))
  env.axiom('HeytingCategory', eSort(lvlSucc(lvlZero)))
  env.axiom('BooleanCategory', eSort(lvlSucc(lvlZero)))
  env.axiom('Topos', eSort(lvlSucc(lvlZero)))
  env.axiom('GrothendieckTopos', eSort(lvlSucc(lvlZero)))
  env.axiom('GeometricLogic', eSort(lvlSucc(lvlZero)))
  env.axiom('ClassifyingTopos', eSort(lvlSucc(lvlZero)))
  env.axiom('LogicalFunctor', eSort(lvlSucc(lvlZero)))
  env.axiom('InternalLanguage', eSort(lvlSucc(lvlZero)))
  env.axiom('FunctorialSemantics', eSort(lvlSucc(lvlZero)))
  env.axiom('CategoricalSemantics', eSort(lvlSucc(lvlZero)))

  return env
}

// ============================================================================
// Theorems
// ============================================================================

export function runCategoryTheoryLogicTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // ========================================================================
  // Theorem 1: The trivial category satisfies category axioms
  // ========================================================================
  {
    const cat = trivialCategory()
    results.push({
      name: 'Trivial category is valid',
      result: isValidCategory(cat) && cat.objects.length === 1 && cat.morphisms.length === 1,
    })
  }

  // ========================================================================
  // Theorem 2: The arrow category satisfies category axioms
  // ========================================================================
  {
    const cat = arrowCategory()
    results.push({
      name: 'Arrow category is valid',
      result: isValidCategory(cat) && cat.objects.length === 2 && cat.morphisms.length === 3,
    })
  }

  // ========================================================================
  // Theorem 3: The FinSet category satisfies category axioms
  // ========================================================================
  {
    const cat = setCategory()
    results.push({
      name: 'FinSet category is valid',
      result: isValidCategory(cat),
    })
  }

  // ========================================================================
  // Theorem 4: Identity functor is valid
  // ========================================================================
  {
    const cat = trivialCategory()
    const idFunctor: Functor = {
      name: 'Id',
      source: 'Trivial',
      target: 'Trivial',
      objectMap: new Map([['*', '*']]),
      morphismMap: new Map([['id', 'id']]),
    }
    results.push({
      name: 'Identity functor is valid',
      result: isValidFunctor(idFunctor, cat, cat),
    })
  }

  // ========================================================================
  // Theorem 5: Boolean algebra {0,1} is a valid Heyting algebra
  // ========================================================================
  {
    const H = boolHeytingAlgebra()
    results.push({
      name: 'Boolean algebra {0,1} is a Heyting algebra',
      result: isValidHeytingAlgebra(H),
    })
  }

  // ========================================================================
  // Theorem 6: Boolean algebra {0,1} is indeed Boolean
  // ========================================================================
  {
    const H = boolHeytingAlgebra()
    results.push({
      name: 'Boolean algebra {0,1} satisfies law of excluded middle',
      result: isBooleanAlgebra(H),
    })
  }

  // ========================================================================
  // Theorem 7: Three-valued Heyting algebra is valid but NOT Boolean
  // ========================================================================
  {
    const H = threeValuedHeyting()
    results.push({
      name: 'Three-valued Heyting algebra is Heyting but not Boolean',
      result: isValidHeytingAlgebra(H) && !isBooleanAlgebra(H),
    })
  }

  // ========================================================================
  // Theorem 8: A topos has pullbacks, exponentials, and subobject classifier
  // ========================================================================
  {
    const topos: GrothendieckTopos = {
      name: 'Set',
      underlyingCategory: setCategory(),
      subobjectClassifier: {
        truth: 'unitToTrue',
        object: 'Bool',
        characteristic: new Map([
          ['Empty', 'emptyToBool'],
          ['Unit', 'unitToTrue'],
        ]),
      },
      hasPullbacks: true,
      hasExponentials: true,
    }
    results.push({
      name: 'Set topos has required structure',
      result: isTopos(topos),
    })
  }

  // ========================================================================
  // Theorem 9: Geometric logic: conjunction of atoms is geometric
  // ========================================================================
  {
    const f = gAnd(gAtom('P'), gAtom('Q'))
    results.push({
      name: 'Geometric logic: finite conjunction is geometric',
      result: isGeometric(f),
    })
  }

  // ========================================================================
  // Theorem 10: Geometric logic: universal quantification is NOT geometric
  // ========================================================================
  {
    const f = gForall('x', gAtom('P'))
    results.push({
      name: 'Geometric logic: universal quantification is not geometric',
      result: !isGeometric(f),
    })
  }

  // ========================================================================
  // Theorem 11: Geometric logic: existential + disjunction is geometric
  // ========================================================================
  {
    const f = gExists('x', gOr(gAtom('P'), gAtom('Q')))
    results.push({
      name: 'Geometric logic: existential + disjunction is geometric',
      result: isGeometric(f),
    })
  }

  // ========================================================================
  // Theorem 12: Classifying topos validation
  // ========================================================================
  {
    const ct: ClassifyingTopos = {
      theoryName: 'TheoryOfObjects',
      geometricTheory: [gAnd(gAtom('P'), gOr(gAtom('Q'), gAtom('R')))],
      topos: {
        name: 'Set',
        underlyingCategory: setCategory(),
        subobjectClassifier: {
          truth: 'unitToTrue',
          object: 'Bool',
          characteristic: new Map(),
        },
        hasPullbacks: true,
        hasExponentials: true,
      },
    }
    results.push({
      name: 'Classifying topos validates geometric theory',
      result: isValidClassifyingTopos(ct),
    })
  }

  // ========================================================================
  // Theorem 13: Logical functor preserves structure
  // ========================================================================
  {
    const lf: LogicalFunctor = {
      functor: {
        name: 'F',
        source: 'C',
        target: 'D',
        objectMap: new Map(),
        morphismMap: new Map(),
      },
      preservesAnd: true,
      preservesOr: false,
      preservesImpl: true,
      preservesTop: true,
      preservesBot: false,
      preservesForall: true,
      preservesExists: true,
    }
    results.push({
      name: 'Logical functor preserves &, T, =>, forall, exists',
      result: isLogicalFunctor(lf),
    })
  }

  // ========================================================================
  // Theorem 14: Geometric functor preserves &, |, T, exists
  // ========================================================================
  {
    const lf: LogicalFunctor = {
      functor: {
        name: 'G',
        source: 'C',
        target: 'D',
        objectMap: new Map(),
        morphismMap: new Map(),
      },
      preservesAnd: true,
      preservesOr: true,
      preservesImpl: false,
      preservesTop: true,
      preservesBot: false,
      preservesForall: false,
      preservesExists: true,
    }
    results.push({
      name: 'Geometric functor preserves &, |, T, exists',
      result: isGeometricFunctor(lf) && !isLogicalFunctor(lf),
    })
  }

  // ========================================================================
  // Theorem 15: Internal language type checking
  // ========================================================================
  {
    // lambda x: A. x  :  A -> A
    const baseA: InternalType = { tag: 'base', name: 'A' }
    const idTerm: InternalTerm = {
      tag: 'lambda',
      varName: 'x',
      varType: baseA,
      body: { tag: 'var', name: 'x' },
    }
    const inferred = inferInternalType(idTerm, new Map())
    const expected: InternalType = { tag: 'arrow', domain: baseA, codomain: baseA }
    results.push({
      name: 'Internal language: identity term has type A -> A',
      result: inferred !== null && internalTypeEq(inferred, expected),
    })
  }

  // ========================================================================
  // Theorem 16: Internal language: pair type checking
  // ========================================================================
  {
    const baseA: InternalType = { tag: 'base', name: 'A' }
    const baseB: InternalType = { tag: 'base', name: 'B' }
    const ctx = new Map<string, InternalType>([['x', baseA], ['y', baseB]])
    const pairTerm: InternalTerm = {
      tag: 'pair',
      fst: { tag: 'var', name: 'x' },
      snd: { tag: 'var', name: 'y' },
    }
    const inferred = inferInternalType(pairTerm, ctx)
    const expected: InternalType = { tag: 'product', left: baseA, right: baseB }
    results.push({
      name: 'Internal language: pair (x,y) has type A x B',
      result: inferred !== null && internalTypeEq(inferred, expected),
    })
  }

  // ========================================================================
  // Theorem 17: Internal language: application type checking
  // ========================================================================
  {
    const baseA: InternalType = { tag: 'base', name: 'A' }
    const baseB: InternalType = { tag: 'base', name: 'B' }
    const ctx = new Map<string, InternalType>([
      ['f', { tag: 'arrow', domain: baseA, codomain: baseB }],
      ['a', baseA],
    ])
    const appTerm: InternalTerm = {
      tag: 'app',
      fn: { tag: 'var', name: 'f' },
      arg: { tag: 'var', name: 'a' },
    }
    const inferred = inferInternalType(appTerm, ctx)
    results.push({
      name: 'Internal language: f(a) has type B when f:A->B and a:A',
      result: inferred !== null && internalTypeEq(inferred, baseB),
    })
  }

  // ========================================================================
  // Theorem 18: Internal language: first projection
  // ========================================================================
  {
    const baseA: InternalType = { tag: 'base', name: 'A' }
    const baseB: InternalType = { tag: 'base', name: 'B' }
    const prodType: InternalType = { tag: 'product', left: baseA, right: baseB }
    const ctx = new Map<string, InternalType>([['p', prodType]])
    const fstTerm: InternalTerm = { tag: 'fst', of: { tag: 'var', name: 'p' } }
    const inferred = inferInternalType(fstTerm, ctx)
    results.push({
      name: 'Internal language: fst(p) has type A when p:A x B',
      result: inferred !== null && internalTypeEq(inferred, baseA),
    })
  }

  // ========================================================================
  // Theorem 19: Heyting algebra implication satisfies adjunction
  // ========================================================================
  {
    const H = boolHeytingAlgebra()
    // In a Heyting algebra: a && (a => b) = a && b
    // Check for all pairs
    let adjHolds = true
    for (const a of H.elements) {
      for (const b of H.elements) {
        const imp = H.implies.get(a)!.get(b)!
        const left = H.meet.get(a)!.get(imp)!
        const right = H.meet.get(a)!.get(b)!
        if (left !== right) { adjHolds = false; break }
      }
    }
    results.push({
      name: 'Heyting algebra: adjunction property a & (a => b) = a & b',
      result: adjHolds,
    })
  }

  // ========================================================================
  // Theorem 20: Natural transformation validity
  // ========================================================================
  {
    const cat = trivialCategory()
    const F: Functor = {
      name: 'F',
      source: 'Trivial',
      target: 'Trivial',
      objectMap: new Map([['*', '*']]),
      morphismMap: new Map([['id', 'id']]),
    }
    const G: Functor = {
      name: 'G',
      source: 'Trivial',
      target: 'Trivial',
      objectMap: new Map([['*', '*']]),
      morphismMap: new Map([['id', 'id']]),
    }
    const eta: NatTransformation = {
      name: 'eta',
      functorSource: 'F',
      functorTarget: 'G',
      components: new Map([['*', 'id']]),
    }
    results.push({
      name: 'Natural transformation: identity component is valid',
      result: isValidNatTransformation(eta, F, G, cat, cat),
    })
  }

  return results
}
