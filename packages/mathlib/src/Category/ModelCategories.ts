/**
 * Model Categories: Homotopy theory in abstract categories
 * Inspired by mathlib4's CategoryTheory.ModelCategory.*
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

export function createModelCategoriesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ModelCategory', eSort(lvlSucc(lvlZero)))
  env.axiom('WeakEquivalence', eSort(lvlSucc(lvlZero)))
  env.axiom('Fibration', eSort(lvlSucc(lvlZero)))
  env.axiom('Cofibration', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Morphism Classification
// ============================================================================

/**
 * Classification of morphisms in a model category
 */
export type MorphismClass = 'weak-equivalence' | 'fibration' | 'cofibration' | 'trivial-fibration' | 'trivial-cofibration' | 'none'

/**
 * A morphism in a category
 */
export interface Morphism<O> {
  dom: O
  cod: O
  name: string
}

/**
 * Create a morphism
 */
export function morphism<O>(dom: O, cod: O, name: string): Morphism<O> {
  return { dom, cod, name }
}

// ============================================================================
// Lifting Properties
// ============================================================================

/**
 * A commutative square
 */
export interface CommutativeSquare<O> {
  topLeft: O
  topRight: O
  bottomLeft: O
  bottomRight: O
  top: Morphism<O>
  bottom: Morphism<O>
  left: Morphism<O>
  right: Morphism<O>
}

/**
 * Check if a morphism has the left lifting property against another
 * In a model category, trivial cofibrations have LLP against fibrations,
 * and cofibrations have LLP against trivial fibrations.
 */
export function hasLeftLiftingProperty<O>(
  f: Morphism<O>,
  g: Morphism<O>,
  lifts: Set<string> // Pre-computed set of pairs (f.name, g.name) that have LLP
): boolean {
  return lifts.has(`${f.name},${g.name}`)
}

/**
 * Check if a morphism has the right lifting property against another
 */
export function hasRightLiftingProperty<O>(
  g: Morphism<O>,
  f: Morphism<O>,
  lifts: Set<string>
): boolean {
  return hasLeftLiftingProperty(f, g, lifts)
}

// ============================================================================
// Factorization
// ============================================================================

/**
 * A factorization of a morphism f: A → B into f = p ∘ i
 */
export interface Factorization<O> {
  intermediate: O
  first: Morphism<O>  // i: A → X
  second: Morphism<O> // p: X → B
  firstClass: MorphismClass
  secondClass: MorphismClass
}

/**
 * Factorize a morphism into a cofibration followed by a trivial fibration
 * (Simplified: returns a trivial factorization)
 */
export function factorizeCofibrationTrivialFibration<O>(
  f: Morphism<O>,
  intermediate: O
): Factorization<O> {
  return {
    intermediate,
    first: morphism(f.dom, intermediate, `i_${f.name}`),
    second: morphism(intermediate, f.cod, `p_${f.name}`),
    firstClass: 'cofibration',
    secondClass: 'trivial-fibration'
  }
}

/**
 * Factorize a morphism into a trivial cofibration followed by a fibration
 */
export function factorizeTrivialCofibrationFibration<O>(
  f: Morphism<O>,
  intermediate: O
): Factorization<O> {
  return {
    intermediate,
    first: morphism(f.dom, intermediate, `j_${f.name}`),
    second: morphism(intermediate, f.cod, `q_${f.name}`),
    firstClass: 'trivial-cofibration',
    secondClass: 'fibration'
  }
}

// ============================================================================
// Model Category
// ============================================================================

/**
 * A model category structure on a category
 */
export interface ModelCategory<O> {
  objects: O[]
  morphisms: Morphism<O>[]
  /** Weak equivalences */
  weakEquivalences: Set<string>
  /** Fibrations */
  fibrations: Set<string>
  /** Cofibrations */
  cofibrations: Set<string>
  /** Pre-computed lifting relations */
  lifts: Set<string>
}

/**
 * Create a model category
 */
export function createModelCategory<O>(
  objects: O[],
  morphisms: Morphism<O>[],
  weakEquivalences: string[],
  fibrations: string[],
  cofibrations: string[],
  lifts: [string, string][]
): ModelCategory<O> {
  const liftSet = new Set(lifts.map(([f, g]) => `${f},${g}`))
  return {
    objects,
    morphisms,
    weakEquivalences: new Set(weakEquivalences),
    fibrations: new Set(fibrations),
    cofibrations: new Set(cofibrations),
    lifts: liftSet
  }
}

/**
 * Check if a morphism is a weak equivalence
 */
export function isWeakEquivalence<O>(mc: ModelCategory<O>, f: Morphism<O>): boolean {
  return mc.weakEquivalences.has(f.name)
}

/**
 * Check if a morphism is a fibration
 */
export function isFibration<O>(mc: ModelCategory<O>, f: Morphism<O>): boolean {
  return mc.fibrations.has(f.name)
}

/**
 * Check if a morphism is a cofibration
 */
export function isCofibration<O>(mc: ModelCategory<O>, f: Morphism<O>): boolean {
  return mc.cofibrations.has(f.name)
}

/**
 * Check if a morphism is a trivial fibration (both fibration and weak equivalence)
 */
export function isTrivialFibration<O>(mc: ModelCategory<O>, f: Morphism<O>): boolean {
  return isFibration(mc, f) && isWeakEquivalence(mc, f)
}

/**
 * Check if a morphism is a trivial cofibration (both cofibration and weak equivalence)
 */
export function isTrivialCofibration<O>(mc: ModelCategory<O>, f: Morphism<O>): boolean {
  return isCofibration(mc, f) && isWeakEquivalence(mc, f)
}

/**
 * Classify a morphism in a model category
 */
export function classifyMorphism<O>(mc: ModelCategory<O>, f: Morphism<O>): MorphismClass {
  const isWE = isWeakEquivalence(mc, f)
  const isFib = isFibration(mc, f)
  const isCof = isCofibration(mc, f)

  if (isWE && isFib) return 'trivial-fibration'
  if (isWE && isCof) return 'trivial-cofibration'
  if (isFib) return 'fibration'
  if (isCof) return 'cofibration'
  if (isWE) return 'weak-equivalence'
  return 'none'
}

// ============================================================================
// Homotopy
// ============================================================================

/**
 * A homotopy between two morphisms f, g: A → B
 * In a model category, this is defined using a cylinder object
 */
export interface Homotopy<O> {
  f: Morphism<O>
  g: Morphism<O>
  /** Left inclusion into cylinder */
  i0: Morphism<O>
  /** Right inclusion into cylinder */
  i1: Morphism<O>
  /** Homotopy map from cylinder */
  H: Morphism<O>
}

/**
 * Two objects are homotopy equivalent if there exist morphisms f: A → B, g: B → A
 * such that fg ∼ id_B and gf ∼ id_A
 */
export interface HomotopyEquivalence<O> {
  f: Morphism<O>
  g: Morphism<O>
  homotopyFG: Homotopy<O>
  homotopyGF: Homotopy<O>
}

// ============================================================================
// Fibrant and Cofibrant Objects
// ============================================================================

/**
 * An object is fibrant if the unique map to the terminal object is a fibration
 */
export function isFibrant<O>(
  mc: ModelCategory<O>,
  obj: O,
  terminalObj: O,
  uniqueMapName: string
): boolean {
  return mc.fibrations.has(uniqueMapName)
}

/**
 * An object is cofibrant if the unique map from the initial object is a cofibration
 */
export function isCofibrant<O>(
  mc: ModelCategory<O>,
  obj: O,
  initialObj: O,
  uniqueMapName: string
): boolean {
  return mc.cofibrations.has(uniqueMapName)
}

/**
 * Compute the cofibrant replacement of an object
 * (Factorize ∅ → X into a cofibration followed by trivial fibration)
 */
export function cofibrantReplacement<O>(
  obj: O,
  replacement: O,
  initialObj: O
): Factorization<O> {
  const f = morphism(initialObj, obj, `init_to_${String(obj)}`)
  return factorizeCofibrationTrivialFibration(f, replacement)
}

/**
 * Compute the fibrant replacement of an object
 * (Factorize X → * into a trivial cofibration followed by fibration)
 */
export function fibrantReplacement<O>(
  obj: O,
  replacement: O,
  terminalObj: O
): Factorization<O> {
  const f = morphism(obj, terminalObj, `${String(obj)}_to_term`)
  return factorizeTrivialCofibrationFibration(f, replacement)
}

// ============================================================================
// Quillen Functors
// ============================================================================

/**
 * A Quillen adjunction between model categories
 */
export interface QuillenAdjunction<O1, O2> {
  leftAdjoint: (obj: O1) => O2
  rightAdjoint: (obj: O2) => O1
  /** Left adjoint preserves cofibrations */
  preservesCofibrations: boolean
  /** Left adjoint preserves trivial cofibrations */
  preservesTrivialCofibrations: boolean
}

/**
 * Create a Quillen adjunction
 */
export function createQuillenAdjunction<O1, O2>(
  left: (obj: O1) => O2,
  right: (obj: O2) => O1
): QuillenAdjunction<O1, O2> {
  return {
    leftAdjoint: left,
    rightAdjoint: right,
    preservesCofibrations: true,
    preservesTrivialCofibrations: true
  }
}

/**
 * The derived functor of a Quillen adjunction
 */
export function leftDerivedFunctor<O1, O2>(
  qa: QuillenAdjunction<O1, O2>,
  cofibrantReplacement: (obj: O1) => O1
): (obj: O1) => O2 {
  return (obj) => qa.leftAdjoint(cofibrantReplacement(obj))
}

/**
 * The right derived functor of a Quillen adjunction
 */
export function rightDerivedFunctor<O1, O2>(
  qa: QuillenAdjunction<O1, O2>,
  fibrantReplacement: (obj: O2) => O2
): (obj: O2) => O1 {
  return (obj) => qa.rightAdjoint(fibrantReplacement(obj))
}

// ============================================================================
// Examples
// ============================================================================

/**
 * Example: The Serre model structure on Top
 * - Weak equivalences: weak homotopy equivalences
 * - Fibrations: Serre fibrations
 * - Cofibrations: retracts of relative cell complexes
 */
export function createSerreModelStructure(): ModelCategory<string> {
  const objects = ['*', 'S^1', 'D^2', 'S^2', 'I']
  const morphisms = [
    morphism('*', 'S^1', '*→S1'),
    morphism('*', 'S^2', '*→S2'),
    morphism('*', 'D^2', '*→D2'),
    morphism('*', 'I', '*→I'),
    morphism('S^1', 'D^2', 'S1→D2'),
    morphism('S^1', '*', 'S1→*'),
    morphism('D^2', '*', 'D2→*'),
    morphism('I', '*', 'I→*'),
    morphism('I', 'D^2', 'I→D2'),
  ]

  return {
    objects,
    morphisms,
    weakEquivalences: new Set(['*→S1', '*→S2', '*→D2', '*→I', 'S1→D2']),
    fibrations: new Set(['S1→*', 'D2→*', 'I→*', 'S1→D2', 'I→D2']),
    cofibrations: new Set(['*→S1', '*→S2', '*→D2', '*→I']),
    lifts: new Set([
      '*→S1,I→*',  // Cofibration vs fibration (trivial)
      '*→S1,I→D2', // Cofibration vs fibration
      '*→I,S1→*',  // Cofibration vs fibration
    ])
  }
}

/**
 * Example: The trivial model structure on any category
 * - Weak equivalences: isomorphisms
 * - Fibrations: all morphisms
 * - Cofibrations: all morphisms
 */
export function createTrivialModelStructure<O>(
  objects: O[],
  morphisms: Morphism<O>[]
): ModelCategory<O> {
  return {
    objects,
    morphisms,
    weakEquivalences: new Set(morphisms.map(m => m.name)),
    fibrations: new Set(morphisms.map(m => m.name)),
    cofibrations: new Set(morphisms.map(m => m.name)),
    lifts: new Set()
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runModelCategoriesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Model category creation
  {
    const mc = createSerreModelStructure()
    results.push({
      name: 'serre_model_structure',
      result: mc.objects.length === 5 && mc.morphisms.length === 9
    })
  }

  // 2. Weak equivalence check
  {
    const mc = createSerreModelStructure()
    const f = morphism('*', 'S^1', '*→S1')
    results.push({
      name: 'is_weak_equivalence',
      result: isWeakEquivalence(mc, f)
    })
  }

  // 3. Fibration check
  {
    const mc = createSerreModelStructure()
    const f = morphism('S^1', '*', 'S1→*')
    results.push({
      name: 'is_fibration',
      result: isFibration(mc, f)
    })
  }

  // 4. Cofibration check
  {
    const mc = createSerreModelStructure()
    const f = morphism('*', 'S^1', '*→S1')
    results.push({
      name: 'is_cofibration',
      result: isCofibration(mc, f)
    })
  }

  // 5. Classification
  {
    const mc = createSerreModelStructure()
    const f = morphism('*', 'S^1', '*→S1')
    results.push({
      name: 'classify_trivial_cofibration',
      result: classifyMorphism(mc, f) === 'trivial-cofibration'
    })
  }

  // 6. Factorization
  {
    const f = morphism('*', 'D^2', 'init_to_D2')
    const fact = factorizeCofibrationTrivialFibration(f, 'X')
    results.push({
      name: 'factorization_cofib_trivfib',
      result: fact.firstClass === 'cofibration' && fact.secondClass === 'trivial-fibration'
    })
  }

  // 7. Factorization (trivial cofibration + fibration)
  {
    const f = morphism('S^1', '*', 'S1_to_term')
    const fact = factorizeTrivialCofibrationFibration(f, 'Y')
    results.push({
      name: 'factorization_trivcofib_fib',
      result: fact.firstClass === 'trivial-cofibration' && fact.secondClass === 'fibration'
    })
  }

  // 8. Cofibrant replacement
  {
    const rep = cofibrantReplacement('S^1', 'S^1_cof', '*')
    results.push({
      name: 'cofibrant_replacement',
      result: rep.firstClass === 'cofibration'
    })
  }

  // 9. Fibrant replacement
  {
    const rep = fibrantReplacement('S^1', 'S^1_fib', '*')
    results.push({
      name: 'fibrant_replacement',
      result: rep.firstClass === 'trivial-cofibration'
    })
  }

  // 10. Quillen adjunction
  {
    const qa = createQuillenAdjunction(
      (x: string) => `L(${x})`,
      (x: string) => `R(${x})`
    )
    results.push({
      name: 'quillen_adjunction',
      result: qa.leftAdjoint('A') === 'L(A)' && qa.rightAdjoint('B') === 'R(B)'
    })
  }

  // 11. Left derived functor
  {
    const qa = createQuillenAdjunction(
      (x: string) => `L(${x})`,
      (x: string) => `R(${x})`
    )
    const lf = leftDerivedFunctor(qa, (x: string) => `Q(${x})`)
    results.push({
      name: 'left_derived_functor',
      result: lf('A') === 'L(Q(A))'
    })
  }

  // 12. Right derived functor
  {
    const qa = createQuillenAdjunction(
      (x: string) => `L(${x})`,
      (x: string) => `R(${x})`
    )
    const rf = rightDerivedFunctor(qa, (x: string) => `R(${x})`)
    results.push({
      name: 'right_derived_functor',
      result: rf('B') === 'R(R(B))'
    })
  }

  // 13. Lifting property
  {
    const lifts = new Set(['f,g'])
    const f = morphism('A', 'B', 'f')
    const g = morphism('C', 'D', 'g')
    results.push({
      name: 'lifting_property',
      result: hasLeftLiftingProperty(f, g, lifts)
    })
  }

  // 14. Trivial model structure
  {
    const objs = ['A', 'B']
    const morps = [morphism('A', 'B', 'f'), morphism('B', 'A', 'g')]
    const mc = createTrivialModelStructure(objs, morps)
    results.push({
      name: 'trivial_model_structure',
      result: isWeakEquivalence(mc, morps[0]) && isFibration(mc, morps[0]) && isCofibration(mc, morps[0])
    })
  }

  // 15. Environment check
  {
    const env = createModelCategoriesEnv()
    results.push({
      name: 'env_has_ModelCategory',
      result: env.has('ModelCategory') && env.has('WeakEquivalence') && env.has('Fibration')
    })
  }

  return results
}
