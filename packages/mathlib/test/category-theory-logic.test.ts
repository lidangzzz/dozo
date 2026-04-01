/**
 * Tests for Category Theory Logic module
 */

import { describe, it, expect } from 'vitest'
import {
  // Types
  type Category,
  type Morphism,
  type Functor,
  type NatTransformation,
  type HeytingAlgebra,
  type SubobjectClassifier,
  type GrothendieckTopos,
  type GeometricFormula,
  type ClassifyingTopos,
  type LogicalFunctor,
  type InternalType,
  type InternalTerm,
  // Category constructors and validators
  makeCategory,
  isValidCategory,
  // Functor
  isValidFunctor,
  // Natural transformation
  isValidNatTransformation,
  // Heyting algebra
  isValidHeytingAlgebra,
  isBooleanAlgebra,
  // Topos
  isTopos,
  // Geometric logic smart constructors
  gAtom,
  gTop,
  gBot,
  gAnd,
  gOr,
  gExists,
  gForall,
  // Geometric logic checker
  isGeometric,
  // Classifying topos
  isValidClassifyingTopos,
  // Logical / geometric functor
  isLogicalFunctor,
  isGeometricFunctor,
  // Internal language
  inferInternalType,
  // Pre-built categories and algebras
  trivialCategory,
  arrowCategory,
  boolHeytingAlgebra,
  threeValuedHeyting,
  setCategory,
  // Environment
  createCategoryTheoryLogicEnv,
  // Theorems runner
  runCategoryTheoryLogicTheorems,
} from '../src/Logic/CategoryTheoryLogic'

// ============================================================================
// Helpers
// ============================================================================

/** Build a simple invalid category (bad domain reference). */
function makeInvalidCategory(): Category {
  return {
    name: 'BadCat',
    objects: ['A'],
    morphisms: [{ id: 'f', domain: 'A', codomain: 'Z' }], // 'Z' not in objects
    identity: new Map([['A', 'f']]),
    composition: new Map(),
  }
}

// ============================================================================
// Tests
// ============================================================================

describe('CategoryTheoryLogic: Environment', () => {
  it('should create environment with all categorical logic axioms', () => {
    const env = createCategoryTheoryLogicEnv()
    expect(env.has('Category')).toBe(true)
    expect(env.has('Functor')).toBe(true)
    expect(env.has('NaturalTransformation')).toBe(true)
    expect(env.has('HeytingCategory')).toBe(true)
    expect(env.has('BooleanCategory')).toBe(true)
    expect(env.has('Topos')).toBe(true)
    expect(env.has('GrothendieckTopos')).toBe(true)
    expect(env.has('GeometricLogic')).toBe(true)
    expect(env.has('ClassifyingTopos')).toBe(true)
    expect(env.has('LogicalFunctor')).toBe(true)
    expect(env.has('InternalLanguage')).toBe(true)
    expect(env.has('FunctorialSemantics')).toBe(true)
    expect(env.has('CategoricalSemantics')).toBe(true)
  })

  it('should have all entries marked as axioms', () => {
    const env = createCategoryTheoryLogicEnv()
    const axiomNames = [
      'Category', 'Functor', 'NaturalTransformation', 'HeytingCategory',
      'BooleanCategory', 'Topos', 'GrothendieckTopos', 'GeometricLogic',
      'ClassifyingTopos', 'LogicalFunctor', 'InternalLanguage',
      'FunctorialSemantics', 'CategoricalSemantics',
    ]
    for (const name of axiomNames) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('CategoryTheoryLogic: makeCategory and isValidCategory', () => {
  it('should construct a category with makeCategory', () => {
    const cat = makeCategory(
      'Test',
      ['A', 'B'],
      [
        { id: 'idA', domain: 'A', codomain: 'A' },
        { id: 'idB', domain: 'B', codomain: 'B' },
      ],
      new Map([['A', 'idA'], ['B', 'idB']]),
      new Map([
        ['idA_idA', ['idA', 'idA']],
        ['idB_idB', ['idB', 'idB']],
      ]),
    )
    expect(cat.name).toBe('Test')
    expect(cat.objects).toEqual(['A', 'B'])
    expect(cat.morphisms.length).toBe(2)
  })

  it('should validate the trivial category', () => {
    const cat = trivialCategory()
    expect(isValidCategory(cat)).toBe(true)
  })

  it('should validate the arrow category', () => {
    const cat = arrowCategory()
    expect(isValidCategory(cat)).toBe(true)
  })

  it('should validate the FinSet category', () => {
    const cat = setCategory()
    expect(isValidCategory(cat)).toBe(true)
  })

  it('should reject a category with invalid morphism domains/codomains', () => {
    expect(isValidCategory(makeInvalidCategory())).toBe(false)
  })

  it('should reject a category with missing identity morphisms', () => {
    const cat: Category = {
      name: 'NoId',
      objects: ['A'],
      morphisms: [{ id: 'idA', domain: 'A', codomain: 'A' }],
      identity: new Map(), // missing identity for A
      composition: new Map(),
    }
    expect(isValidCategory(cat)).toBe(false)
  })

  it('should validate a manually constructed two-object category', () => {
    const cat = makeCategory(
      'TwoObj',
      ['X', 'Y'],
      [
        { id: 'idX', domain: 'X', codomain: 'X' },
        { id: 'idY', domain: 'Y', codomain: 'Y' },
      ],
      new Map([['X', 'idX'], ['Y', 'idY']]),
      new Map([
        ['idX_idX', ['idX', 'idX']],
        ['idY_idY', ['idY', 'idY']],
      ]),
    )
    expect(isValidCategory(cat)).toBe(true)
  })
})

describe('CategoryTheoryLogic: Pre-built categories', () => {
  it('trivialCategory has one object and one morphism', () => {
    const cat = trivialCategory()
    expect(cat.objects).toEqual(['*'])
    expect(cat.morphisms.length).toBe(1)
    expect(cat.morphisms[0].id).toBe('id')
    expect(cat.identity.get('*')).toBe('id')
  })

  it('arrowCategory has two objects and three morphisms', () => {
    const cat = arrowCategory()
    expect(cat.objects).toEqual(['A', 'B'])
    expect(cat.morphisms.length).toBe(3)
    expect(cat.identity.get('A')).toBe('idA')
    expect(cat.identity.get('B')).toBe('idB')
  })

  it('setCategory has three objects: Empty, Unit, Bool', () => {
    const cat = setCategory()
    expect(cat.objects).toEqual(['Empty', 'Unit', 'Bool'])
    expect(cat.morphisms.length).toBe(8)
  })
})

describe('CategoryTheoryLogic: Functor validity', () => {
  it('should validate the identity functor on the trivial category', () => {
    const cat = trivialCategory()
    const idF: Functor = {
      name: 'Id',
      source: 'Trivial',
      target: 'Trivial',
      objectMap: new Map([['*', '*']]),
      morphismMap: new Map([['id', 'id']]),
    }
    expect(isValidFunctor(idF, cat, cat)).toBe(true)
  })

  it('should reject a functor that maps to a non-existent object', () => {
    const src = trivialCategory()
    const tgt = arrowCategory()
    const badF: Functor = {
      name: 'Bad',
      source: 'Trivial',
      target: 'Arrow',
      objectMap: new Map([['*', 'C']]), // 'C' not in Arrow objects
      morphismMap: new Map(),
    }
    expect(isValidFunctor(badF, src, tgt)).toBe(false)
  })

  it('should reject a functor that does not preserve domains/codomains', () => {
    const src = arrowCategory()
    const tgt = arrowCategory()
    const badF: Functor = {
      name: 'BadDom',
      source: 'Arrow',
      target: 'Arrow',
      objectMap: new Map([['A', 'B'], ['B', 'A']]), // swap
      morphismMap: new Map([
        ['idA', 'idA'], // idA: A->A maps to idA: A->A but objectMap says A->B
      ]),
    }
    expect(isValidFunctor(badF, src, tgt)).toBe(false)
  })

  it('should reject a functor with a source object not in the source category', () => {
    const src = trivialCategory()
    const tgt = trivialCategory()
    const badF: Functor = {
      name: 'BadSrc',
      source: 'Trivial',
      target: 'Trivial',
      objectMap: new Map([['Z', '*']]), // 'Z' not in source
      morphismMap: new Map(),
    }
    expect(isValidFunctor(badF, src, tgt)).toBe(false)
  })

  it('should validate an identity functor on the arrow category', () => {
    const cat = arrowCategory()
    const idF: Functor = {
      name: 'Id',
      source: 'Arrow',
      target: 'Arrow',
      objectMap: new Map([['A', 'A'], ['B', 'B']]),
      morphismMap: new Map([['idA', 'idA'], ['idB', 'idB'], ['f', 'f']]),
    }
    expect(isValidFunctor(idF, cat, cat)).toBe(true)
  })

  it('should reject a functor with a non-existent morphism mapping', () => {
    const cat = trivialCategory()
    const badF: Functor = {
      name: 'BadMor',
      source: 'Trivial',
      target: 'Trivial',
      objectMap: new Map([['*', '*']]),
      morphismMap: new Map([['nonexistent', 'id']]), // morphism doesn't exist
    }
    expect(isValidFunctor(badF, cat, cat)).toBe(false)
  })
})

describe('CategoryTheoryLogic: Natural Transformation', () => {
  it('should validate an identity natural transformation on the trivial category', () => {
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
    expect(isValidNatTransformation(eta, F, G, cat, cat)).toBe(true)
  })

  it('should reject a natural transformation with wrong domain', () => {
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
    const badEta: NatTransformation = {
      name: 'bad',
      functorSource: 'F',
      functorTarget: 'G',
      components: new Map([['*', 'nonexistent']]), // morphism doesn't exist
    }
    expect(isValidNatTransformation(badEta, F, G, cat, cat)).toBe(false)
  })

  it('should reject a natural transformation with a component for a non-source object', () => {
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
    const badEta: NatTransformation = {
      name: 'bad',
      functorSource: 'F',
      functorTarget: 'G',
      components: new Map([['Z', 'id']]), // 'Z' not in source objects
    }
    expect(isValidNatTransformation(badEta, F, G, cat, cat)).toBe(false)
  })

  it('should reject a natural transformation with wrong domain/codomain on components', () => {
    const src = arrowCategory()
    const tgt = arrowCategory()
    const F: Functor = {
      name: 'F',
      source: 'Arrow',
      target: 'Arrow',
      objectMap: new Map([['A', 'A'], ['B', 'B']]),
      morphismMap: new Map([['idA', 'idA'], ['idB', 'idB'], ['f', 'f']]),
    }
    const G: Functor = {
      name: 'G',
      source: 'Arrow',
      target: 'Arrow',
      objectMap: new Map([['A', 'A'], ['B', 'B']]),
      morphismMap: new Map([['idA', 'idA'], ['idB', 'idB'], ['f', 'f']]),
    }
    // Component at A should be A->A but we give f: A->B
    const badEta: NatTransformation = {
      name: 'bad',
      functorSource: 'F',
      functorTarget: 'G',
      components: new Map([['A', 'f']]), // f: A->B, but should be A->A
    }
    expect(isValidNatTransformation(badEta, F, G, src, tgt)).toBe(false)
  })
})

describe('CategoryTheoryLogic: Heyting Algebra', () => {
  it('should validate the Boolean Heyting algebra on {0,1}', () => {
    const H = boolHeytingAlgebra()
    expect(isValidHeytingAlgebra(H)).toBe(true)
  })

  it('should confirm {0,1} is a Boolean algebra', () => {
    const H = boolHeytingAlgebra()
    expect(isBooleanAlgebra(H)).toBe(true)
  })

  it('should validate the three-valued Heyting algebra', () => {
    const H = threeValuedHeyting()
    expect(isValidHeytingAlgebra(H)).toBe(true)
  })

  it('should confirm three-valued Heyting is NOT Boolean', () => {
    const H = threeValuedHeyting()
    expect(isBooleanAlgebra(H)).toBe(false)
  })

  it('should reject a Heyting algebra with non-commutative meet', () => {
    const badH: HeytingAlgebra = {
      elements: ['a', 'b'],
      order: new Map([['a', ['a', 'b']], ['b', ['b']]]),
      meet: new Map([
        ['a', new Map([['a', 'a'], ['b', 'a']])],
        ['b', new Map([['a', 'b'], ['b', 'b']])], // meet(b,a) = 'b' != meet(a,b) = 'a'
      ]),
      join: new Map([
        ['a', new Map([['a', 'a'], ['b', 'b']])],
        ['b', new Map([['a', 'b'], ['b', 'b']])],
      ]),
      implies: new Map([
        ['a', new Map([['a', 'a'], ['b', 'a']])],
        ['b', new Map([['a', 'b'], ['b', 'b']])],
      ]),
      top: 'b',
      bottom: 'a',
    }
    // meet(a,b) = 'a' but meet(b,a) = 'b', so not commutative
    expect(isValidHeytingAlgebra(badH)).toBe(false)
  })

  it('should reject a Heyting algebra where meet with top is not identity', () => {
    const badH: HeytingAlgebra = {
      elements: ['a', 'b'],
      order: new Map([['a', ['a', 'b']], ['b', ['b']]]),
      meet: new Map([
        ['a', new Map([['a', 'a'], ['b', 'b']])], // meet(a, top=b) = b != a
        ['b', new Map([['a', 'b'], ['b', 'b']])],
      ]),
      join: new Map([
        ['a', new Map([['a', 'a'], ['b', 'b']])],
        ['b', new Map([['a', 'b'], ['b', 'b']])],
      ]),
      implies: new Map([
        ['a', new Map([['a', 'b'], ['b', 'b']])],
        ['b', new Map([['a', 'b'], ['b', 'b']])],
      ]),
      top: 'b',
      bottom: 'a',
    }
    expect(isValidHeytingAlgebra(badH)).toBe(false)
  })

  it('should reject a Heyting algebra where join with bottom is not identity', () => {
    const badH: HeytingAlgebra = {
      elements: ['a', 'b'],
      order: new Map([['a', ['a', 'b']], ['b', ['b']]]),
      meet: new Map([
        ['a', new Map([['a', 'a'], ['b', 'a']])],
        ['b', new Map([['a', 'a'], ['b', 'b']])],
      ]),
      join: new Map([
        ['a', new Map([['a', 'b'], ['b', 'b']])], // join(a, bottom=a) = b != a
        ['b', new Map([['a', 'b'], ['b', 'b']])],
      ]),
      implies: new Map([
        ['a', new Map([['a', 'a'], ['b', 'a']])],
        ['b', new Map([['a', 'a'], ['b', 'b']])],
      ]),
      top: 'b',
      bottom: 'a',
    }
    expect(isValidHeytingAlgebra(badH)).toBe(false)
  })

  it('should reject a Heyting algebra with missing implication', () => {
    const badH: HeytingAlgebra = {
      elements: ['a', 'b'],
      order: new Map([['a', ['a', 'b']], ['b', ['b']]]),
      meet: new Map([
        ['a', new Map([['a', 'a'], ['b', 'a']])],
        ['b', new Map([['a', 'a'], ['b', 'b']])],
      ]),
      join: new Map([
        ['a', new Map([['a', 'a'], ['b', 'b']])],
        ['b', new Map([['a', 'b'], ['b', 'b']])],
      ]),
      implies: new Map(), // empty implication
      top: 'b',
      bottom: 'a',
    }
    expect(isValidHeytingAlgebra(badH)).toBe(false)
  })

  it('isBooleanAlgebra should return false for an invalid Heyting algebra', () => {
    const badH: HeytingAlgebra = {
      elements: ['a'],
      order: new Map([['a', ['a']]]),
      meet: new Map([['a', new Map([['a', 'a']])]]),
      join: new Map([['a', new Map([['a', 'a']])]]),
      implies: new Map(),
      top: 'a',
      bottom: 'a',
    }
    expect(isBooleanAlgebra(badH)).toBe(false)
  })

  it('boolHeytingAlgebra meet should work correctly', () => {
    const H = boolHeytingAlgebra()
    expect(H.meet.get('0')!.get('0')).toBe('0')
    expect(H.meet.get('0')!.get('1')).toBe('0')
    expect(H.meet.get('1')!.get('0')).toBe('0')
    expect(H.meet.get('1')!.get('1')).toBe('1')
  })

  it('boolHeytingAlgebra join should work correctly', () => {
    const H = boolHeytingAlgebra()
    expect(H.join.get('0')!.get('0')).toBe('0')
    expect(H.join.get('0')!.get('1')).toBe('1')
    expect(H.join.get('1')!.get('0')).toBe('1')
    expect(H.join.get('1')!.get('1')).toBe('1')
  })

  it('boolHeytingAlgebra implication should work correctly', () => {
    const H = boolHeytingAlgebra()
    expect(H.implies.get('0')!.get('0')).toBe('1')
    expect(H.implies.get('0')!.get('1')).toBe('1')
    expect(H.implies.get('1')!.get('0')).toBe('0')
    expect(H.implies.get('1')!.get('1')).toBe('1')
  })

  it('threeValuedHeyting should have correct elements', () => {
    const H = threeValuedHeyting()
    expect(H.elements).toEqual(['0', '1/2', '1'])
    expect(H.top).toBe('1')
    expect(H.bottom).toBe('0')
  })
})

describe('CategoryTheoryLogic: Topos', () => {
  it('should confirm a valid topos', () => {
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
    expect(isTopos(topos)).toBe(true)
  })

  it('should reject without subobject classifier', () => {
    const notTopos: GrothendieckTopos = {
      name: 'NoClassifier',
      underlyingCategory: trivialCategory(),
      hasPullbacks: true,
      hasExponentials: true,
    }
    expect(isTopos(notTopos)).toBe(false)
  })

  it('should reject without pullbacks', () => {
    const notTopos: GrothendieckTopos = {
      name: 'NoPullbacks',
      underlyingCategory: trivialCategory(),
      subobjectClassifier: {
        truth: 'id',
        object: '*',
        characteristic: new Map(),
      },
      hasPullbacks: false,
      hasExponentials: true,
    }
    expect(isTopos(notTopos)).toBe(false)
  })

  it('should reject without exponentials', () => {
    const notTopos: GrothendieckTopos = {
      name: 'NoExponentials',
      underlyingCategory: trivialCategory(),
      subobjectClassifier: {
        truth: 'id',
        object: '*',
        characteristic: new Map(),
      },
      hasPullbacks: true,
      hasExponentials: false,
    }
    expect(isTopos(notTopos)).toBe(false)
  })
})

describe('CategoryTheoryLogic: Geometric Formula constructors', () => {
  it('should construct atoms', () => {
    const f = gAtom('P')
    expect(f.tag).toBe('atom')
    expect(f.name).toBe('P')
  })

  it('should construct top', () => {
    expect(gTop().tag).toBe('top')
  })

  it('should construct bottom', () => {
    expect(gBot().tag).toBe('bot')
  })

  it('should construct conjunction', () => {
    const f = gAnd(gAtom('P'), gAtom('Q'))
    expect(f.tag).toBe('and')
    expect(f.left.tag).toBe('atom')
    expect(f.right.tag).toBe('atom')
  })

  it('should construct disjunction', () => {
    const f = gOr(gAtom('P'), gAtom('Q'))
    expect(f.tag).toBe('or')
  })

  it('should construct existential quantification', () => {
    const f = gExists('x', gAtom('P'))
    expect(f.tag).toBe('exists')
    expect(f.varName).toBe('x')
    expect(f.body.tag).toBe('atom')
  })

  it('should construct universal quantification', () => {
    const f = gForall('x', gAtom('P'))
    expect(f.tag).toBe('forall')
    expect(f.varName).toBe('x')
  })

  it('should construct nested formulas', () => {
    const f = gExists('x', gForall('y', gAnd(gAtom('P'), gOr(gAtom('Q'), gAtom('R')))))
    expect(f.tag).toBe('exists')
    expect(f.body.tag).toBe('forall')
  })
})

describe('CategoryTheoryLogic: isGeometric', () => {
  it('should classify atoms as geometric', () => {
    expect(isGeometric(gAtom('P'))).toBe(true)
  })

  it('should classify top as geometric', () => {
    expect(isGeometric(gTop())).toBe(true)
  })

  it('should classify bottom as geometric', () => {
    expect(isGeometric(gBot())).toBe(true)
  })

  it('should classify conjunction of atoms as geometric', () => {
    expect(isGeometric(gAnd(gAtom('P'), gAtom('Q')))).toBe(true)
  })

  it('should classify disjunction of atoms as geometric', () => {
    expect(isGeometric(gOr(gAtom('P'), gAtom('Q')))).toBe(true)
  })

  it('should classify existential quantification as geometric', () => {
    expect(isGeometric(gExists('x', gAtom('P')))).toBe(true)
  })

  it('should NOT classify universal quantification as geometric', () => {
    expect(isGeometric(gForall('x', gAtom('P')))).toBe(false)
  })

  it('should classify nested geometric formulas as geometric', () => {
    const f = gExists('x', gAnd(gAtom('P'), gOr(gAtom('Q'), gAtom('R'))))
    expect(isGeometric(f)).toBe(true)
  })

  it('should NOT classify formulas containing universal quantification', () => {
    const f = gExists('x', gForall('y', gAtom('P')))
    expect(isGeometric(f)).toBe(false)
  })

  it('should classify conjunction with top as geometric', () => {
    expect(isGeometric(gAnd(gTop(), gAtom('P')))).toBe(true)
  })

  it('should classify disjunction with bottom as geometric', () => {
    expect(isGeometric(gOr(gBot(), gAtom('P')))).toBe(true)
  })

  it('should NOT classify nested forall inside and', () => {
    expect(isGeometric(gAnd(gAtom('P'), gForall('x', gAtom('Q'))))).toBe(false)
  })

  it('should NOT classify forall inside or', () => {
    expect(isGeometric(gOr(gForall('x', gAtom('Q')), gAtom('P')))).toBe(false)
  })
})

describe('CategoryTheoryLogic: Classifying Topos', () => {
  it('should validate a valid classifying topos', () => {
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
    expect(isValidClassifyingTopos(ct)).toBe(true)
  })

  it('should reject if theory contains non-geometric formulas', () => {
    const ct: ClassifyingTopos = {
      theoryName: 'BadTheory',
      geometricTheory: [gForall('x', gAtom('P'))], // universal is not geometric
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
    expect(isValidClassifyingTopos(ct)).toBe(false)
  })

  it('should reject if the underlying structure is not a topos', () => {
    const ct: ClassifyingTopos = {
      theoryName: 'BadTopos',
      geometricTheory: [gAtom('P')],
      topos: {
        name: 'NoPullbacks',
        underlyingCategory: setCategory(),
        hasPullbacks: false,
        hasExponentials: true,
      },
    }
    expect(isValidClassifyingTopos(ct)).toBe(false)
  })

  it('should validate a theory with multiple geometric axioms', () => {
    const ct: ClassifyingTopos = {
      theoryName: 'MultiAxiom',
      geometricTheory: [
        gAtom('P'),
        gAnd(gAtom('Q'), gAtom('R')),
        gExists('x', gOr(gAtom('S'), gAtom('T'))),
      ],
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
    expect(isValidClassifyingTopos(ct)).toBe(true)
  })
})

describe('CategoryTheoryLogic: Logical and Geometric Functors', () => {
  it('should confirm a logical functor that preserves all required structure', () => {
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
    // Logical needs: And, Top, Impl, Forall, Exists (all true here)
    expect(isLogicalFunctor(lf)).toBe(true)
  })

  it('should reject a functor that does not preserve And', () => {
    const lf: LogicalFunctor = {
      functor: {
        name: 'F',
        source: 'C',
        target: 'D',
        objectMap: new Map(),
        morphismMap: new Map(),
      },
      preservesAnd: false,
      preservesOr: false,
      preservesImpl: true,
      preservesTop: true,
      preservesBot: false,
      preservesForall: true,
      preservesExists: true,
    }
    expect(isLogicalFunctor(lf)).toBe(false)
  })

  it('should reject a functor that does not preserve Top', () => {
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
      preservesTop: false,
      preservesBot: false,
      preservesForall: true,
      preservesExists: true,
    }
    expect(isLogicalFunctor(lf)).toBe(false)
  })

  it('should confirm a geometric functor', () => {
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
    // Geometric needs: And, Or, Top, Exists (all true here)
    expect(isGeometricFunctor(lf)).toBe(true)
  })

  it('should reject a geometric functor that does not preserve Or', () => {
    const lf: LogicalFunctor = {
      functor: {
        name: 'G',
        source: 'C',
        target: 'D',
        objectMap: new Map(),
        morphismMap: new Map(),
      },
      preservesAnd: true,
      preservesOr: false,
      preservesImpl: false,
      preservesTop: true,
      preservesBot: false,
      preservesForall: false,
      preservesExists: true,
    }
    expect(isGeometricFunctor(lf)).toBe(false)
  })

  it('should distinguish between logical and geometric functors', () => {
    const geoOnly: LogicalFunctor = {
      functor: {
        name: 'Geo',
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
    expect(isGeometricFunctor(geoOnly)).toBe(true)
    expect(isLogicalFunctor(geoOnly)).toBe(false)
  })

  it('a logical functor is also geometric (preserves a superset)', () => {
    const logical: LogicalFunctor = {
      functor: {
        name: 'L',
        source: 'C',
        target: 'D',
        objectMap: new Map(),
        morphismMap: new Map(),
      },
      preservesAnd: true,
      preservesOr: true,
      preservesImpl: true,
      preservesTop: true,
      preservesBot: true,
      preservesForall: true,
      preservesExists: true,
    }
    expect(isLogicalFunctor(logical)).toBe(true)
    expect(isGeometricFunctor(logical)).toBe(true)
  })
})

describe('CategoryTheoryLogic: Internal Language Type Inference', () => {
  const baseA: InternalType = { tag: 'base', name: 'A' }
  const baseB: InternalType = { tag: 'base', name: 'B' }

  it('should infer type of a variable from context', () => {
    const ctx = new Map<string, InternalType>([['x', baseA]])
    const result = inferInternalType({ tag: 'var', name: 'x' }, ctx)
    expect(result).toEqual(baseA)
  })

  it('should return null for an unbound variable', () => {
    const ctx = new Map<string, InternalType>()
    const result = inferInternalType({ tag: 'var', name: 'x' }, ctx)
    expect(result).toBeNull()
  })

  it('should infer product type for a pair', () => {
    const ctx = new Map<string, InternalType>([['x', baseA], ['y', baseB]])
    const pairTerm: InternalTerm = {
      tag: 'pair',
      fst: { tag: 'var', name: 'x' },
      snd: { tag: 'var', name: 'y' },
    }
    const result = inferInternalType(pairTerm, ctx)
    expect(result).toEqual({ tag: 'product', left: baseA, right: baseB })
  })

  it('should return null for pair with unbound variable', () => {
    const ctx = new Map<string, InternalType>([['x', baseA]])
    const pairTerm: InternalTerm = {
      tag: 'pair',
      fst: { tag: 'var', name: 'x' },
      snd: { tag: 'var', name: 'y' }, // y not in context
    }
    const result = inferInternalType(pairTerm, ctx)
    expect(result).toBeNull()
  })

  it('should infer first projection type', () => {
    const prodType: InternalType = { tag: 'product', left: baseA, right: baseB }
    const ctx = new Map<string, InternalType>([['p', prodType]])
    const fstTerm: InternalTerm = { tag: 'fst', of: { tag: 'var', name: 'p' } }
    const result = inferInternalType(fstTerm, ctx)
    expect(result).toEqual(baseA)
  })

  it('should infer second projection type', () => {
    const prodType: InternalType = { tag: 'product', left: baseA, right: baseB }
    const ctx = new Map<string, InternalType>([['p', prodType]])
    const sndTerm: InternalTerm = { tag: 'snd', of: { tag: 'var', name: 'p' } }
    const result = inferInternalType(sndTerm, ctx)
    expect(result).toEqual(baseB)
  })

  it('should return null for fst on non-product type', () => {
    const ctx = new Map<string, InternalType>([['x', baseA]])
    const fstTerm: InternalTerm = { tag: 'fst', of: { tag: 'var', name: 'x' } }
    const result = inferInternalType(fstTerm, ctx)
    expect(result).toBeNull()
  })

  it('should return null for snd on non-product type', () => {
    const ctx = new Map<string, InternalType>([['x', baseA]])
    const sndTerm: InternalTerm = { tag: 'snd', of: { tag: 'var', name: 'x' } }
    const result = inferInternalType(sndTerm, ctx)
    expect(result).toBeNull()
  })

  it('should infer lambda (identity function) type A -> A', () => {
    const idTerm: InternalTerm = {
      tag: 'lambda',
      varName: 'x',
      varType: baseA,
      body: { tag: 'var', name: 'x' },
    }
    const result = inferInternalType(idTerm, new Map())
    expect(result).toEqual({ tag: 'arrow', domain: baseA, codomain: baseA })
  })

  it('should infer lambda type from projection context', () => {
    const term: InternalTerm = {
      tag: 'lambda',
      varName: 'x',
      varType: baseA,
      body: {
        tag: 'fst',
        of: {
          tag: 'pair',
          fst: { tag: 'var', name: 'x' },
          snd: { tag: 'var', name: 'y' },
        },
      },
    }
    const ctx = new Map<string, InternalType>([['y', baseB]])
    const result = inferInternalType(term, ctx)
    // body: fst(pair(x, y)) : A, so lambda x:A. ... : A -> A
    expect(result).toEqual({ tag: 'arrow', domain: baseA, codomain: baseA })
  })

  it('should infer application type f(a) when f: A -> B and a: A', () => {
    const arrType: InternalType = { tag: 'arrow', domain: baseA, codomain: baseB }
    const ctx = new Map<string, InternalType>([['f', arrType], ['a', baseA]])
    const appTerm: InternalTerm = {
      tag: 'app',
      fn: { tag: 'var', name: 'f' },
      arg: { tag: 'var', name: 'a' },
    }
    const result = inferInternalType(appTerm, ctx)
    expect(result).toEqual(baseB)
  })

  it('should return null for application with wrong argument type', () => {
    const arrType: InternalType = { tag: 'arrow', domain: baseA, codomain: baseB }
    const ctx = new Map<string, InternalType>([['f', arrType], ['b', baseB]])
    const appTerm: InternalTerm = {
      tag: 'app',
      fn: { tag: 'var', name: 'f' },
      arg: { tag: 'var', name: 'b' }, // B but f expects A
    }
    const result = inferInternalType(appTerm, ctx)
    expect(result).toBeNull()
  })

  it('should return null for application on non-arrow type', () => {
    const ctx = new Map<string, InternalType>([['x', baseA], ['a', baseA]])
    const appTerm: InternalTerm = {
      tag: 'app',
      fn: { tag: 'var', name: 'x' }, // x is not a function
      arg: { tag: 'var', name: 'a' },
    }
    const result = inferInternalType(appTerm, ctx)
    expect(result).toBeNull()
  })

  it('should infer type of nested lambda (curried function) A -> (B -> A)', () => {
    const term: InternalTerm = {
      tag: 'lambda',
      varName: 'x',
      varType: baseA,
      body: {
        tag: 'lambda',
        varName: 'y',
        varType: baseB,
        body: { tag: 'var', name: 'x' },
      },
    }
    const result = inferInternalType(term, new Map())
    const expected: InternalType = {
      tag: 'arrow',
      domain: baseA,
      codomain: { tag: 'arrow', domain: baseB, codomain: baseA },
    }
    expect(result).toEqual(expected)
  })

  it('should handle power type in context', () => {
    const powerType: InternalType = { tag: 'power', of: baseA }
    const ctx = new Map<string, InternalType>([['omega', powerType]])
    const result = inferInternalType({ tag: 'var', name: 'omega' }, ctx)
    expect(result).toEqual(powerType)
  })

  it('should handle deeply nested product types', () => {
    const prodAB: InternalType = { tag: 'product', left: baseA, right: baseB }
    const prodABAB: InternalType = { tag: 'product', left: prodAB, right: prodAB }
    const ctx = new Map<string, InternalType>([['p', prodABAB]])
    // fst(fst(p)) should be A
    const term: InternalTerm = {
      tag: 'fst',
      of: { tag: 'fst', of: { tag: 'var', name: 'p' } },
    }
    const result = inferInternalType(term, ctx)
    expect(result).toEqual(baseA)
  })
})

describe('CategoryTheoryLogic: runCategoryTheoryLogicTheorems', () => {
  it('should return a non-empty array of results', () => {
    const results = runCategoryTheoryLogicTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 10 theorems', () => {
    const results = runCategoryTheoryLogicTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
  })

  it('should have all theorems pass', () => {
    const results = runCategoryTheoryLogicTheorems()
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual(
        expect.objectContaining({ result: true })
      )
    }
  })

  it('should include Trivial category theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Trivial'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Arrow category theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Arrow'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include FinSet category theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('FinSet'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Boolean algebra Heyting theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Boolean algebra') && r.name.includes('Heyting'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include law of excluded middle theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('excluded middle'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Three-valued Heyting theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Three-valued'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Set topos theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Set topos'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include geometric logic theorems', () => {
    const results = runCategoryTheoryLogicTheorems()
    const geoThms = results.filter(r => r.name.includes('Geometric logic'))
    expect(geoThms.length).toBeGreaterThanOrEqual(3)
    for (const thm of geoThms) {
      expect(thm.result).toBe(true)
    }
  })

  it('should include Classifying topos theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Classifying topos'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Logical functor theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Logical functor'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Geometric functor theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Geometric functor'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Internal language theorems', () => {
    const results = runCategoryTheoryLogicTheorems()
    const ilThms = results.filter(r => r.name.includes('Internal language'))
    expect(ilThms.length).toBeGreaterThanOrEqual(3)
    for (const thm of ilThms) {
      expect(thm.result).toBe(true)
    }
  })

  it('should include Heyting algebra adjunction theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('adjunction'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Natural transformation theorem', () => {
    const results = runCategoryTheoryLogicTheorems()
    const thm = results.find(r => r.name.includes('Natural transformation'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })
})
