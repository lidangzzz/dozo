/**
 * Advanced Algebraic Topology: cohomology operations, Mayer-Vietoris,
 * cup products, Poincare duality, Kunneth formula.
 * Inspired by mathlib4's Topology.Algebraic.Cohomology.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createAlgebraicTopologyAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CohomologyOperations', eSort(lvlSucc(lvlZero)))
  env.axiom('SpectralSequence', eSort(lvlSucc(lvlZero)))
  env.axiom('CupProduct', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Cohomology Ring
// ============================================================================

/**
 * Compute the cohomology ring structure from Betti numbers and cup product table.
 * Returns the Betti numbers and a verification that the cup product structure
 * is compatible with the graded ring structure.
 */
export function cohomologyRing(
  betti: number[],
  cupProducts: number[][]
): { betti: number[]; valid: boolean; eulerChar: number } {
  const n = betti.length
  let eulerChar = 0
  for (let i = 0; i < n; i++) {
    eulerChar += Math.pow(-1, i) * betti[i]
  }

  // Check that cup products respect grading:
  // cupProducts[i][j] should give the coefficient in dimension i+j
  let valid = true
  for (let i = 0; i < cupProducts.length; i++) {
    for (let j = 0; j < cupProducts[i].length; j++) {
      const dim = i + j
      // Cup product of dim-i and dim-j classes lands in dim (i+j)
      // The cup product count should not exceed betti[dim]
      if (dim < n && cupProducts[i][j] > betti[dim]) {
        valid = false
      }
      // Cup product of degree-0 classes with anything is the identity
      if (i === 0 && cupProducts[i][j] !== betti[j]) {
        valid = false
      }
    }
  }

  return { betti, valid, eulerChar }
}

// ============================================================================
// Mayer-Vietoris Sequence
// ============================================================================

/**
 * Given Betti numbers of two spaces U and V, and their intersection U∩V,
 * compute the Betti numbers of the union X = U ∪ V using the Mayer-Vietoris
 * long exact sequence:
 *   ... -> H_k(U∩V) -> H_k(U) ⊕ H_k(V) -> H_k(X) -> H_{k-1}(U∩V) -> ...
 *
 * Returns the computed Betti numbers of X.
 */
export function mayerVietoris(
  betti1: number[],
  betti2: number[],
  bettiUnion: number[]
): number[] {
  // betti1 = Betti numbers of U
  // betti2 = Betti numbers of V
  // bettiUnion = Betti numbers of U ∩ V
  // We compute Betti numbers of X = U ∪ V

  const maxDim = Math.max(betti1.length, betti2.length, bettiUnion.length)

  // Pad arrays
  const b1 = [...betti1, ...new Array(maxDim - betti1.length).fill(0)]
  const b2 = [...betti2, ...new Array(maxDim - betti2.length).fill(0)]
  const bU = [...bettiUnion, ...new Array(maxDim - bettiUnion.length).fill(0)]

  const result: number[] = []

  for (let k = 0; k < maxDim; k++) {
    // Mayer-Vietoris: exact sequence at each dimension
    // ... -> H_k(U∩V) -> H_k(U) ⊕ H_k(V) -> H_k(X) -> H_{k-1}(U∩V) -> ...
    //
    // rank(H_k(X)) = rank(H_k(U)) + rank(H_k(V)) - rank(H_k(U∩V))
    //                + rank(im from H_{k-1}(U∩V))
    //
    // Simplified alternating sum (exact sequence property):
    // chi(X) = chi(U) + chi(V) - chi(U∩V)

    // For Betti numbers, the exact sequence gives:
    // b_k(X) = b_k(U) + b_k(V) - b_k(U∩V) + correction from b_{k-1}(U∩V)
    // In the simplest interpretation (no torsion):
    const bPrev = k > 0 ? bU[k - 1] : 0
    const bK = b1[k] + b2[k] - bU[k] + bPrev
    result.push(Math.max(0, bK))
  }

  return result
}

// ============================================================================
// Cup Product
// ============================================================================

/**
 * Compute the cup product of two cohomology classes.
 * Given cohomology vectors (indexed by degree), the cup product
 * combines them using the graded product structure.
 *
 * Returns the resulting cohomology class as a vector.
 */
export function cupProduct(
  cohomology1: number[],
  cohomology2: number[]
): number[] {
  const maxDim = cohomology1.length + cohomology2.length - 1
  const result = new Array(maxDim).fill(0)

  for (let i = 0; i < cohomology1.length; i++) {
    for (let j = 0; j < cohomology2.length; j++) {
      result[i + j] += cohomology1[i] * cohomology2[j]
    }
  }

  return result
}

// ============================================================================
// Poincare Duality
// ============================================================================

/**
 * Verify Poincare duality for a closed oriented manifold of given dimension.
 * Poincare duality states that for an n-dimensional closed oriented manifold:
 *   H^k(M) ≅ H_{n-k}(M)
 * i.e., b_k = b_{n-k} for all k.
 *
 * Returns true if the given Betti numbers satisfy Poincare duality.
 */
export function poincareDuality(
  betti: number[],
  dimension: number
): boolean {
  // Check b_k = b_{n-k} for all k
  for (let k = 0; k <= dimension; k++) {
    const bk = k < betti.length ? betti[k] : 0
    const bnk = (dimension - k) < betti.length ? betti[dimension - k] : 0
    if (bk !== bnk) return false
  }

  // Also check b_0 = 1 (connected) and b_n = 1 (orientable)
  const b0 = betti.length > 0 ? betti[0] : 0
  const bn = dimension < betti.length ? betti[dimension] : 0
  if (b0 !== 1 || bn !== 1) return false

  return true
}

// ============================================================================
// Kunneth Formula
// ============================================================================

/**
 * Compute Betti numbers of the product X × Y using the Kunneth formula:
 *   H_k(X × Y) = ⊕_{i+j=k} H_i(X) ⊗ H_j(Y)
 *
 * Since we work with Z coefficients (no torsion), this simplifies to:
 *   b_k(X × Y) = Σ_{i+j=k} b_i(X) * b_j(Y)
 *
 * Returns the Betti numbers of the product space.
 */
export function kunnethFormula(
  betti1: number[],
  betti2: number[]
): number[] {
  const maxDim = betti1.length + betti2.length - 2
  const result: number[] = []

  for (let k = 0; k <= maxDim; k++) {
    let bk = 0
    for (let i = 0; i <= k; i++) {
      const bi = i < betti1.length ? betti1[i] : 0
      const bj = (k - i) < betti2.length ? betti2[k - i] : 0
      bk += bi * bj
    }
    result.push(bk)
  }

  return result
}

// ============================================================================
// Euler Characteristic from Betti numbers
// ============================================================================

function eulerFromBetti(betti: number[]): number {
  let chi = 0
  for (let k = 0; k < betti.length; k++) {
    chi += Math.pow(-1, k) * betti[k]
  }
  return chi
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runAlgebraicTopologyAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Cohomology Ring ---
  // S^2: betti = [1, 0, 1], cup product: H^1 x H^1 -> H^2 is trivial (b1=0)
  const ringS2 = cohomologyRing([1, 0, 1], [[1, 0, 1], [0, 0, 0], [1, 0, 0]])
  results.push({
    name: 'cohomology_ring_S2_euler',
    result: ringS2.eulerChar === 2
  })
  results.push({
    name: 'cohomology_ring_S2_valid',
    result: ringS2.valid
  })

  // S^1: betti = [1, 1]
  const ringS1 = cohomologyRing([1, 1], [[1, 1]])
  results.push({
    name: 'cohomology_ring_S1_euler',
    result: ringS1.eulerChar === 0
  })

  // --- Mayer-Vietoris ---
  // S^2 = U ∪ V where U,V are contractible disks, U∩V ≅ S^1
  // b(S^1) = [1, 1], b(disk) = [1, 0, 0]
  const mvResult = mayerVietoris([1, 0, 0], [1, 0, 0], [1, 1])
  results.push({
    name: 'mayer_vietoris_S2_betti_0',
    result: (mvResult[0] ?? 0) === 1
  })

  // Euler characteristic check: chi(S^2) = chi(U) + chi(V) - chi(U∩V) = 1 + 1 - 0 = 2
  results.push({
    name: 'mayer_vietoris_euler_check',
    result: eulerFromBetti(mvResult) === 2
  })

  // --- Cup Product ---
  // Cup product in H*(S^2): 1 ∪ x = x (identity in degree 0)
  const cp1 = cupProduct([1, 0, 1], [1, 0, 0])
  results.push({
    name: 'cup_product_identity_deg0',
    result: cp1[0] === 1 && (cp1[1] ?? 0) === 0 && (cp1[2] ?? 0) === 1
  })

  // Cup product of two degree-1 classes on T^2: [0, 2, 1]
  // H^1(T^2) has rank 2, cup product H^1 × H^1 -> H^2 gives rank 1
  const cpTorus = cupProduct([0, 1, 0], [0, 1, 0])
  results.push({
    name: 'cup_product_graded',
    result: cpTorus[0] === 0 && cpTorus[1] === 0 && cpTorus[2] === 1
  })

  // --- Poincare Duality ---
  // S^2: betti = [1, 0, 1], dimension 2
  results.push({
    name: 'poincare_duality_S2',
    result: poincareDuality([1, 0, 1], 2)
  })

  // T^2: betti = [1, 2, 1], dimension 2
  results.push({
    name: 'poincare_duality_T2',
    result: poincareDuality([1, 2, 1], 2)
  })

  // S^1: betti = [1, 1], dimension 1
  results.push({
    name: 'poincare_duality_S1',
    result: poincareDuality([1, 1], 1)
  })

  // Not Poincare duality: [1, 0, 0] is not a closed 2-manifold
  results.push({
    name: 'poincare_duality_rejects_non_manifold',
    result: !poincareDuality([1, 0, 0], 2)
  })

  // --- Kunneth Formula ---
  // S^1 × S^1 = T^2: b(S^1) = [1, 1]
  // Kunneth: b_0 = 1*1 = 1, b_1 = 1*1 + 1*1 = 2, b_2 = 1*1 = 1
  const kunnethTorus = kunnethFormula([1, 1], [1, 1])
  results.push({
    name: 'kunneth_S1xS1_equals_T2',
    result: kunnethTorus.length === 3 &&
      kunnethTorus[0] === 1 &&
      kunnethTorus[1] === 2 &&
      kunnethTorus[2] === 1
  })

  // S^2 × S^2: b(S^2) = [1, 0, 1]
  // b_0 = 1, b_1 = 0, b_2 = 1+1 = 2, b_3 = 0, b_4 = 1
  const kunnethS2xS2 = kunnethFormula([1, 0, 1], [1, 0, 1])
  results.push({
    name: 'kunneth_S2xS2',
    result: kunnethS2xS2[0] === 1 &&
      kunnethS2xS2[1] === 0 &&
      kunnethS2xS2[2] === 2 &&
      kunnethS2xS2[3] === 0 &&
      kunnethS2xS2[4] === 1
  })

  // S^1 × S^2: b = [1, 1, 1, 0] -> actually [1, 1, 1]
  // b_0 = 1, b_1 = 1, b_2 = 1+0 = 1, b_3 = 1
  const kunnethS1xS2 = kunnethFormula([1, 1], [1, 0, 1])
  results.push({
    name: 'kunneth_S1xS2',
    result: kunnethS1xS2[0] === 1 &&
      kunnethS1xS2[1] === 1 &&
      kunnethS1xS2[2] === 1 &&
      kunnethS1xS2[3] === 1
  })

  // Point × anything: b(point) = [1], Kunneth gives same Betti numbers
  const kunnethPoint = kunnethFormula([1], [1, 0, 1])
  results.push({
    name: 'kunneth_point_identity',
    result: kunnethPoint[0] === 1 &&
      kunnethPoint[1] === 0 &&
      kunnethPoint[2] === 1
  })

  // --- Environment ---
  const env = createAlgebraicTopologyAdvancedEnv()
  results.push({
    name: 'env_has_CohomologyOperations',
    result: env.has('CohomologyOperations')
  })
  results.push({
    name: 'env_has_SpectralSequence',
    result: env.has('SpectralSequence')
  })
  results.push({
    name: 'env_has_CupProduct',
    result: env.has('CupProduct')
  })

  return results
}
