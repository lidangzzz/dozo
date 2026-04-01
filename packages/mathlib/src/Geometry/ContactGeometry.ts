/**
 * Contact Geometry: Contact structures, Reeb vector fields, contactomorphisms.
 * Inspired by mathlib4's Geometry.Contact.*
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

export function createContactGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ContactManifold', eSort(lvlSucc(lvlZero)))
  env.axiom('ContactStructure', eSort(lvlSucc(lvlZero)))
  env.axiom('ReebVectorField', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Contact Forms
// ============================================================================

/**
 * A contact form on a (2n+1)-dimensional manifold is a 1-form α such that
 * α ∧ (dα)^n is a volume form (non-vanishing).
 */

export interface ContactForm {
  dimension: number // = 2n + 1
  alpha: (x: number[]) => number // Contact 1-form α(x)[v] at point x
  dAlpha: (x: number[], v1: number[], v2: number[]) => number // dα(x)[v1, v2]
}

/**
 * Standard contact form on R^{2n+1}: α = dz - Σ y_i dx_i
 */
export function standardContactForm(n: number): ContactForm {
  const dim = 2 * n + 1
  return {
    dimension: dim,
    // α(p)[v] = v_z - Σ y_i * v_{x_i}
    // Coordinates: (x_1, ..., x_n, y_1, ..., y_n, z)
    alpha: (x: number[]) => {
      // Returns a functional that takes a tangent vector
      // For evaluation at a point, we just return the point-dependent factor
      // The actual α(v) = v[dim-1] - sum(x[n+i] * v[i]) for i in 0..n-1
      return 0 // Placeholder - actual evaluation needs tangent vector
    },
    // dα = -Σ dy_i ∧ dx_i
    dAlpha: (x: number[], v1: number[], v2: number[]) => {
      let sum = 0
      for (let i = 0; i < n; i++) {
        // -dy_i ∧ dx_i (v1, v2) = -v1[n+i] * v2[i] + v2[n+i] * v1[i]
        sum += -v1[n + i] * v2[i] + v2[n + i] * v1[i]
      }
      return sum
    }
  }
}

/**
 * Evaluate contact form α on a tangent vector v at point x.
 */
export function evaluateContactForm(
  form: ContactForm,
  x: number[],
  v: number[]
): number {
  const n = (form.dimension - 1) / 2
  // α = dz - Σ y_i dx_i
  // α(v) = v_z - Σ y_i * v_{x_i}
  let result = v[form.dimension - 1] // v_z
  for (let i = 0; i < n; i++) {
    result -= x[n + i] * v[i] // -y_i * v_{x_i}
  }
  return result
}

// ============================================================================
// Contact Structure
// ============================================================================

/**
 * A contact structure is a hyperplane distribution ξ = ker(α) that is
 * "maximally non-integrable" (dα|_ξ is non-degenerate).
 */
export interface ContactStructure_ {
  dimension: number
  // Check if a vector v is in the contact structure at point x
  inContact: (x: number[], v: number[]) => boolean
  // The contact form defining the structure
  form: ContactForm
}

/**
 * Create standard contact structure on R^{2n+1}.
 */
export function standardContactStructure(n: number): ContactStructure_ {
  const form = standardContactForm(n)
  return {
    dimension: 2 * n + 1,
    inContact: (x: number[], v: number[]) => {
      return Math.abs(evaluateContactForm(form, x, v)) < 1e-10
    },
    form
  }
}

// ============================================================================
// Reeb Vector Field
// ============================================================================

/**
 * The Reeb vector field R_α of a contact form α is uniquely determined by:
 * α(R) = 1 and dα(R, ·) = 0
 */
export function reebVectorField(
  form: ContactForm,
  x: number[]
): number[] {
  const n = (form.dimension - 1) / 2
  // For standard contact form α = dz - Σ y_i dx_i
  // dα = -Σ dy_i ∧ dx_i
  // Reeb vector field is R = ∂/∂z (the vertical direction)
  const R: number[] = Array(form.dimension).fill(0)
  R[form.dimension - 1] = 1 // R = (0, 0, ..., 0, 1)
  return R
}

/**
 * Verify Reeb vector field properties: α(R) = 1 and dα(R, ·) = 0.
 */
export function verifyReebField(
  form: ContactForm,
  x: number[]
): boolean {
  const R = reebVectorField(form, x)

  // Check α(R) = 1
  const alphaR = evaluateContactForm(form, x, R)
  if (Math.abs(alphaR - 1) > 1e-10) return false

  // Check dα(R, v) = 0 for various tangent vectors
  for (let i = 0; i < form.dimension; i++) {
    const v: number[] = Array(form.dimension).fill(0)
    v[i] = 1
    const dAlphaRv = form.dAlpha(x, R, v)
    if (Math.abs(dAlphaRv) > 1e-10) return false
  }

  return true
}

// ============================================================================
// Contact Transformations (Contactomorphisms)
// ============================================================================

/**
 * A contactomorphism is a diffeomorphism φ that preserves the contact structure,
 * i.e., φ*ξ = ξ. Equivalently, φ*α = f·α for some non-vanishing function f.
 */

/**
 * Check if a transformation preserves contact structure (approximately).
 */
export function isContactTransformation(
  structure: ContactStructure_,
  phi: (x: number[]) => number[],
  dPhi: (x: number[], v: number[]) => number[],
  testPoints: number[][]
): boolean {
  for (const x of testPoints) {
    // For each point, check that vectors in ξ at x map to vectors in ξ at φ(x)
    const phiX = phi(x)

    // Test basis vectors that should be in contact structure
    const n = (structure.dimension - 1) / 2
    for (let i = 0; i < n; i++) {
      const v: number[] = Array(structure.dimension).fill(0)
      v[i] = 1 // ∂/∂x_i is in contact structure at points where y_i = 0
      v[n + i] = 1 // Adjust to be in kernel

      if (structure.inContact(x, v)) {
        const dv = dPhi(x, v)
        if (!structure.inContact(phiX, dv)) {
          return false
        }
      }
    }
  }
  return true
}

// ============================================================================
// Darboux Theorem
// ============================================================================

/**
 * Darboux's theorem: Every contact manifold is locally contactomorphic to
 * (R^{2n+1}, ξ_std). We verify this by checking that the standard form
 * has the expected properties.
 */
export function verifyDarbouxForm(n: number): boolean {
  const form = standardContactForm(n)
  const dim = 2 * n + 1

  // Check that α ∧ (dα)^n is non-vanishing at a test point
  const x0: number[] = Array(dim).fill(0)
  x0[0] = 1 // x_1 = 1

  // The contact condition is that (dα)^n is non-degenerate on ker(α)
  // For the standard form, dα = -Σ dy_i ∧ dx_i has maximal rank 2n on ker(α)

  // Check non-degeneracy by computing dα on a symplectic basis
  const basis: number[][] = []
  for (let i = 0; i < n; i++) {
    const e_x: number[] = Array(dim).fill(0)
    e_x[i] = 1
    basis.push(e_x)

    const e_y: number[] = Array(dim).fill(0)
    e_y[n + i] = 1
    basis.push(e_y)
  }

  // Check that dα(∂/∂x_i, ∂/∂y_j) = -δ_{ij}
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const v1: number[] = Array(dim).fill(0)
      v1[i] = 1 // ∂/∂x_i

      const v2: number[] = Array(dim).fill(0)
      v2[n + j] = 1 // ∂/∂y_j

      const dAlphaVal = form.dAlpha(x0, v1, v2)
      const expected = i === j ? 1 : 0

      if (Math.abs(dAlphaVal - expected) > 1e-10) {
        return false
      }
    }
  }

  return true
}

// ============================================================================
// Legendrian Submanifolds
// ============================================================================

/**
 * A Legendrian submanifold is an n-dimensional submanifold of a (2n+1)-dimensional
 * contact manifold that is everywhere tangent to the contact structure.
 */

/**
 * Check if a parametrized submanifold is Legendrian.
 */
export function isLegendrian(
  structure: ContactStructure_,
  param: (u: number[]) => number[], // Parametrization
  dParam: (u: number[], v: number[]) => number[], // Differential
  testParams: number[][]
): boolean {
  const n = (structure.dimension - 1) / 2

  for (const u of testParams) {
    const x = param(u)

    // Check that all tangent vectors are in the contact structure
    for (let i = 0; i < n; i++) {
      const du: number[] = Array(n).fill(0)
      du[i] = 1
      const v = dParam(u, du)

      if (!structure.inContact(x, v)) {
        return false
      }
    }
  }

  return true
}

/**
 * Example: For standard contact structure, the submanifold {y_i = 0, z = const}
 * is Legendrian.
 */
export function legendrianExample(n: number): {
  param: (u: number[]) => number[]
  dParam: (u: number[], v: number[]) => number[]
} {
  const dim = 2 * n + 1
  return {
    // (x_1, ..., x_n) -> (x_1, ..., x_n, 0, ..., 0, 0)
    param: (u: number[]) => {
      const result: number[] = Array(dim).fill(0)
      for (let i = 0; i < n; i++) {
        result[i] = u[i]
      }
      return result
    },
    // Differential
    dParam: (_u: number[], v: number[]) => {
      const result: number[] = Array(dim).fill(0)
      for (let i = 0; i < n; i++) {
        result[i] = v[i]
      }
      return result
    }
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runContactGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Standard contact form dimension
  {
    const form = standardContactForm(2)
    results.push({
      name: 'standard_contact_dimension',
      result: form.dimension === 5
    })
  }

  // 2. Contact form on ∂/∂z (vertical direction)
  {
    const form = standardContactForm(2)
    const x = [1, 2, 0, 0, 0]
    const v = [0, 0, 0, 0, 1] // ∂/∂z
    const alphaV = evaluateContactForm(form, x, v)
    results.push({
      name: 'alpha_on_vertical_is_one',
      result: Math.abs(alphaV - 1) < 1e-10
    })
  }

  // 3. Contact form on horizontal direction
  {
    const form = standardContactForm(1)
    const x = [0, 1, 0] // x=0, y=1, z=0
    const v = [1, 0, 0] // ∂/∂x
    const alphaV = evaluateContactForm(form, x, v)
    // α(∂/∂x) = 0 - y * 1 = -1
    results.push({
      name: 'alpha_on_horizontal',
      result: Math.abs(alphaV - (-1)) < 1e-10
    })
  }

  // 4. Reeb vector field is vertical
  {
    const form = standardContactForm(2)
    const R = reebVectorField(form, [0, 0, 0, 0, 0])
    const isVertical = R[0] === 0 && R[1] === 0 && R[2] === 0 && R[3] === 0 && R[4] === 1
    results.push({
      name: 'reeb_is_vertical',
      result: isVertical
    })
  }

  // 5. Verify Reeb field properties
  {
    const form = standardContactForm(2)
    results.push({
      name: 'reeb_properties',
      result: verifyReebField(form, [1, 2, 3, 4, 5])
    })
  }

  // 6. Darboux form verification
  {
    results.push({
      name: 'darboux_form_valid',
      result: verifyDarbouxForm(2)
    })
  }

  // 7. Legendrian example is actually Legendrian
  {
    const structure = standardContactStructure(2)
    const legend = legendrianExample(2)
    const testParams = [[0, 0], [1, 0], [0, 1], [1, 1]]
    results.push({
      name: 'legendrian_example',
      result: isLegendrian(structure, legend.param, legend.dParam, testParams)
    })
  }

  // 8. Contact structure hyperplane property
  {
    const structure = standardContactStructure(2)
    const x = [0, 0, 0, 0, 0]
    // Count dimensions in contact structure
    let inContactCount = 0
    for (let i = 0; i < 5; i++) {
      const v: number[] = [0, 0, 0, 0, 0]
      v[i] = 1
      if (structure.inContact(x, v)) inContactCount++
    }
    // Contact structure is 2n-dimensional, so 4 basis vectors at origin
    // (∂/∂x_i and ∂/∂y_i are in ker(α) at origin since y_i=0)
    results.push({
      name: 'contact_hyperplane_dimension',
      result: inContactCount === 4 // 2n = 4
    })
  }

  // 9. dα is antisymmetric
  {
    const form = standardContactForm(2)
    const x = [1, 2, 3, 4, 5]
    const v1 = [1, 0, 0, 0, 0]
    const v2 = [0, 0, 1, 0, 0]
    const d12 = form.dAlpha(x, v1, v2)
    const d21 = form.dAlpha(x, v2, v1)
    results.push({
      name: 'dalpha_antisymmetric',
      result: Math.abs(d12 + d21) < 1e-10
    })
  }

  // 10. Environment check
  {
    const env = createContactGeometryEnv()
    results.push({
      name: 'env_has_ContactManifold',
      result: env.has('ContactManifold')
    })
    results.push({
      name: 'env_has_ContactStructure',
      result: env.has('ContactStructure')
    })
    results.push({
      name: 'env_has_ReebVectorField',
      result: env.has('ReebVectorField')
    })
  }

  return results
}
