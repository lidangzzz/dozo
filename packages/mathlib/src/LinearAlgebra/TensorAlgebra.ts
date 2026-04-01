/**
 * Tensor Algebra: tensors, tensor products, contractions
 * Inspired by mathlib4's LinearAlgebra.TensorAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createTensorAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Tensor', eSort(lvlSucc(lvlZero)))
  env.axiom('TensorProduct', eSort(lvlSucc(lvlZero)))
  env.axiom('SymmetricGroup', eSort(lvlSucc(lvlZero)))
  return env
}

// Tensor type: shape, flat data, and strides for indexing
export type Tensor = {
  shape: number[]
  data: number[]
  strides: number[]
}

// Compute strides from shape (row-major order)
function computeStrides(shape: number[]): number[] {
  const strides: number[] = new Array(shape.length)
  if (shape.length === 0) return strides
  strides[shape.length - 1] = 1
  for (let i = shape.length - 2; i >= 0; i--) {
    strides[i] = strides[i + 1] * shape[i + 1]
  }
  return strides
}

// Total number of elements
function totalElements(shape: number[]): number {
  return shape.reduce((acc, s) => acc * s, 1)
}

// Multi-index to flat index using strides (row-major)
function flatIndexFromMulti(strides: number[], indices: number[]): number {
  let idx = 0
  for (let i = 0; i < strides.length; i++) {
    idx += strides[i] * indices[i]
  }
  return idx
}

// Flat index to multi-index (row-major: most significant dimension first)
function multiIndex(flat: number, shape: number[]): number[] {
  const indices: number[] = new Array(shape.length)
  let remaining = flat
  for (let i = shape.length - 1; i >= 0; i--) {
    indices[i] = remaining % shape[i]
    remaining = Math.floor(remaining / shape[i])
  }
  return indices
}

/**
 * Create a tensor from shape and flat data (row-major order).
 */
export function createTensor(shape: number[], data: number[]): Tensor {
  const expected = totalElements(shape)
  if (data.length !== expected) {
    throw new Error(`Data length ${data.length} does not match shape ${shape} (expected ${expected})`)
  }
  return {
    shape: [...shape],
    data: [...data],
    strides: computeStrides(shape),
  }
}

/**
 * Get the shape of a tensor.
 */
export function tensorShape(t: Tensor): number[] {
  return [...t.shape]
}

/**
 * Get the rank (number of dimensions) of a tensor.
 */
export function tensorRank(t: Tensor): number {
  return t.shape.length
}

/**
 * Element-wise addition of two tensors.
 */
export function tensorAdd(a: Tensor, b: Tensor): Tensor {
  if (a.shape.length !== b.shape.length) {
    throw new Error('Tensors must have the same number of dimensions')
  }
  for (let i = 0; i < a.shape.length; i++) {
    if (a.shape[i] !== b.shape[i]) {
      throw new Error(`Shape mismatch at dimension ${i}: ${a.shape[i]} vs ${b.shape[i]}`)
    }
  }
  return {
    shape: [...a.shape],
    data: a.data.map((val, idx) => val + b.data[idx]),
    strides: [...a.strides],
  }
}

/**
 * Scalar multiplication of a tensor.
 */
export function tensorScale(s: number, t: Tensor): Tensor {
  return {
    shape: [...t.shape],
    data: t.data.map(val => s * val),
    strides: [...t.strides],
  }
}

/**
 * Generalized matrix multiplication along specified axes.
 * For 2D tensors (matrices), axes=[1] performs standard matmul: contract axis 1 of a with axis 0 of b.
 * axes specifies which axes of a to contract with the corresponding axes of b.
 */
export function tensorMatmul(a: Tensor, b: Tensor, axes: number[]): Tensor {
  // For the common 2D case (standard matrix multiplication)
  if (a.shape.length === 2 && b.shape.length === 2 && axes.length === 1 && axes[0] === 1) {
    const m = a.shape[0]
    const n = b.shape[1]
    const k = a.shape[1]
    if (k !== b.shape[0]) {
      throw new Error(`Incompatible shapes for matmul: ${a.shape} and ${b.shape}`)
    }
    const resultData: number[] = []
    for (let i = 0; i < m; i++) {
      for (let j = 0; j < n; j++) {
        let sum = 0
        for (let p = 0; p < k; p++) {
          sum += a.data[i * a.strides[0] + p * a.strides[1]] *
                 b.data[p * b.strides[0] + j * b.strides[1]]
        }
        resultData.push(sum)
      }
    }
    return createTensor([m, n], resultData)
  }

  // General tensordot: contract specified axes
  // a has shape aShape, b has shape bShape
  // axes[i] specifies the axis of a to contract; the corresponding axis of b is axis i of axes.length
  const aAxes = axes
  const bAxes = axes.map((_, i) => i)

  // Check contraction dimensions match
  for (let i = 0; i < aAxes.length; i++) {
    if (a.shape[aAxes[i]] !== b.shape[bAxes[i]]) {
      throw new Error(`Contracted dimension mismatch at axis pair (${aAxes[i]}, ${bAxes[i]})`)
    }
  }

  // Free (non-contracted) axes
  const aFree = a.shape.filter((_, i) => !aAxes.includes(i))
  const bFree = b.shape.filter((_, i) => !bAxes.includes(i))
  const resultShape = [...aFree, ...bFree]

  // Compute contraction size
  let contractSize = 1
  const contractDims: number[] = []
  for (let i = 0; i < aAxes.length; i++) {
    contractSize *= a.shape[aAxes[i]]
    contractDims.push(a.shape[aAxes[i]])
  }

  // Build result
  const resultSize = totalElements(resultShape)
  const resultData = new Array(resultSize).fill(0)

  // Build multi-index mappings for free and contracted axes
  const aFreeAxes = a.shape.map((_, i) => i).filter(i => !aAxes.includes(i))
  const bFreeAxes = b.shape.map((_, i) => i).filter(i => !bAxes.includes(i))

  // Enumerate all combinations
  for (let ri = 0; ri < resultSize; ri++) {
    const riMulti = multiIndex(ri, resultShape)
    let sum = 0
    // Iterate over contracted indices
    for (let ci = 0; ci < contractSize; ci++) {
      const ciMulti = multiIndex(ci, contractDims)
      // Build full multi-indices for a and b
      const aIdx = new Array(a.shape.length)
      const bIdx = new Array(b.shape.length)
      for (let j = 0; j < aFreeAxes.length; j++) {
        aIdx[aFreeAxes[j]] = riMulti[j]
      }
      for (let j = 0; j < bFreeAxes.length; j++) {
        bIdx[bFreeAxes[j]] = riMulti[aFreeAxes.length + j]
      }
      for (let j = 0; j < aAxes.length; j++) {
        aIdx[aAxes[j]] = ciMulti[j]
        bIdx[bAxes[j]] = ciMulti[j]
      }
      const aFlat = flatIndexFromMulti(a.strides, aIdx)
      const bFlat = flatIndexFromMulti(b.strides, bIdx)
      sum += a.data[aFlat] * b.data[bFlat]
    }
    resultData[ri] = sum
  }

  return createTensor(resultShape, resultData)
}

/**
 * Transpose a tensor according to a permutation of axes.
 * perm[i] = j means the new i-th axis is the old j-th axis.
 */
export function tensorTranspose(t: Tensor, perm: number[]): Tensor {
  const newShape = perm.map(i => t.shape[i])
  const newStrides = computeStrides(newShape)
  const resultData = new Array(t.data.length)

  for (let fi = 0; fi < t.data.length; fi++) {
    // flat index to multi-index in original tensor (row-major)
    const origIdx = multiIndex(fi, t.shape)
    // Permute indices
    const newIdx = new Array(perm.length)
    for (let d = 0; d < perm.length; d++) {
      newIdx[d] = origIdx[perm[d]]
    }
    // multi-index to flat index in new tensor
    const newFlat = flatIndexFromMulti(newStrides, newIdx)
    resultData[newFlat] = t.data[fi]
  }

  return createTensor(newShape, resultData)
}

/**
 * Reshape a tensor to a new shape (total number of elements must match).
 */
export function tensorReshape(t: Tensor, newShape: number[]): Tensor {
  const oldTotal = totalElements(t.shape)
  const newTotal = totalElements(newShape)
  if (oldTotal !== newTotal) {
    throw new Error(`Cannot reshape: total elements ${oldTotal} vs ${newTotal}`)
  }
  return createTensor(newShape, [...t.data])
}

/**
 * Contract a tensor by summing along two axes (they must have the same dimension).
 */
export function tensorContract(t: Tensor, axis1: number, axis2: number): Tensor {
  if (t.shape[axis1] !== t.shape[axis2]) {
    throw new Error(`Contracted axes must have the same dimension: ${t.shape[axis1]} vs ${t.shape[axis2]}`)
  }
  const dim = t.shape[axis1]
  const newShape = t.shape.filter((_, i) => i !== axis1 && i !== axis2)
  const newSize = totalElements(newShape) || 1
  const resultData = new Array(newSize).fill(0)

  const keptAxes = t.shape.map((_, i) => i).filter(i => i !== axis1 && i !== axis2)

  for (let ri = 0; ri < newSize; ri++) {
    const riMulti = multiIndex(ri, newShape)
    let sum = 0
    for (let k = 0; k < dim; k++) {
      // Build the full multi-index
      const fullIdx = new Array(t.shape.length)
      for (let j = 0; j < keptAxes.length; j++) {
        fullIdx[keptAxes[j]] = riMulti[j]
      }
      fullIdx[axis1] = k
      fullIdx[axis2] = k
      const flat = flatIndexFromMulti(t.strides, fullIdx)
      sum += t.data[flat]
    }
    resultData[ri] = sum
  }

  if (newShape.length === 0) {
    return createTensor([1], [resultData[0] || 0])
  }
  return createTensor(newShape, resultData)
}

/**
 * Kronecker product of two tensors.
 */
export function kroneckerProduct(a: Tensor, b: Tensor): Tensor {
  const newShape = a.shape.map((s, i) => s * (b.shape[i] || 1))
  // Pad shapes to the same rank
  const maxRank = Math.max(a.shape.length, b.shape.length)
  const aShapePadded = [...a.shape]
  const bShapePadded = [...b.shape]
  while (aShapePadded.length < maxRank) aShapePadded.push(1)
  while (bShapePadded.length < maxRank) bShapePadded.push(1)

  const resultShape = aShapePadded.map((s, i) => s * bShapePadded[i])
  const resultSize = totalElements(resultShape)
  const resultData = new Array(resultSize)

  for (let ai = 0; ai < a.data.length; ai++) {
    const aMulti = multiIndex(ai, a.shape)
    for (let bi = 0; bi < b.data.length; bi++) {
      const bMulti = multiIndex(bi, b.shape)
      // Compute result multi-index
      const rMulti = new Array(maxRank)
      for (let d = 0; d < maxRank; d++) {
        const aCoord = d < aMulti.length ? aMulti[d] : 0
        const bCoord = d < bMulti.length ? bMulti[d] : 0
        const bDim = d < bShapePadded.length ? bShapePadded[d] : 1
        rMulti[d] = aCoord * bDim + bCoord
      }
      // Compute result flat index
      const rStrides = computeStrides(resultShape)
      const rFlat = flatIndexFromMulti(rStrides, rMulti)
      resultData[rFlat] = a.data[ai] * b.data[bi]
    }
  }

  return createTensor(resultShape, resultData)
}

/**
 * Compute the p-norm of a tensor (p-norm of flattened data).
 * Default p=2 gives Frobenius norm.
 */
export function tensorNorm(t: Tensor, p: number = 2): number {
  if (p === Infinity) {
    return Math.max(...t.data.map(Math.abs))
  }
  const sum = t.data.reduce((acc, val) => acc + Math.pow(Math.abs(val), p), 0)
  return Math.pow(sum, 1 / p)
}

/**
 * Compute the trace of a tensor (sum of diagonal elements).
 * The tensor must have at least rank 2, with shape[0] === shape[1].
 */
export function tensorTrace(t: Tensor): number {
  if (t.shape.length < 2) {
    throw new Error('Trace requires at least rank-2 tensor')
  }
  if (t.shape[0] !== t.shape[1]) {
    throw new Error(`Trace requires square first two dimensions: ${t.shape[0]} vs ${t.shape[1]}`)
  }
  let trace = 0
  const n = Math.min(t.shape[0], t.shape[1])
  for (let i = 0; i < n; i++) {
    const idx = flatIndexFromMulti(t.strides, [i, i])
    trace += t.data[idx]
  }
  return trace
}

/**
 * Outer product of two vectors (1D tensors).
 */
export function outerProduct(a: Tensor, b: Tensor): Tensor {
  if (a.shape.length !== 1 || b.shape.length !== 1) {
    throw new Error('Outer product requires 1D tensors (vectors)')
  }
  const m = a.shape[0]
  const n = b.shape[0]
  const resultData: number[] = []
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      resultData.push(a.data[i] * b.data[j])
    }
  }
  return createTensor([m, n], resultData)
}

/**
 * Compute the determinant of a 2x2 matrix.
 */
export function determinant2x2(m: [[number, number], [number, number]]): number {
  return m[0][0] * m[1][1] - m[0][1] * m[1][0]
}

/**
 * Check if a matrix is orthogonal (M^T * M = I).
 */
export function isOrthogonal(m: number[][]): boolean {
  const n = m.length
  if (n === 0) return false
  // Check square
  for (let i = 0; i < n; i++) {
    if (m[i].length !== n) return false
  }
  // Compute M^T * M
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      let dot = 0
      for (let k = 0; k < n; k++) {
        dot += m[k][i] * m[k][j] // m^T[i][k] * m[k][j]
      }
      const expected = i === j ? 1 : 0
      if (Math.abs(dot - expected) > 1e-8) return false
    }
  }
  return true
}

// Helper: check tensor approximate equality
function tensorEq(a: Tensor, b: Tensor, tol: number = 1e-8): boolean {
  if (a.shape.length !== b.shape.length) return false
  for (let i = 0; i < a.shape.length; i++) {
    if (a.shape[i] !== b.shape[i]) return false
  }
  for (let i = 0; i < a.data.length; i++) {
    if (Math.abs(a.data[i] - b.data[i]) > tol) return false
  }
  return true
}

// Helper: scalar approximate equality
function scalarEq(a: number, b: number, tol: number = 1e-8): boolean {
  return Math.abs(a - b) < tol
}

// Theorems

function tensor_add_zero(t: Tensor): boolean {
  const zero = createTensor(t.shape, new Array(t.data.length).fill(0))
  return tensorEq(tensorAdd(t, zero), t)
}

function tensor_add_comm(a: Tensor, b: Tensor): boolean {
  return tensorEq(tensorAdd(a, b), tensorAdd(b, a))
}

function tensor_add_assoc(a: Tensor, b: Tensor, c: Tensor): boolean {
  return tensorEq(tensorAdd(tensorAdd(a, b), c), tensorAdd(a, tensorAdd(b, c)))
}

function tensor_scale_distrib(s: number, a: Tensor, b: Tensor): boolean {
  return tensorEq(tensorScale(s, tensorAdd(a, b)), tensorAdd(tensorScale(s, a), tensorScale(s, b)))
}

function tensor_scale_mul(s: number, t_val: number, v: Tensor): boolean {
  return tensorEq(tensorScale(s * t_val, v), tensorScale(s, tensorScale(t_val, v)))
}

function tensor_norm_homogeneity(s: number, t: Tensor): boolean {
  return scalarEq(tensorNorm(tensorScale(s, t)), Math.abs(s) * tensorNorm(t))
}

function tensor_trace_linearity(a: Tensor, b: Tensor): boolean {
  return scalarEq(tensorTrace(tensorAdd(a, b)), tensorTrace(a) + tensorTrace(b))
}

function tensor_trace_scale(s: number, m: Tensor): boolean {
  return scalarEq(tensorTrace(tensorScale(s, m)), s * tensorTrace(m))
}

function outer_product_bilinear(a: Tensor, b: Tensor, s: number): boolean {
  const sa = tensorScale(s, a)
  const lhs = outerProduct(sa, b)
  const rhs = tensorScale(s, outerProduct(a, b))
  return tensorEq(lhs, rhs)
}

function kronecker_scale(s: number, a: Tensor, b: Tensor): boolean {
  const lhs = kroneckerProduct(tensorScale(s, a), b)
  const rhs = tensorScale(s, kroneckerProduct(a, b))
  return tensorEq(lhs, rhs)
}

function transpose_twice(t: Tensor): boolean {
  const rank = t.shape.length
  if (rank < 2) return true
  // Transpose with reverse permutation, then reverse again
  const perm1 = Array.from({ length: rank }, (_, i) => rank - 1 - i)
  const t1 = tensorTranspose(t, perm1)
  const t2 = tensorTranspose(t1, perm1)
  return tensorEq(t2, t)
}

function reshape_roundtrip(t: Tensor): boolean {
  const reshaped = tensorReshape(t, [totalElements(t.shape)])
  const back = tensorReshape(reshaped, t.shape)
  return tensorEq(back, t)
}

function contract_trace_equiv(m: Tensor): boolean {
  // For a square matrix, contracting axis 0 and 1 gives the trace
  const contracted = tensorContract(m, 0, 1)
  const trace = tensorTrace(m)
  return scalarEq(contracted.data[0], trace)
}

function norm_positive_definite(t: Tensor): boolean {
  const norm = tensorNorm(t)
  // norm is zero iff tensor is zero
  const isZero = t.data.every(v => v === 0)
  if (isZero) return scalarEq(norm, 0)
  return norm > 0
}

function matmul_identity(m: Tensor): boolean {
  const n = m.shape[0]
  const identity = createTensor([n, n], new Array(n * n).fill(0).map((_, i) => {
    const row = Math.floor(i / n)
    const col = i % n
    return row === col ? 1 : 0
  }))
  const left = tensorMatmul(identity, m, [1])
  const right = tensorMatmul(m, identity, [1])
  return tensorEq(left, m) && tensorEq(right, m)
}

/**
 * Run tensor algebra theorem checks.
 */
export function runTensorAlgebraTheorems(): { name: string; result: boolean }[] {
  const t1 = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
  const t2 = createTensor([2, 3], [7, 8, 9, 10, 11, 12])
  const t3 = createTensor([2, 3], [2, 0, 1, 3, 4, 2])
  const mat1 = createTensor([2, 2], [1, 2, 3, 4])
  const mat2 = createTensor([2, 2], [5, 6, 7, 8])
  const vec1 = createTensor([3], [1, 2, 3])
  const vec2 = createTensor([3], [4, 5, 6])

  return [
    { name: 'tensor_add_zero', result: tensor_add_zero(t1) },
    { name: 'tensor_add_comm', result: tensor_add_comm(t1, t2) },
    { name: 'tensor_add_assoc', result: tensor_add_assoc(t1, t2, t3) },
    { name: 'tensor_scale_distrib', result: tensor_scale_distrib(3, t1, t2) },
    { name: 'tensor_scale_mul', result: tensor_scale_mul(2, 3, t1) },
    { name: 'tensor_norm_homogeneity', result: tensor_norm_homogeneity(3, t1) },
    { name: 'tensor_trace_linearity', result: tensor_trace_linearity(mat1, mat2) },
    { name: 'tensor_trace_scale', result: tensor_trace_scale(2, mat1) },
    { name: 'outer_product_bilinear', result: outer_product_bilinear(vec1, vec2, 3) },
    { name: 'kronecker_scale', result: kronecker_scale(2, mat1, mat2) },
    { name: 'transpose_twice', result: transpose_twice(t1) },
    { name: 'reshape_roundtrip', result: reshape_roundtrip(t1) },
    { name: 'contract_trace_equiv', result: contract_trace_equiv(mat1) },
    { name: 'norm_positive_definite', result: norm_positive_definite(t1) },
    { name: 'matmul_identity', result: matmul_identity(mat1) },
  ]
}
