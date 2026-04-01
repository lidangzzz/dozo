/**
 * @dozo/core - Core kernel for Dozo theorem prover
 *
 * This package provides the trusted kernel for the theorem prover:
 * - Expression types with de Bruijn indices
 * - Substitution and reduction
 * - Type checking for dependent types
 * - Environment and context management
 */

// Syntax
export * from './syntax/index.js'

// Substitution
export * from './substitution/index.js'

// Reduction
export * from './reduction/index.js'

// Environment
export * from './env/index.js'

// Type checker
export * from './checker/index.js'
