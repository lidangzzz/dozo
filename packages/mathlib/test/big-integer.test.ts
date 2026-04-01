/**
 * Tests for Big Integer Arithmetic (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createBigIntegerEnv,
  fromNumber,
  fromString,
  toString,
  isZero,
  compare,
  add,
  subtract,
  multiply,
  divide,
  modPow,
  mod,
  abs,
  gcd,
  extendedGcd,
  modInverse,
  millerRabin,
  runBigIntegerTheorems,
} from '../src/Data/BigInteger'

describe('Big Integer', () => {
  it('should create environment', () => {
    const env = createBigIntegerEnv()
    expect(env.has('BigInteger')).toBe(true)
    expect(env.has('BigPrime')).toBe(true)
  })

  // Conversion
  describe('Conversion', () => {
    it('should convert from number', () => {
      const bi = fromNumber(42)
      expect(toString(bi)).toBe('42')
    })

    it('should convert from negative number', () => {
      const bi = fromNumber(-123)
      expect(toString(bi)).toBe('-123')
    })

    it('should convert from string', () => {
      const bi = fromString('12345678901234567890')
      expect(toString(bi)).toBe('12345678901234567890')
    })

    it('should convert zero', () => {
      expect(toString(fromNumber(0))).toBe('0')
      expect(toString(fromString('0'))).toBe('0')
    })

    it('should handle negative strings', () => {
      const bi = fromString('-999')
      expect(toString(bi)).toBe('-999')
    })
  })

  // Zero Check
  describe('Zero Check', () => {
    it('should identify zero', () => {
      expect(isZero(fromNumber(0))).toBe(true)
      expect(isZero(fromString('0'))).toBe(true)
    })

    it('should identify non-zero', () => {
      expect(isZero(fromNumber(1))).toBe(false)
      expect(isZero(fromNumber(-1))).toBe(false)
    })
  })

  // Comparison
  describe('Comparison', () => {
    it('should compare equal numbers', () => {
      expect(compare(fromNumber(42), fromNumber(42))).toBe(0)
    })

    it('should compare positive numbers', () => {
      expect(compare(fromNumber(10), fromNumber(20))).toBe(-1)
      expect(compare(fromNumber(20), fromNumber(10))).toBe(1)
    })

    it('should compare with negatives', () => {
      expect(compare(fromNumber(-1), fromNumber(1))).toBe(-1)
      expect(compare(fromNumber(1), fromNumber(-1))).toBe(1)
    })

    it('should compare large numbers', () => {
      const a = fromString('99999999999999999999')
      const b = fromString('100000000000000000000')
      expect(compare(a, b)).toBe(-1)
    })
  })

  // Addition
  describe('Addition', () => {
    it('should add small numbers', () => {
      expect(toString(add(fromNumber(1), fromNumber(2)))).toBe('3')
    })

    it('should add with zero', () => {
      expect(toString(add(fromNumber(42), fromNumber(0)))).toBe('42')
    })

    it('should add with carry', () => {
      expect(toString(add(fromNumber(999999999), fromNumber(1)))).toBe('1000000000')
    })

    it('should add large numbers', () => {
      const a = fromString('12345678901234567890')
      const b = fromString('98765432109876543210')
      expect(toString(add(a, b))).toBe('111111111011111111100')
    })

    it('should add negatives', () => {
      expect(toString(add(fromNumber(5), fromNumber(-3)))).toBe('2')
      expect(toString(add(fromNumber(-5), fromNumber(-3)))).toBe('-8')
    })
  })

  // Subtraction
  describe('Subtraction', () => {
    it('should subtract small numbers', () => {
      expect(toString(subtract(fromNumber(5), fromNumber(3)))).toBe('2')
    })

    it('should subtract to get zero', () => {
      expect(isZero(subtract(fromNumber(42), fromNumber(42)))).toBe(true)
    })

    it('should subtract to get negative', () => {
      expect(toString(subtract(fromNumber(3), fromNumber(5)))).toBe('-2')
    })

    it('should subtract large numbers', () => {
      const a = fromString('1000000000000000000')
      const b = fromString('1')
      expect(toString(subtract(a, b))).toBe('999999999999999999')
    })
  })

  // Multiplication
  describe('Multiplication', () => {
    it('should multiply by zero', () => {
      expect(isZero(multiply(fromNumber(42), fromNumber(0)))).toBe(true)
    })

    it('should multiply by one', () => {
      expect(toString(multiply(fromNumber(42), fromNumber(1)))).toBe('42')
    })

    it('should multiply small numbers', () => {
      expect(toString(multiply(fromNumber(12), fromNumber(12)))).toBe('144')
    })

    it('should multiply large numbers (Karatsuba)', () => {
      const a = fromString('12345678901234567890')
      const b = fromString('98765432109876543210')
      const product = multiply(a, b)
      expect(toString(product)).toBe('1219326311370217952237463801111263526900')
    })

    it('should handle negative multiplication', () => {
      expect(toString(multiply(fromNumber(-3), fromNumber(5)))).toBe('-15')
      expect(toString(multiply(fromNumber(-3), fromNumber(-5)))).toBe('15')
    })
  })

  // Division
  describe('Division', () => {
    it('should divide evenly', () => {
      const { quotient, remainder } = divide(fromNumber(42), fromNumber(7))
      expect(toString(quotient)).toBe('6')
      expect(isZero(remainder)).toBe(true)
    })

    it('should divide with remainder', () => {
      const { quotient, remainder } = divide(fromNumber(17), fromNumber(5))
      expect(toString(quotient)).toBe('3')
      expect(toString(remainder)).toBe('2')
    })

    it('should divide large numbers', () => {
      const a = fromString('1000000000000000000')
      const b = fromString('1000000000')
      const { quotient } = divide(a, b)
      expect(toString(quotient)).toBe('1000000000')
    })

    it('should throw on division by zero', () => {
      expect(() => divide(fromNumber(42), fromNumber(0))).toThrow()
    })

    it('should handle negative division', () => {
      const { quotient } = divide(fromNumber(-10), fromNumber(3))
      expect(toString(quotient)).toBe('-3')
    })
  })

  // Modular Operations
  describe('Modular Operations', () => {
    it('should compute mod correctly', () => {
      expect(toString(mod(fromNumber(17), fromNumber(5)))).toBe('2')
    })

    it('should compute modular exponentiation', () => {
      expect(toString(modPow(fromNumber(2), fromNumber(10), fromNumber(1000)))).toBe('24')
    })

    it('should handle Fermats little theorem', () => {
      expect(toString(modPow(fromNumber(4), fromNumber(10), fromNumber(11)))).toBe('1')
    })

    it('should compute large modular exponentiation', () => {
      expect(toString(modPow(fromNumber(2), fromNumber(100), fromNumber(17)))).toBe('16')
    })
  })

  // GCD
  describe('GCD', () => {
    it('should compute GCD of coprime numbers', () => {
      expect(toString(gcd(fromNumber(17), fromNumber(13)))).toBe('1')
    })

    it('should compute GCD with common factor', () => {
      expect(toString(gcd(fromNumber(12), fromNumber(8)))).toBe('4')
    })

    it('should compute GCD of large numbers', () => {
      expect(toString(gcd(fromNumber(100), fromNumber(75)))).toBe('25')
    })
  })

  // Extended GCD
  describe('Extended GCD', () => {
    it('should satisfy Bezout identity', () => {
      const a = fromNumber(35)
      const b = fromNumber(15)
      const { gcd: g, x, y } = extendedGcd(a, b)
      const lhs = add(multiply(a, x), multiply(b, y))
      expect(toString(g)).toBe('5')
      expect(toString(lhs)).toBe('5')
    })
  })

  // Modular Inverse
  describe('Modular Inverse', () => {
    it('should compute modular inverse', () => {
      const inv = modInverse(fromNumber(3), fromNumber(7))
      expect(toString(inv)).toBe('5')
    })

    it('should throw when inverse does not exist', () => {
      expect(() => modInverse(fromNumber(4), fromNumber(8))).toThrow()
    })
  })

  // Primality Testing
  describe('Primality Testing', () => {
    it('should identify small primes', () => {
      expect(millerRabin(fromNumber(2))).toBe(true)
      expect(millerRabin(fromNumber(3))).toBe(true)
      expect(millerRabin(fromNumber(5))).toBe(true)
      expect(millerRabin(fromNumber(7))).toBe(true)
      expect(millerRabin(fromNumber(11))).toBe(true)
    })

    it('should identify composites', () => {
      expect(millerRabin(fromNumber(4))).toBe(false)
      expect(millerRabin(fromNumber(6))).toBe(false)
      expect(millerRabin(fromNumber(9))).toBe(false)
      expect(millerRabin(fromNumber(100))).toBe(false)
    })

    it('should identify larger primes', () => {
      expect(millerRabin(fromNumber(7919))).toBe(true)
      expect(millerRabin(fromNumber(104729))).toBe(true)
    })

    it('should identify Mersenne 31 as prime', () => {
      expect(millerRabin(fromNumber(2147483647))).toBe(true)
    })
  })

  // Run all theorems
  it('should pass all big integer theorem tests', () => {
    const results = runBigIntegerTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
