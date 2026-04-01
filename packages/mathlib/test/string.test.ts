/**
 * Tests for String operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createStringEnv,
  stringLength,
  stringAppend,
  stringConcat,
  stringSubstring,
  stringGet,
  stringRev,
  stringMap,
  stringFilter,
  stringFoldl,
  stringForall,
  stringExists,
  stringContains,
  stringStartsWith,
  stringEndsWith,
  stringSplit,
  stringJoin,
  stringReplace,
  stringToUpper,
  stringToLower,
  stringTrim,
  stringPadLeft,
  stringPadRight,
  stringEq,
  stringLe,
  stringLt,
  charToUpper,
  charToLower,
  isAlpha,
  isDigit,
  isAlphaNum,
  isWhitespace,
  charToNat,
  natToChar,
  append_empty_left,
  append_empty_right,
  append_assoc,
  length_append,
  reverse_empty,
  reverse_singleton,
  reverse_append,
  reverse_reverse,
  length_reverse,
  map_empty,
  map_append,
  filter_empty,
  char_nat_roundtrip,
  nat_char_roundtrip,
  runStringTheorems
} from '../src/Data/String'

describe('String operations', () => {
  it('should create environment', () => {
    const env = createStringEnv()
    expect(env.has('String')).toBe(true)
    expect(env.has('Char')).toBe(true)
  })

  it('should compute length', () => {
    expect(stringLength('')).toBe(0)
    expect(stringLength('hello')).toBe(5)
  })

  it('should append strings', () => {
    expect(stringAppend('hello', 'world')).toBe('helloworld')
  })

  it('should concat strings', () => {
    expect(stringConcat(['a', 'b', 'c'])).toBe('abc')
  })

  it('should get substring', () => {
    expect(stringSubstring('hello', 1, 4)).toBe('ell')
  })

  it('should get character', () => {
    expect(stringGet('hello', 0)).toBe('h')
    expect(stringGet('hello', 4)).toBe('o')
    expect(stringGet('hello', -1)).toBeNull()
    expect(stringGet('hello', 5)).toBeNull()
  })

  it('should reverse strings', () => {
    expect(stringRev('hello')).toBe('olleh')
    expect(stringRev('')).toBe('')
    expect(stringRev('a')).toBe('a')
  })

  it('should map over characters', () => {
    expect(stringMap(c => c.toUpperCase(), 'hello')).toBe('HELLO')
  })

  it('should filter characters', () => {
    expect(stringFilter(c => c !== 'l', 'hello')).toBe('heo')
  })

  it('should fold over characters', () => {
    expect(stringFoldl((acc, c) => acc + c, '', 'hello')).toBe('hello')
  })

  it('should check forall and exists', () => {
    expect(stringForall(c => c >= 'a' && c <= 'z', 'hello')).toBe(true)
    expect(stringForall(c => c >= 'a' && c <= 'z', 'Hello')).toBe(false)
    expect(stringExists(c => c >= 'A' && c <= 'Z', 'Hello')).toBe(true)
  })

  it('should check containment', () => {
    expect(stringContains('hello world', 'world')).toBe(true)
    expect(stringContains('hello', 'xyz')).toBe(false)
  })

  it('should check starts/ends with', () => {
    expect(stringStartsWith('hello', 'hel')).toBe(true)
    expect(stringStartsWith('hello', 'xyz')).toBe(false)
    expect(stringEndsWith('hello', 'llo')).toBe(true)
  })

  it('should split and join', () => {
    expect(stringSplit('a,b,c', ',')).toEqual(['a', 'b', 'c'])
    expect(stringJoin(['a', 'b', 'c'], ',')).toBe('a,b,c')
  })

  it('should replace', () => {
    expect(stringReplace('hello world', 'o', '0')).toBe('hell0 w0rld')
  })

  it('should change case', () => {
    expect(stringToUpper('hello')).toBe('HELLO')
    expect(stringToLower('HELLO')).toBe('hello')
  })

  it('should trim', () => {
    expect(stringTrim('  hello  ')).toBe('hello')
  })

  it('should pad', () => {
    expect(stringPadLeft('5', 3, '0')).toBe('005')
    expect(stringPadRight('5', 3, '0')).toBe('500')
  })

  it('should compare strings', () => {
    expect(stringEq('hello', 'hello')).toBe(true)
    expect(stringEq('hello', 'world')).toBe(false)
    expect(stringLe('a', 'b')).toBe(true)
    expect(stringLt('a', 'b')).toBe(true)
  })

  it('should handle character operations', () => {
    expect(charToUpper('a')).toBe('A')
    expect(charToLower('A')).toBe('a')
    expect(isAlpha('a')).toBe(true)
    expect(isAlpha('1')).toBe(false)
    expect(isDigit('5')).toBe(true)
    expect(isDigit('a')).toBe(false)
    expect(isAlphaNum('a')).toBe(true)
    expect(isAlphaNum('5')).toBe(true)
    expect(isWhitespace(' ')).toBe(true)
    expect(isWhitespace('a')).toBe(false)
  })

  it('should convert char to/from nat', () => {
    expect(charToNat('A')).toBe(65)
    expect(natToChar(65)).toBe('A')
  })

  it('should satisfy append laws', () => {
    expect(append_empty_left('hello')).toBe(true)
    expect(append_empty_right('hello')).toBe(true)
    expect(append_assoc('hello', ' ', 'world')).toBe(true)
    expect(length_append('hello', 'world')).toBe(true)
  })

  it('should satisfy reverse laws', () => {
    expect(reverse_empty()).toBe(true)
    expect(reverse_singleton('a')).toBe(true)
    expect(reverse_append('hello', 'world')).toBe(true)
    expect(reverse_reverse('hello')).toBe(true)
    expect(length_reverse('hello')).toBe(true)
  })

  it('should satisfy map laws', () => {
    const toUpper = (c: string) => c.toUpperCase()
    expect(map_empty(toUpper)).toBe(true)
    expect(map_append(toUpper, 'hello', 'world')).toBe(true)
  })

  it('should satisfy filter laws', () => {
    expect(filter_empty(c => c >= 'a')).toBe(true)
  })

  it('should satisfy char/nat roundtrip', () => {
    expect(char_nat_roundtrip('A')).toBe(true)
    expect(nat_char_roundtrip(65)).toBe(true)
  })

  it('should pass all string theorem tests', () => {
    const results = runStringTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
