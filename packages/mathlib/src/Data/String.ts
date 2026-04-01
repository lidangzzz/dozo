/**
 * String operations, inspired by mathlib4's Data.String.*
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

export function createStringEnv(): Environment {
  const env = Environment.empty()
  env.axiom('String', eSort(lvlSucc(lvlZero)))
  env.axiom('Char', eSort(lvlSucc(lvlZero)))
  return env
}

// Basic string operations
export function stringLength(s: string): number {
  return s.length
}

export function stringAppend(s1: string, s2: string): string {
  return s1 + s2
}

export function stringConcat(strs: string[]): string {
  return strs.join('')
}

export function stringSubstring(s: string, start: number, end: number): string {
  return s.substring(start, end)
}

export function stringGet(s: string, i: number): string | null {
  if (i < 0 || i >= s.length) return null
  return s[i]
}

export function stringRev(s: string): string {
  return s.split('').reverse().join('')
}

export function stringMap(f: (c: string) => string, s: string): string {
  return s.split('').map(f).join('')
}

export function stringFilter(p: (c: string) => boolean, s: string): string {
  return s.split('').filter(p).join('')
}

export function stringFoldl(f: (acc: string, c: string) => string, init: string, s: string): string {
  return s.split('').reduce(f, init)
}

export function stringForall(p: (c: string) => boolean, s: string): boolean {
  return s.split('').every(p)
}

export function stringExists(p: (c: string) => boolean, s: string): boolean {
  return s.split('').some(p)
}

export function stringContains(s: string, sub: string): boolean {
  return s.includes(sub)
}

export function stringStartsWith(s: string, prefix: string): boolean {
  return s.startsWith(prefix)
}

export function stringEndsWith(s: string, suffix: string): boolean {
  return s.endsWith(suffix)
}

export function stringSplit(s: string, sep: string): string[] {
  return s.split(sep)
}

export function stringJoin(strs: string[], sep: string): string {
  return strs.join(sep)
}

export function stringReplace(s: string, from: string, to: string): string {
  return s.split(from).join(to)
}

export function stringToUpper(s: string): string {
  return s.toUpperCase()
}

export function stringToLower(s: string): string {
  return s.toLowerCase()
}

export function stringTrim(s: string): string {
  return s.trim()
}

export function stringPadLeft(s: string, len: number, c: string): string {
  return s.padStart(len, c)
}

export function stringPadRight(s: string, len: number, c: string): string {
  return s.padEnd(len, c)
}

export function stringEq(s1: string, s2: string): boolean {
  return s1 === s2
}

export function stringLe(s1: string, s2: string): boolean {
  return s1 <= s2
}

export function stringLt(s1: string, s2: string): boolean {
  return s1 < s2
}

// Character operations
export function charToUpper(c: string): string {
  return c.toUpperCase()
}

export function charToLower(c: string): string {
  return c.toLowerCase()
}

export function isAlpha(c: string): boolean {
  return /^[a-zA-Z]$/.test(c)
}

export function isDigit(c: string): boolean {
  return /^[0-9]$/.test(c)
}

export function isAlphaNum(c: string): boolean {
  return isAlpha(c) || isDigit(c)
}

export function isWhitespace(c: string): boolean {
  return /^\s$/.test(c)
}

export function charToNat(c: string): number {
  return c.charCodeAt(0)
}

export function natToChar(n: number): string {
  return String.fromCharCode(n)
}

// Theorems
export function append_empty_left(s: string): boolean {
  return stringEq(stringAppend('', s), s)
}

export function append_empty_right(s: string): boolean {
  return stringEq(stringAppend(s, ''), s)
}

export function append_assoc(s1: string, s2: string, s3: string): boolean {
  return stringEq(stringAppend(stringAppend(s1, s2), s3), stringAppend(s1, stringAppend(s2, s3)))
}

export function length_append(s1: string, s2: string): boolean {
  return stringLength(stringAppend(s1, s2)) === stringLength(s1) + stringLength(s2)
}

export function reverse_empty(): boolean {
  return stringEq(stringRev(''), '')
}

export function reverse_singleton(c: string): boolean {
  return stringEq(stringRev(c), c)
}

export function reverse_append(s1: string, s2: string): boolean {
  return stringEq(stringRev(stringAppend(s1, s2)), stringAppend(stringRev(s2), stringRev(s1)))
}

export function reverse_reverse(s: string): boolean {
  return stringEq(stringRev(stringRev(s)), s)
}

export function length_reverse(s: string): boolean {
  return stringLength(stringRev(s)) === stringLength(s)
}

export function map_empty(f: (c: string) => string): boolean {
  return stringEq(stringMap(f, ''), '')
}

export function map_append(f: (c: string) => string, s1: string, s2: string): boolean {
  return stringEq(stringMap(f, stringAppend(s1, s2)), stringAppend(stringMap(f, s1), stringMap(f, s2)))
}

export function filter_empty(p: (c: string) => boolean): boolean {
  return stringEq(stringFilter(p, ''), '')
}

export function char_nat_roundtrip(c: string): boolean {
  return natToChar(charToNat(c)) === c
}

export function nat_char_roundtrip(n: number): boolean {
  return charToNat(natToChar(n)) === n
}

export function runStringTheorems(): { name: string; result: boolean }[] {
  const toUpper = (c: string) => c.toUpperCase()
  const isDigit = (c: string) => c >= '0' && c <= '9'

  return [
    { name: 'append_empty_left', result: append_empty_left('hello') },
    { name: 'append_empty_right', result: append_empty_right('hello') },
    { name: 'append_assoc', result: append_assoc('hello', ' ', 'world') },
    { name: 'length_append', result: length_append('hello', 'world') },
    { name: 'reverse_empty', result: reverse_empty() },
    { name: 'reverse_singleton', result: reverse_singleton('a') },
    { name: 'reverse_append', result: reverse_append('hello', 'world') },
    { name: 'reverse_reverse', result: reverse_reverse('hello') },
    { name: 'length_reverse', result: length_reverse('hello') },
    { name: 'map_empty', result: map_empty(toUpper) },
    { name: 'map_append', result: map_append(toUpper, 'hello', 'world') },
    { name: 'filter_empty', result: filter_empty(isDigit) },
    { name: 'char_nat_roundtrip', result: char_nat_roundtrip('A') },
    { name: 'nat_char_roundtrip', result: nat_char_roundtrip(65) },
  ]
}
