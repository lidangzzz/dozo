/**
 * Tests for parser.
 */

import { describe, it, expect } from 'vitest'
import { parse, tokenize, TokenType } from '@dozo/parser'

describe('Lexer', () => {
  it('should tokenize identifiers', () => {
    const tokens = tokenize('hello world')
    expect(tokens).toHaveLength(3) // two idents + EOF
    expect(tokens[0].type).toBe(TokenType.Ident)
    expect(tokens[0].value).toBe('hello')
    expect(tokens[1].type).toBe(TokenType.Ident)
    expect(tokens[1].value).toBe('world')
  })

  it('should tokenize keywords', () => {
    const tokens = tokenize('fun forall Type')
    expect(tokens[0].type).toBe(TokenType.Fun)
    expect(tokens[1].type).toBe(TokenType.Forall)
    expect(tokens[2].type).toBe(TokenType.Type)
  })

  it('should tokenize symbols', () => {
    const tokens = tokenize('-> => : ( )')
    expect(tokens[0].type).toBe(TokenType.Arrow)
    expect(tokens[1].type).toBe(TokenType.FatArrow)
    expect(tokens[2].type).toBe(TokenType.Colon)
    expect(tokens[3].type).toBe(TokenType.LParen)
    expect(tokens[4].type).toBe(TokenType.RParen)
  })

  it('should handle lambda syntax', () => {
    const tokens = tokenize('\\ x')
    expect(tokens[0].type).toBe(TokenType.Lambda)
    expect(tokens[1].type).toBe(TokenType.Ident)
  })

  it('should handle numbers', () => {
    const tokens = tokenize('42')
    expect(tokens[0].type).toBe(TokenType.Number)
    expect(tokens[0].value).toBe('42')
  })

  it('should skip line comments', () => {
    const tokens = tokenize('hello -- comment\nworld')
    expect(tokens).toHaveLength(3)
    expect(tokens[0].value).toBe('hello')
    expect(tokens[1].value).toBe('world')
  })
})

describe('Parser', () => {
  it('should parse Type', () => {
    const expr = parse('Type')
    expect(expr.tag).toBe('sort')
  })

  it('should parse Prop', () => {
    const expr = parse('Prop')
    expect(expr.tag).toBe('sort')
  })

  it('should parse arrow types', () => {
    const expr = parse('Type -> Type')
    expect(expr.tag).toBe('pi')
  })

  it('should parse lambda', () => {
    const expr = parse('fun x : Type => x')
    expect(expr.tag).toBe('lam')
  })

  it('should parse forall', () => {
    const expr = parse('forall x : Type, x')
    expect(expr.tag).toBe('pi')
  })

  it('should parse applications', () => {
    const expr = parse('f x y')
    expect(expr.tag).toBe('app')
  })

  it('should parse parenthesized expressions', () => {
    const expr = parse('(f x)')
    expect(expr.tag).toBe('app')
  })

  it('should parse complex expressions', () => {
    const expr = parse('fun f : Type -> Type => f Type')
    expect(expr.tag).toBe('lam')
  })
})
