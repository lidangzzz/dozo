/**
 * Parser for Dozo surface syntax.
 *
 * Grammar:
 *   expr ::= lambda | pi | let | arrow
 *   lambda ::= 'fun' ident ':' expr '=>' expr
 *   pi ::= 'forall' ident ':' expr ',' expr
 *   let ::= 'let' ident ':' expr ':=' expr ';' expr
 *   arrow ::= app ('->' app)*
 *   app ::= atom+
 *   atom ::= ident | '(' expr ')' | 'Type' | 'Prop' | 'Sort' level
 */

import { TokenType, type Token, tokenize } from './lexer.js'
import {
  type NamedExpr,
  namedVar,
  namedSort,
  namedPi,
  namedLam,
  namedApp,
  namedConst,
  namedLet,
} from '@dozo/core'
import { lvlZero, lvlSucc, lvlParam, type Level } from '@dozo/core'

/**
 * Parse error.
 */
export class ParseError extends Error {
  constructor(message: string, public token: Token) {
    super(`${message} at line ${token.line}, column ${token.column}`)
    this.name = 'ParseError'
  }
}

/**
 * Parser state.
 */
class Parser {
  private pos = 0

  constructor(private tokens: Token[]) {}

  /**
   * Parse an expression.
   */
  parseExpr(): NamedExpr {
    return this.parseLambda()
  }

  private parseLambda(): NamedExpr {
    if (this.check(TokenType.Lambda) || this.check(TokenType.Fun)) {
      this.advance() // consume fun/λ

      // Parse binder
      const name = this.expect(TokenType.Ident, 'Expected identifier')
      this.expect(TokenType.Colon, 'Expected \':\'')
      const type = this.parseExpr()
      this.expect(TokenType.FatArrow, 'Expected \' => \'')

      const body = this.parseExpr()
      return namedLam(name.value, type, body)
    }

    return this.parsePi()
  }

  private parsePi(): NamedExpr {
    if (this.check(TokenType.Forall)) {
      this.advance() // consume forall

      // Parse binder
      const name = this.expect(TokenType.Ident, 'Expected identifier')
      this.expect(TokenType.Colon, 'Expected \':\'')
      const type = this.parseExpr()
      this.expect(TokenType.Comma, 'Expected \',\'')

      const body = this.parseExpr()
      return namedPi(name.value, type, body)
    }

    return this.parseArrow()
  }

  private parseArrow(): NamedExpr {
    let left = this.parseApp()

    while (this.check(TokenType.Arrow)) {
      this.advance() // consume ->
      const right = this.parseApp()
      // Non-dependent arrow: A -> B is sugar for (x : A) -> B
      left = namedPi('_', left, right)
    }

    return left
  }

  private parseApp(): NamedExpr {
    let fn = this.parseAtom()

    while (this.isAtomStart()) {
      const arg = this.parseAtom()
      fn = namedApp(fn, arg)
    }

    return fn
  }

  private parseAtom(): NamedExpr {
    // Type
    if (this.check(TokenType.Type)) {
      this.advance()
      return namedSort(lvlSucc(lvlZero))
    }

    // Prop
    if (this.check(TokenType.Prop)) {
      this.advance()
      return namedSort(lvlZero)
    }

    // Sort u
    if (this.check(TokenType.Sort)) {
      this.advance()
      const level = this.parseLevel()
      return namedSort(level)
    }

    // Identifier or constant
    if (this.check(TokenType.Ident)) {
      const tok = this.advance()
      return namedVar(tok.value)
    }

    // Underscore (wildcard)
    if (this.check(TokenType.Underscore)) {
      this.advance()
      return namedVar('_')
    }

    // Number as level
    if (this.check(TokenType.Number)) {
      const tok = this.advance()
      const n = parseInt(tok.value, 10)
      return namedSort(levelFromNat(n))
    }

    // Parenthesized expression
    if (this.check(TokenType.LParen)) {
      this.advance() // consume (
      const expr = this.parseExpr()
      this.expect(TokenType.RParen, 'Expected \')\'')
      return expr
    }

    throw new ParseError(`Unexpected token: ${this.current().value}`, this.current())
  }

  private parseLevel(): Level {
    if (this.check(TokenType.Number)) {
      const tok = this.advance()
      return levelFromNat(parseInt(tok.value, 10))
    }
    if (this.check(TokenType.Ident)) {
      const tok = this.advance()
      return lvlParam(tok.value)
    }
    return lvlZero
  }

  private isAtomStart(): boolean {
    return (
      this.check(TokenType.Ident) ||
      this.check(TokenType.Underscore) ||
      this.check(TokenType.LParen) ||
      this.check(TokenType.Type) ||
      this.check(TokenType.Prop) ||
      this.check(TokenType.Sort) ||
      this.check(TokenType.Number)
    )
  }

  private check(type: TokenType): boolean {
    return this.current().type === type
  }

  private advance(): Token {
    const tok = this.tokens[this.pos]
    if (this.pos < this.tokens.length - 1) {
      this.pos++
    }
    return tok
  }

  private current(): Token {
    return this.tokens[this.pos]
  }

  /**
   * Check if the parser has reached the end of input.
   */
  isAtEnd(): boolean {
    return this.current().type === TokenType.EOF
  }

  private expect(type: TokenType, message: string): Token {
    if (!this.check(type)) {
      throw new ParseError(message, this.current())
    }
    return this.advance()
  }
}

/**
 * Convert a natural number to a level.
 */
function levelFromNat(n: number): Level {
  let level = lvlZero
  for (let i = 0; i < n; i++) {
    level = lvlSucc(level)
  }
  return level
}

/**
 * Parse a source string into a named expression.
 */
export function parse(source: string): NamedExpr {
  const tokens = tokenize(source)
  const parser = new Parser(tokens)
  return parser.parseExpr()
}

/**
 * Parse multiple expressions from source.
 */
export function parseAll(source: string): NamedExpr[] {
  const tokens = tokenize(source)
  const parser = new Parser(tokens)
  const exprs: NamedExpr[] = []

  while (!parser.isAtEnd()) {
    exprs.push(parser.parseExpr())
  }

  return exprs
}
