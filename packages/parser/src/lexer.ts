/**
 * Lexer for Dozo surface syntax.
 *
 * Tokens:
 * - Identifiers: lowercase and uppercase starting with letters
 * - Keywords: fun, forall, Type, Prop, let, in, Sort
 * - Symbols: (, ), :, ->, =>, \, λ
 * - Numbers: for universe levels
 */

export enum TokenType {
  // Literals
  Ident = 'Ident',
  Number = 'Number',

  // Keywords
  Fun = 'Fun',        // fun, λ
  Forall = 'Forall',  // forall, ∀
  Type = 'Type',      // Type
  Prop = 'Prop',      // Prop
  Sort = 'Sort',      // Sort
  Let = 'Let',        // let
  In = 'In',          // in
  Def = 'Def',        // def
  Axiom = 'Axiom',    // axiom


  // Symbols
  LParen = 'LParen',    // (
  RParen = 'RParen',    // )
  Colon = 'Colon',      // :
  Arrow = 'Arrow',      // ->
  FatArrow = 'FatArrow', // =>
  Equals = 'Equals',    // =
  Lambda = 'Lambda',    // \ or λ
  Comma = 'Comma',      // ,
  Dot = 'Dot',          // .
  Underscore = 'Underscore', // _

  // Special
  EOF = 'EOF',
}

export interface Token {
  type: TokenType
  value: string
  line: number
  column: number
}

const KEYWORDS: Record<string, TokenType> = {
  fun: TokenType.Fun,
  forall: TokenType.Forall,
  Type: TokenType.Type,
  Prop: TokenType.Prop,
  Sort: TokenType.Sort,
  let: TokenType.Let,
  in: TokenType.In,
  def: TokenType.Def,
  axiom: TokenType.Axiom,
}

export class Lexer {
  private pos = 0
  private line = 1
  private column = 1

  constructor(private source: string) {}

  /**
   * Get the next token from the source.
   */
  nextToken(): Token {
    this.skipWhitespace()

    if (this.pos >= this.source.length) {
      return { type: TokenType.EOF, value: '', line: this.line, column: this.column }
    }

    const startLine = this.line
    const startColumn = this.column
    const char = this.source[this.pos]

    // Identifiers and keywords
    if (isAlpha(char) || char === '_') {
      return this.readIdent(startLine, startColumn)
    }

    // Numbers
    if (isDigit(char)) {
      return this.readNumber(startLine, startColumn)
    }

    // Two-character tokens
    if (this.pos + 1 < this.source.length) {
      const twoChar = this.source.slice(this.pos, this.pos + 2)
      switch (twoChar) {
        case '->':
          this.advance(2)
          return { type: TokenType.Arrow, value: '->', line: startLine, column: startColumn }
        case '=>':
          this.advance(2)
          return { type: TokenType.FatArrow, value: '=>', line: startLine, column: startColumn }
      }
    }

    // Single-character tokens
    this.advance(1)
    switch (char) {
      case '(':
        return { type: TokenType.LParen, value: '(', line: startLine, column: startColumn }
      case ')':
        return { type: TokenType.RParen, value: ')', line: startLine, column: startColumn }
      case ':':
        return { type: TokenType.Colon, value: ':', line: startLine, column: startColumn }
      case '=':
        return { type: TokenType.Equals, value: '=', line: startLine, column: startColumn }
      case '\\':
        return { type: TokenType.Lambda, value: '\\', line: startLine, column: startColumn }
      case 'λ':
        return { type: TokenType.Lambda, value: 'λ', line: startLine, column: startColumn }
      case ',':
        return { type: TokenType.Comma, value: ',', line: startLine, column: startColumn }
      case '.':
        return { type: TokenType.Dot, value: '.', line: startLine, column: startColumn }
      case '_':
        return { type: TokenType.Underscore, value: '_', line: startLine, column: startColumn }
      default:
        throw new Error(`Unexpected character: ${char} at line ${startLine}, column ${startColumn}`)
    }
  }

  /**
   * Tokenize the entire source.
   */
  tokenize(): Token[] {
    const tokens: Token[] = []
    let token = this.nextToken()
    while (token.type !== TokenType.EOF) {
      tokens.push(token)
      token = this.nextToken()
    }
    tokens.push(token) // EOF
    return tokens
  }

  private readIdent(startLine: number, startColumn: number): Token {
    const start = this.pos
    while (this.pos < this.source.length && isIdentChar(this.source[this.pos])) {
      this.advance(1)
    }
    const value = this.source.slice(start, this.pos)
    const type = KEYWORDS[value] ?? TokenType.Ident
    return { type, value, line: startLine, column: startColumn }
  }

  private readNumber(startLine: number, startColumn: number): Token {
    const start = this.pos
    while (this.pos < this.source.length && isDigit(this.source[this.pos])) {
      this.advance(1)
    }
    const value = this.source.slice(start, this.pos)
    return { type: TokenType.Number, value, line: startLine, column: startColumn }
  }

  private skipWhitespace(): void {
    while (this.pos < this.source.length) {
      const char = this.source[this.pos]
      if (char === ' ' || char === '\t' || char === '\r') {
        this.advance(1)
      } else if (char === '\n') {
        this.line++
        this.column = 1
        this.pos++
      } else if (char === '-' && this.pos + 1 < this.source.length && this.source[this.pos + 1] === '-') {
        // Line comment
        while (this.pos < this.source.length && this.source[this.pos] !== '\n') {
          this.advance(1)
        }
      } else {
        break
      }
    }
  }

  private advance(n: number): void {
    for (let i = 0; i < n; i++) {
      this.pos++
      this.column++
    }
  }
}

function isAlpha(c: string): boolean {
  return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}

function isDigit(c: string): boolean {
  return c >= '0' && c <= '9'
}

function isIdentChar(c: string): boolean {
  return isAlpha(c) || isDigit(c) || c === '_' || c === '\''
}

/**
 * Tokenize source code.
 */
export function tokenize(source: string): Token[] {
  return new Lexer(source).tokenize()
}
