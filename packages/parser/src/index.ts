/**
 * @dozo/parser - Parser for Dozo theorem prover
 *
 * This package provides:
 * - Lexer for tokenizing source code
 * - Parser for building AST
 * - Pretty printer for displaying expressions
 */

export { tokenize, Lexer, TokenType, type Token } from './lexer.js'
export { parse, parseAll, ParseError } from './parser.js'
export { prettyPrint, prettyPrintNamed } from './pretty.js'
