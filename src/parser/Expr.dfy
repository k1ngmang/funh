include "../lexer/Token.dfy"

module Expressions {
  import opened Tokens
  import opened TokenKinds

  datatype Expr =
    Literal(token: Token)
    | Identifier(name: string)
    | Unary(op: TokenType, operand: Expr)
    | Binary(op: TokenType, left: Expr, right: Expr)
    | Conditional(condition: Expr, whenTrue: Expr, whenFalse: Expr)
    | Assignment(target: string, value: Expr)
    | Call(callee: Expr, arguments: seq<Expr>)
}
