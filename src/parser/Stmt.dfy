include "Expr.dfy"
include "Optional.dfy"

module Statements {
  import opened Expressions
  import opened Options

  datatype Stmt =
    Empty
    | ExprStmt(expression: Expr)
    | Binding(isConst: bool, name: string, initializer: Optional<Expr>)
    | Block(statements: seq<Stmt>)
    | If(condition: Expr, thenBranch: Stmt, elseBranch: Optional<Stmt>)
    | While(condition: Expr, loopBody: Stmt)
    | Function(name: string, parameters: seq<string>, body: seq<Stmt>)
    | Return(value: Optional<Expr>)
}
