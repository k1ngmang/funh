include "Stmt.dfy"
include "../lexer/LanguageException.dfy"

module ParseResults {
  import opened Statements
  import opened LanguageErrors

  datatype ParseResult =
    Program(statements: seq<Stmt>)
    | SyntaxError(error: LanguageException)
}
