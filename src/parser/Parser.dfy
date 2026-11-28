include "StatementParser.dfy"
include "ParseResult.dfy"

module Parser {
  import opened Grammar
  import opened ParseResults
  import opened ParseSteps
  import opened StatementParser
  import opened TokenStream
  import opened Tokens
  import opened TokenKinds
  import opened LanguageErrors

  method Parse(tokens: seq<Token>) returns (result: ParseResult)
    ensures result.Program? ==> ProgramSyntax(tokens, result.statements)
  {
    if !HasEof(tokens) {
      var offset := if |tokens| == 0 then 0 else tokens[|tokens| - 1].offset;
      return SyntaxError(LanguageException("Expected end-of-file token", offset));
    }

    var items := ParseItems(tokens, 0, EOF, false);
    match items {
      case Parsed(statements, next) =>
        if next + 1 == |tokens| {
          return Program(statements);
        }
        return SyntaxError(LanguageException("Unexpected token after end of file", tokens[next + 1].offset));
      case Rejected(error) =>
        return SyntaxError(error);
    }
  }
}
