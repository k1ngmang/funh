include "LexicalGrammar.dfy"
include "TokenizeResult.dfy"

module Lexer {
  import opened TokenKinds
  import opened Tokens
  import opened LanguageErrors
  import opened Tokenization
  import opened LexicalGrammar

  ghost function TokenizeSource(input: string): TokenizeResult {
    TokenizeFrom(input, 0, false, [])
  }

  function {:tailrecursion true} TokenizeFrom(
    input: string, start: nat, lineBreakBefore: bool, tokens: seq<Token>
  ): (result: TokenizeResult)
    requires start <= |input|
    ensures result.Success? ==> (
      |result.tokens| > 0 &&
      result.tokens[|result.tokens| - 1].kind == EOF &&
      result.tokens[|result.tokens| - 1].offset == |input|
    )
    ensures result.Failure? ==> result.error.offset <= |input|
    decreases |input| - start
  {
    if start == |input| then
      Success(tokens + [Token("", EOF, start, lineBreakBefore)])
    else
      match Scan(input, start)
      case Trivia(end, hasLineBreak) =>
        TokenizeFrom(input, end, lineBreakBefore || hasLineBreak, tokens)
      case Lexeme(end, kind) =>
        TokenizeFrom(input, end, false, tokens + [Token(input[start..end], kind, start, lineBreakBefore)])
      case Invalid(message, offset) =>
        Failure(LanguageException(message, offset))
  }

  class Lexer {
    const input: string

    constructor(input: string)
      ensures this.input == input
    {
      this.input := input;
    }

    method tokenize() returns (result: TokenizeResult)
      ensures result == TokenizeSource(input)
      ensures result.Success? ==> (
        |result.tokens| > 0 &&
        result.tokens[|result.tokens| - 1].kind == EOF &&
        result.tokens[|result.tokens| - 1].offset == |input|
      )
      ensures result.Failure? ==> result.error.offset <= |input|
    {
      result := TokenizeFrom(input, 0, false, []);
    }
  }
}
