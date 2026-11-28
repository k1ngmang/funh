include "../lexer/Token.dfy"
include "ParseStep.dfy"

module TokenStream {
  import opened Tokens
  import opened TokenKinds
  import opened ParseSteps
  import opened LanguageErrors

  predicate HasEof(tokens: seq<Token>) {
    |tokens| > 0 && tokens[|tokens| - 1].kind == EOF
  }

  function Take(tokens: seq<Token>, pos: nat, kind: TokenType, message: string): (result: Step<Token>)
    requires HasEof(tokens) && pos < |tokens| && kind != EOF
    ensures result.Parsed? ==> (
      result.value == tokens[pos] && tokens[pos].kind == kind && result.next == pos + 1 < |tokens|
    )
  {
    if tokens[pos].kind == kind then Parsed(tokens[pos], pos + 1)
    else Rejected(LanguageException(message, tokens[pos].offset))
  }
}
