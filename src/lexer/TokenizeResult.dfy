include "Token.dfy"
include "LanguageException.dfy"

module Tokenization {
  import opened Tokens
  import opened LanguageErrors

  datatype TokenizeResult =
    Success(tokens: seq<Token>)
    | Failure(error: LanguageException)
}
