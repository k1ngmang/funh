module Lexer {
  datatype TokenType = EQ | PLUS | MINUS | STAR | SLASH | NUMBER | EOF
  datatype Token = Token(name: string, kind: TokenType, offset: nat)
  datatype LanguageException = LanguageException(message: string, offset: nat)
  datatype TokenizeResult = Success(tokens: seq<Token>) | Failure(error: LanguageException)

  const operators := map['=' := EQ, '+' := PLUS, '-' := MINUS, '*' := STAR, '/' := SLASH]

  predicate IsDigit(c: char) { '0' <= c <= '9' }

  // todo : переделать
  predicate IsWhitespace(c: char) { c in " \t\n\r" }

  ghost predicate TokenAt(input: string, token: Token, end: nat)
    requires end <= |input|
  {
    var start := token.offset;
    start < end && token.name == input[start..end] &&
    (if input[start] in operators then
      token.kind == operators[input[start]] && end == start + 1
    else
      token.kind == NUMBER &&
      (forall i :: start <= i < end ==> IsDigit(input[i])) &&
      (end == |input| || !IsDigit(input[end])))
  }

  ghost predicate LexedPrefix(input: string, end: nat, tokens: seq<Token>)
    requires end <= |input|
    decreases end
  {
    if end == 0 then tokens == []
    else
      (IsWhitespace(input[end - 1]) && LexedPrefix(input, end - 1, tokens)) ||
      (|tokens| > 0 &&
        (var last := tokens[|tokens| - 1];
        TokenAt(input, last, end) && LexedPrefix(input, last.offset, tokens[..|tokens| - 1])))
  }

  class Lexer {
    const input: string

    constructor(input: string)
      ensures this.input == input
    {
      this.input := input;
    }

    method tokenize() returns (result: TokenizeResult)
      ensures match result
        case Success(tokens) =>
          |tokens| > 0 &&
          tokens[|tokens| - 1] == Token("", EOF, |input|) &&
          LexedPrefix(input, |input|, tokens[..|tokens| - 1])
        case Failure(error) =>
          error.offset < |input| &&
          !IsWhitespace(input[error.offset]) &&
          input[error.offset] !in operators &&
          !IsDigit(input[error.offset]) &&
          error.message == "Unexpected character '" + [input[error.offset]] + "'" &&
          (exists prefix :: LexedPrefix(input, error.offset, prefix))
    {
      var tokens: seq<Token> := [];
      var position: nat := 0;
      while position < |input|
        invariant position <= |input|
        invariant LexedPrefix(input, position, tokens)
      {
        var start := position;
        var c := input[position];
        position := position + 1;

        var kind: TokenType;
        if IsWhitespace(c) {
          continue;
        } else if c in operators {
          kind := operators[c];
        } else if IsDigit(c) {
          while position < |input| && IsDigit(input[position])
            invariant start < position <= |input|
            invariant forall i :: start <= i < position ==> IsDigit(input[i])
          {
            position := position + 1;
          }
          kind := NUMBER;
        } else {
          assert exists prefix :: LexedPrefix(input, start, prefix);
          return Failure(LanguageException("Unexpected character '" + [c] + "'", start));
        }

        var token := Token(input[start..position], kind, start);
        assert TokenAt(input, token, position);
        tokens := tokens + [token];
      }
      return Success(tokens + [Token("", EOF, position)]);
    }
  }
}
