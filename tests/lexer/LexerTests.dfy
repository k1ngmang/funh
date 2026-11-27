module LexerTests {
  import opened Lex = Lexer

  method {:test} TokenizesExpression() {
    var lexer := new Lex.Lexer("\t12 +\n3\r");
    var result := lexer.tokenize();
    expect result == Success([
      Token("12", NUMBER, 1), Token("+", PLUS, 4), Token("3", NUMBER, 6), Token("", EOF, 8)
    ]);
  }

  method {:test} ReportsUnexpectedCharacter() {
    var lexer := new Lex.Lexer("12 @");
    var result := lexer.tokenize();
    expect result == Failure(LanguageException("Unexpected character '@'", 3));
  }
}
