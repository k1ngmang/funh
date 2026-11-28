include "../../src/lexer/Lexer.dfy"

module LexerTests {
  import Lex = Lexer
  import opened TokenKinds
  import opened Tokens
  import opened LanguageErrors
  import opened Tokenization

  method Check(source: string, expected: TokenizeResult) {
    var lexer := new Lex.Lexer(source);
    var result := lexer.tokenize();
    expect result == expected;
  }

  method {:test} TokenizesExpression() {
    Check("\t12 +\n3\r", Success([
      Token("12", NUMBER, 1),
      Token("+", PLUS, 4),
      Token("3", NUMBER, 6, true),
      Token("", EOF, 8, true)
    ]));
  }

  method {:test} TokenizesKeywordsIdentifiersAndNumbers() {
    Check("let $x_1=0xCA_FE + .5e+2;\nreturn $x_1!==false;", Success([
      Token("let", LET, 0),
      Token("$x_1", IDENTIFIER, 4),
      Token("=", EQ, 8),
      Token("0xCA_FE", NUMBER, 9),
      Token("+", PLUS, 17),
      Token(".5e+2", NUMBER, 19),
      Token(";", SEMICOLON, 24),
      Token("return", RETURN, 26, true),
      Token("$x_1", IDENTIFIER, 33),
      Token("!==", BANG_EQ_EQ, 37),
      Token("false", FALSE, 40),
      Token(";", SEMICOLON, 45),
      Token("", EOF, 46)
    ]));
    Check("0b10_01 0O7 1_000. 1e-2 nullish undefined", Success([
      Token("0b10_01", NUMBER, 0),
      Token("0O7", NUMBER, 8),
      Token("1_000.", NUMBER, 12),
      Token("1e-2", NUMBER, 19),
      Token("nullish", IDENTIFIER, 24),
      Token("undefined", IDENTIFIER, 32),
      Token("", EOF, 41)
    ]));
  }

  method {:test} SkipsCommentsAndPreservesLineBreaks() {
    Check("a/*\U{2028}*/b// text\r\nc / d /= 2", Success([
      Token("a", IDENTIFIER, 0),
      Token("b", IDENTIFIER, 6, true),
      Token("c", IDENTIFIER, 16, true),
      Token("/", SLASH, 18),
      Token("d", IDENTIFIER, 20),
      Token("/=", SLASH_EQ, 22),
      Token("2", NUMBER, 25),
      Token("", EOF, 26)
    ]));
    Check("#!funh\n\U{00A0}true/* ok */", Success([
      Token("true", TRUE, 8, true),
      Token("", EOF, 20)
    ]));
    Check("", Success([Token("", EOF, 0)]));
  }

  method {:test} KeepsRawStringLiterals() {
    var singleQuoted := "'it\\'s'";
    var escaped := "\"a\\x41\\u0042\\u{1F600}\"";
    var continued := "\"\\\r\ncontinued\"";
    Check(singleQuoted + " " + escaped + " " + continued, Success([
      Token(singleQuoted, STRING, 0),
      Token(escaped, STRING, 8),
      Token(continued, STRING, 31),
      Token("", EOF, 45)
    ]));
    Check("'😀'+'\U{2028}'", Success([
      Token("'😀'", STRING, 0),
      Token("+", PLUS, 3),
      Token("'\U{2028}'", STRING, 4),
      Token("", EOF, 7)
    ]));
  }

  method {:test} ChoosesLongestPunctuator() {
    Check("a?.3: b?.c ??= 1 >>>= 2; ...args", Success([
      Token("a", IDENTIFIER, 0),
      Token("?", QUESTION, 1),
      Token(".3", NUMBER, 2),
      Token(":", COLON, 4),
      Token("b", IDENTIFIER, 6),
      Token("?.", QUESTION_DOT, 7),
      Token("c", IDENTIFIER, 9),
      Token("??=", QUESTION_QUESTION_EQ, 11),
      Token("1", NUMBER, 15),
      Token(">>>=", GT_GT_GT_EQ, 17),
      Token("2", NUMBER, 22),
      Token(";", SEMICOLON, 23),
      Token("...", DOT_DOT_DOT, 25),
      Token("args", IDENTIFIER, 28),
      Token("", EOF, 32)
    ]));
  }

  method {:test} ReportsFirstLexicalError() {
    Check("12 @", Failure(LanguageException("Unexpected character '@'", 3)));
    Check("0x", Failure(LanguageException("Expected a digit after numeric base prefix", 2)));
    Check("0b12 @", Failure(LanguageException("Invalid character after number", 3)));
    Check("08", Failure(LanguageException("Invalid digit or separator after leading zero", 1)));
    Check("1__2", Failure(LanguageException("Invalid character after number", 1)));
    Check("1e+", Failure(LanguageException("Expected a digit in number exponent", 3)));
    Check("1foo", Failure(LanguageException("Invalid character after number", 1)));
    Check("'foo\nbar'", Failure(LanguageException("Unterminated string", 4)));
    Check("'foo", Failure(LanguageException("Unterminated string", 4)));
    Check("'\\x4'", Failure(LanguageException("Invalid string escape", 1)));
    Check("'\\u{110000}'", Failure(LanguageException("Invalid string escape", 1)));
    Check("'\\01'", Failure(LanguageException("Invalid string escape", 1)));
    Check("ok /* no end*", Failure(LanguageException("Unterminated block comment", 13)));
  }
}
