include "../../src/lexer/Lexer.dfy"
include "../../src/parser/Parser.dfy"

module ParserTests {
  import Lex = Lexer
  import opened Tokenization
  import opened Parser
  import opened ParseResults
  import opened Expressions
  import opened Statements
  import opened Options
  import opened TokenKinds
  import opened Tokens
  import opened LanguageErrors

  method ParseCode(source: string) returns (result: ParseResult) {
    var lexer := new Lex.Lexer(source);
    var lexed := lexer.tokenize();
    match lexed {
      case Success(tokens) => result := Parse(tokens);
      case Failure(error) => result := SyntaxError(error);
    }
  }

  method {:test} RespectsPrecedenceAndAssociativity() {
    var result := ParseCode("a = b = c + d * e - f; a ? b : c ? d : e;");
    var a := Identifier("a");
    var b := Identifier("b");
    var c := Identifier("c");
    var d := Identifier("d");
    var e := Identifier("e");
    var f := Identifier("f");
    expect result == Program([
      ExprStmt(Assignment("a", Assignment("b", Binary(MINUS, Binary(PLUS, c, Binary(STAR, d, e)), f)))),
      ExprStmt(Conditional(a, b, Conditional(c, d, e)))
    ]);
  }

  method {:test} ParsesFunctionsAndWhile() {
    var result := ParseCode("function track(x,) { while (x) { x = step(x,); } return x; }");
    var x := Identifier("x");
    expect result == Program([
      Function("track", ["x"], [
        While(x, Block([ExprStmt(Assignment("x", Call(Identifier("step"), [x])))])),
        Return(Present(x))
      ])
    ]);
  }

  method {:test} BindsElseToNearestIf() {
    var result := ParseCode("if (a) if (b) x(); else y();");
    var inner := If(
      Identifier("b"),
      ExprStmt(Call(Identifier("x"), [])),
      Present(ExprStmt(Call(Identifier("y"), [])))
    );
    expect result == Program([If(Identifier("a"), inner, Missing)]);
  }

  method {:test} HandlesLineBreaksLikeJavaScript() {
    var result := ParseCode("function f() { return/*\n*/x }\nf\n(x)\nlet next");
    var x := Identifier("x");
    expect result == Program([
      Function("f", [], [Return(Missing), ExprStmt(x)]),
      ExprStmt(Call(Identifier("f"), [x])),
      Binding(false, "next", Missing)
    ]);
  }

  method {:test} RequiresTheFinalEof() {
    var emptyScript := ParseCode("// no statements");
    expect emptyScript == Program([]);
    var missingEof := Parse([]);
    expect missingEof == SyntaxError(LanguageException("Expected end-of-file token", 0));
    var earlyEof := Parse([Token("", EOF, 0), Token("x", IDENTIFIER, 1), Token("", EOF, 2)]);
    expect earlyEof == SyntaxError(LanguageException("Unexpected token after end of file", 1));
  }

  method {:test} RejectsInvalidSyntaxAtTheOffendingToken() {
    var missingInitializer := ParseCode("const x;");
    expect missingInitializer == SyntaxError(LanguageException("Expected initializer for const", 7));
    var missingComma := ParseCode("f(a b);");
    expect missingComma == SyntaxError(LanguageException("Expected ',' or ')'", 4));
    var unclosedBlock := ParseCode("function f() {");
    expect unclosedBlock == SyntaxError(LanguageException("Expected '}'", 14));
    var topLevelReturn := ParseCode("return x;");
    expect topLevelReturn == SyntaxError(LanguageException("Return is only allowed inside a function", 0));
    var badTarget := ParseCode("(a+b) = 1;");
    expect badTarget == SyntaxError(LanguageException("Expected identifier on left of '='", 6));
    var callTarget := ParseCode("f() = x");
    expect callTarget == SyntaxError(LanguageException("Expected identifier on left of '='", 4));
    var trailingExpression := ParseCode("a b");
    expect trailingExpression == SyntaxError(LanguageException("Expected ';'", 2));
  }
}
