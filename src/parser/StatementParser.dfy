include "Grammar.dfy"
include "ExpressionParser.dfy"

module StatementParser {
  import opened Statements
  import opened Options
  import opened Grammar
  import opened ExpressionGrammar
  import opened ExpressionParser
  import opened TokenStream
  import opened Tokens
  import opened TokenKinds
  import opened ParseSteps
  import opened LanguageErrors

  function EndStatement(tokens: seq<Token>, pos: nat, statement: Stmt): (result: Step<Stmt>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> result.value == statement && pos <= result.next < |tokens|
    ensures result.Parsed? ==> StatementEnd(tokens, pos, result.next)
  {
    var token := tokens[pos];
    if token.kind == SEMICOLON then Parsed(statement, pos + 1)
    else if token.kind in {RIGHT_BRACE, EOF} || token.lineBreakBefore then Parsed(statement, pos)
    else Rejected(LanguageException("Expected ';'", token.offset))
  }

  // The second decreases component orders rules that can call each other at the same position.
  method ParseItems(tokens: seq<Token>, start: nat, closing: TokenType, inFunction: bool)
    returns (result: Step<seq<Stmt>>)
    requires HasEof(tokens) && start < |tokens|
    requires closing in {EOF, RIGHT_BRACE}
    ensures result.Parsed? ==> start <= result.next < |tokens| && tokens[result.next].kind == closing
    ensures result.Parsed? ==> ItemsSyntax(tokens, start, result.next, result.value, inFunction)
    decreases |tokens| - start, 3
  {
    var pos := start;
    var statements: seq<Stmt> := [];
    while tokens[pos].kind != closing
      invariant start <= pos < |tokens|
      invariant ItemsSyntax(tokens, start, pos, statements, inFunction)
      decreases |tokens| - pos
    {
      if tokens[pos].kind == EOF {
        return Rejected(LanguageException("Expected '}'", tokens[pos].offset));
      }
      var item :- ParseItem(tokens, pos, inFunction);
      var (statement, next) := item;
      AppendItem(tokens, start, pos, next, statements, statement, inFunction);
      statements := statements + [statement];
      pos := next;
    }
    return Parsed(statements, pos);
  }

  method ParseItem(tokens: seq<Token>, pos: nat, inFunction: bool) returns (result: Step<Stmt>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> ItemSyntax(tokens, pos, result.next, result.value, inFunction)
    decreases |tokens| - pos, 2
  {
    var kind := tokens[pos].kind;
    if kind == LET || kind == CONST {
      var name :- Take(tokens, pos + 1, IDENTIFIER, "Expected binding name");
      var (identifier, afterName) := name;
      if tokens[afterName].kind == EQ {
        var initializer :- ParseExpression(tokens, afterName + 1);
        var (value, next) := initializer;
        return EndStatement(tokens, next, Binding(kind == CONST, identifier.name, Present(value)));
      }
      if kind == CONST {
        return Rejected(LanguageException("Expected initializer for const", tokens[afterName].offset));
      }
      return EndStatement(tokens, afterName, Binding(false, identifier.name, Missing));
    }
    if kind == FUNCTION {
      result := ParseFunction(tokens, pos);
      return;
    }
    result := ParseStatement(tokens, pos, inFunction);
  }

  method ParseStatement(tokens: seq<Token>, pos: nat, inFunction: bool) returns (result: Step<Stmt>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> StatementSyntax(tokens, pos, result.next, result.value, inFunction)
    decreases |tokens| - pos, 1
  {
    var kind := tokens[pos].kind;
    if kind == SEMICOLON {
      return Parsed(Empty, pos + 1);
    }
    if kind == LEFT_BRACE {
      var block :- ParseBlock(tokens, pos, inFunction);
      var (statements, next) := block;
      return Parsed(Block(statements), next);
    }
    if kind == IF || kind == WHILE {
      var opening :- Take(tokens, pos + 1, LEFT_PAREN, "Expected '('");
      var (_, conditionStart) := opening;
      var condition :- ParseExpression(tokens, conditionStart);
      var (test, afterCondition) := condition;
      var closing :- Take(tokens, afterCondition, RIGHT_PAREN, "Expected ')'");
      var (_, bodyStart) := closing;
      var body :- ParseStatement(tokens, bodyStart, inFunction);
      var (branch, next) := body;
      JoinConditionAndBody(tokens, pos, afterCondition, next, test, branch, inFunction);
      if kind == WHILE {
        return Parsed(While(test, branch), next);
      }
      if tokens[next].kind == ELSE {
        var alternative :- ParseStatement(tokens, next + 1, inFunction);
        var (elseBranch, afterElse) := alternative;
        JoinElse(tokens, pos, next, afterElse, test, branch, elseBranch, inFunction);
        return Parsed(If(test, branch, Present(elseBranch)), afterElse);
      }
      return Parsed(If(test, branch, Missing), next);
    }
    if kind == RETURN {
      if !inFunction {
        return Rejected(LanguageException("Return is only allowed inside a function", tokens[pos].offset));
      }
      var next := pos + 1;
      if tokens[next].kind in {SEMICOLON, RIGHT_BRACE, EOF} || tokens[next].lineBreakBefore {
        return EndStatement(tokens, next, Return(Missing));
      }
      var returned :- ParseExpression(tokens, next);
      var (value, afterValue) := returned;
      return EndStatement(tokens, afterValue, Return(Present(value)));
    }

    var expression :- ParseExpression(tokens, pos);
    var (value, next) := expression;
    return EndStatement(tokens, next, ExprStmt(value));
  }

  method ParseBlock(tokens: seq<Token>, pos: nat, inFunction: bool) returns (result: Step<seq<Stmt>>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> BlockSyntax(tokens, pos, result.next, result.value, inFunction)
    decreases |tokens| - pos, 0
  {
    var opening :- Take(tokens, pos, LEFT_BRACE, "Expected '{'");
    var (_, start) := opening;
    var items :- ParseItems(tokens, start, RIGHT_BRACE, inFunction);
    var (statements, closing) := items;
    return Parsed(statements, closing + 1);
  }

  method ParseFunction(tokens: seq<Token>, pos: nat) returns (result: Step<Stmt>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    requires tokens[pos].kind == FUNCTION
    ensures result.Parsed? ==> result.value.Function? && ItemSyntax(tokens, pos, result.next, result.value, false)
    decreases |tokens| - pos, 0
  {
    var name :- Take(tokens, pos + 1, IDENTIFIER, "Expected function name");
    var (identifier, afterName) := name;
    var opening :- Take(tokens, afterName, LEFT_PAREN, "Expected '('");
    var (_, start) := opening;

    var cursor := start;
    var parameters: seq<string> := [];
    while tokens[cursor].kind != RIGHT_PAREN
      invariant start <= cursor < |tokens|
      invariant if |parameters| == 0 then start == cursor else
        start + 1 < cursor && At(tokens, cursor - 1, COMMA) &&
        ParameterSequence(tokens, start, cursor - 1, parameters)
      decreases |tokens| - cursor
    {
      var parameter :- Take(tokens, cursor, IDENTIFIER, "Expected parameter name");
      var (parameterToken, next) := parameter;
      AppendParameter(tokens, start, cursor, parameters);
      parameters := parameters + [parameterToken.name];
      cursor := next;
      if tokens[cursor].kind == RIGHT_PAREN {
        break;
      }
      var comma :- Take(tokens, cursor, COMMA, "Expected ',' or ')'");
      var (_, afterComma) := comma;
      cursor := afterComma;
    }

    assert ParametersSyntax(tokens, start, cursor + 1, parameters);
    var body :- ParseBlock(tokens, cursor + 1, true);
    var (statements, afterBody) := body;
    return Parsed(Function(identifier.name, parameters, statements), afterBody);
  }
}
