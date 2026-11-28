include "ExpressionGrammar.dfy"
include "TokenStream.dfy"

module ExpressionParser {
  import opened Expressions
  import opened ExpressionGrammar
  import opened TokenStream
  import opened Tokens
  import opened TokenKinds
  import opened ParseSteps
  import opened LanguageErrors

  method ParseExpression(tokens: seq<Token>, pos: nat) returns (result: Step<Expr>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> ExpressionSyntax(tokens, pos, result.next, result.value)
    decreases |tokens| - pos, |binaryOperators| + 5
  {
    var expression :- ParseConditional(tokens, pos);
    var (left, next) := expression;
    if tokens[next].kind != EQ {
      return Parsed(left, next);
    }
    if !left.Identifier? {
      return Rejected(LanguageException("Expected identifier on left of '='", tokens[next].offset));
    }
    var assignment :- ParseExpression(tokens, next + 1);
    var (right, afterRight) := assignment;
    return Parsed(Assignment(left.name, right), afterRight);
  }

  method ParseConditional(tokens: seq<Token>, pos: nat) returns (result: Step<Expr>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> ConditionalSyntax(tokens, pos, result.next, result.value)
    ensures result.Parsed? ==> BinaryBoundary(tokens, result.next, 0) && !At(tokens, result.next, QUESTION)
    decreases |tokens| - pos, |binaryOperators| + 4
  {
    var expression :- ParseBinary(tokens, pos, 0);
    var (condition, next) := expression;
    if tokens[next].kind != QUESTION {
      return Parsed(condition, next);
    }
    var consequent :- ParseExpression(tokens, next + 1);
    var (whenTrue, afterTrue) := consequent;
    var colon :- Take(tokens, afterTrue, COLON, "Expected ':' in conditional");
    var (_, alternativeStart) := colon;
    var alternative :- ParseExpression(tokens, alternativeStart);
    var (whenFalse, afterFalse) := alternative;
    JoinConditional(tokens, pos, next, afterTrue, afterFalse, condition, whenTrue, whenFalse);
    return Parsed(Conditional(condition, whenTrue, whenFalse), afterFalse);
  }

  method ParseBinary(tokens: seq<Token>, pos: nat, level: nat) returns (result: Step<Expr>)
    requires HasEof(tokens) && pos < |tokens| && level <= |binaryOperators|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> BinarySyntax(tokens, pos, result.next, level, result.value)
    ensures result.Parsed? ==> BinaryBoundary(tokens, result.next, level)
    decreases |tokens| - pos, |binaryOperators| - level + 3
  {
    if level == |binaryOperators| {
      result := ParseUnary(tokens, pos);
      return;
    }
    var first :- ParseBinary(tokens, pos, level + 1);
    var (left, next) := first;
    assert BinarySyntax(tokens, pos, next, level, left);
    while tokens[next].kind in binaryOperators[level]
      invariant pos < next < |tokens|
      invariant BinarySyntax(tokens, pos, next, level, left)
      invariant BinaryBoundary(tokens, next, level + 1)
      decreases |tokens| - next
    {
      var op := tokens[next].kind;
      var operand :- ParseBinary(tokens, next + 1, level + 1);
      var (right, afterRight) := operand;
      JoinBinary(tokens, pos, next, afterRight, level, op, left, right);
      left := Binary(op, left, right);
      next := afterRight;
    }
    return Parsed(left, next);
  }

  method ParseUnary(tokens: seq<Token>, pos: nat) returns (result: Step<Expr>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> UnarySyntax(tokens, pos, result.next, result.value)
    ensures result.Parsed? ==> !At(tokens, result.next, LEFT_PAREN)
    decreases |tokens| - pos, 2
  {
    var op := tokens[pos].kind;
    if op in unaryOperators {
      var expression :- ParseUnary(tokens, pos + 1);
      var (operand, next) := expression;
      return Parsed(Unary(op, operand), next);
    }
    result := ParseCall(tokens, pos);
  }

  method ParseCall(tokens: seq<Token>, pos: nat) returns (result: Step<Expr>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> CallSyntax(tokens, pos, result.next, result.value)
    ensures result.Parsed? ==> !At(tokens, result.next, LEFT_PAREN)
    decreases |tokens| - pos, 1
  {
    var primary :- ParsePrimary(tokens, pos);
    var (callee, next) := primary;
    assert CallSyntax(tokens, pos, next, callee);
    while tokens[next].kind == LEFT_PAREN
      invariant pos < next < |tokens|
      invariant CallSyntax(tokens, pos, next, callee)
      decreases |tokens| - next
    {
      var parsed :- ParseArguments(tokens, next + 1);
      var (arguments, afterCall) := parsed;
      JoinCall(tokens, pos, next, afterCall, callee, arguments);
      callee := Call(callee, arguments);
      next := afterCall;
    }
    return Parsed(callee, next);
  }

  method ParseArguments(tokens: seq<Token>, start: nat) returns (result: Step<seq<Expr>>)
    requires HasEof(tokens) && start < |tokens|
    ensures result.Parsed? ==> start < result.next < |tokens|
    ensures result.Parsed? ==> ArgumentsSyntax(tokens, start, result.next, result.value)
    decreases |tokens| - start, |binaryOperators| + 6
  {
    var pos := start;
    var arguments: seq<Expr> := [];
    while tokens[pos].kind != RIGHT_PAREN
      invariant start <= pos < |tokens|
      invariant if |arguments| == 0 then start == pos else
        start + 1 < pos && At(tokens, pos - 1, COMMA) && ArgumentSequence(tokens, start, pos - 1, arguments)
      decreases |tokens| - pos
    {
      var expression :- ParseExpression(tokens, pos);
      var (argument, next) := expression;
      AppendArgument(tokens, start, pos, next, arguments, argument);
      arguments := arguments + [argument];
      pos := next;
      if tokens[pos].kind == RIGHT_PAREN {
        break;
      }
      var comma :- Take(tokens, pos, COMMA, "Expected ',' or ')'");
      var (_, afterComma) := comma;
      pos := afterComma;
    }
    return Parsed(arguments, pos + 1);
  }

  method ParsePrimary(tokens: seq<Token>, pos: nat) returns (result: Step<Expr>)
    requires HasEof(tokens) && pos < |tokens|
    ensures result.Parsed? ==> pos < result.next < |tokens|
    ensures result.Parsed? ==> PrimarySyntax(tokens, pos, result.next, result.value)
    decreases |tokens| - pos, 0
  {
    var token := tokens[pos];
    if token.kind in literalKinds {
      return Parsed(Literal(token), pos + 1);
    }
    if token.kind == IDENTIFIER {
      return Parsed(Identifier(token.name), pos + 1);
    }
    if token.kind == LEFT_PAREN {
      var expression :- ParseExpression(tokens, pos + 1);
      var (value, next) := expression;
      var closing :- Take(tokens, next, RIGHT_PAREN, "Expected ')'");
      var (_, afterClosing) := closing;
      return Parsed(value, afterClosing);
    }
    return Rejected(LanguageException("Expected expression", token.offset));
  }
}
