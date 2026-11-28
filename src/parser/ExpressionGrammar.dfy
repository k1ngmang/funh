include "Expr.dfy"

module ExpressionGrammar {
  import opened Expressions
  import opened Tokens
  import opened TokenKinds

  // From lowest to highest precedence.
  const binaryOperators: seq<set<TokenType>> := [
    {PIPE_PIPE},
    {AMP_AMP},
    {EQ_EQ, BANG_EQ, EQ_EQ_EQ, BANG_EQ_EQ},
    {LT, LTE, GT, GTE},
    {PLUS, MINUS},
    {STAR, SLASH, PERCENT}
  ]

  const literalKinds := {NUMBER, STRING, TRUE, FALSE, NULL}
  const unaryOperators := {BANG, PLUS, MINUS}

  ghost predicate At(tokens: seq<Token>, pos: nat, kind: TokenType) {
    pos < |tokens| && tokens[pos].kind == kind
  }

  ghost predicate BinaryBoundary(tokens: seq<Token>, pos: nat, level: nat)
    requires pos <= |tokens|
  {
    !At(tokens, pos, LEFT_PAREN) &&
    (pos == |tokens| ||
      (forall i: nat | level <= i < |binaryOperators| :: tokens[pos].kind !in binaryOperators[i]))
  }

  // An expression must consume any continuation before ASI can end its statement.
  ghost predicate ExpressionBoundary(tokens: seq<Token>, pos: nat)
    requires pos <= |tokens|
  {
    BinaryBoundary(tokens, pos, 0) && !At(tokens, pos, QUESTION) && !At(tokens, pos, EQ)
  }

  // Each rule relates an AST to a half-open token range.
  ghost predicate ExpressionSyntax(tokens: seq<Token>, start: nat, end: nat, expression: Expr)
    requires start <= end <= |tokens|
    decreases end - start, |binaryOperators| + 5
  {
    ExpressionBoundary(tokens, end) &&
    (ConditionalSyntax(tokens, start, end, expression) ||
      (expression.Assignment? &&
        (exists eq: nat | start < eq < end ::
          At(tokens, eq, EQ) &&
          ConditionalSyntax(tokens, start, eq, Identifier(expression.target)) &&
          ExpressionSyntax(tokens, eq + 1, end, expression.value))))
  }

  ghost predicate ConditionalSyntax(tokens: seq<Token>, start: nat, end: nat, expression: Expr)
    requires start <= end <= |tokens|
    decreases end - start, |binaryOperators| + 4
  {
    BinarySyntax(tokens, start, end, 0, expression) ||
    (expression.Conditional? &&
      (exists question: nat, colon: nat | start < question < colon < end ::
        At(tokens, question, QUESTION) && At(tokens, colon, COLON) &&
        BinarySyntax(tokens, start, question, 0, expression.condition) &&
        ExpressionSyntax(tokens, question + 1, colon, expression.whenTrue) &&
        ExpressionSyntax(tokens, colon + 1, end, expression.whenFalse)))
  }

  lemma JoinConditional(
    tokens: seq<Token>, start: nat, question: nat, colon: nat, end: nat,
    condition: Expr, whenTrue: Expr, whenFalse: Expr
  )
    requires start < question < colon < end <= |tokens|
    requires At(tokens, question, QUESTION) && At(tokens, colon, COLON)
    requires BinarySyntax(tokens, start, question, 0, condition)
    requires ExpressionSyntax(tokens, question + 1, colon, whenTrue)
    requires ExpressionSyntax(tokens, colon + 1, end, whenFalse)
    ensures ConditionalSyntax(tokens, start, end, Conditional(condition, whenTrue, whenFalse))
  {
    assert exists q: nat, c: nat | start < q < c < end ::
      At(tokens, q, QUESTION) && At(tokens, c, COLON) &&
      BinarySyntax(tokens, start, q, 0, condition) &&
      ExpressionSyntax(tokens, q + 1, c, whenTrue) &&
      ExpressionSyntax(tokens, c + 1, end, whenFalse);
  }

  ghost predicate BinarySyntax(tokens: seq<Token>, start: nat, end: nat, level: nat, expression: Expr)
    requires start <= end <= |tokens| && level <= |binaryOperators|
    decreases end - start, |binaryOperators| - level + 3
  {
    if level == |binaryOperators| then UnarySyntax(tokens, start, end, expression)
    else
      BinarySyntax(tokens, start, end, level + 1, expression) ||
      (expression.Binary? && expression.op in binaryOperators[level] &&
        (exists op: nat | start < op < end ::
          At(tokens, op, expression.op) &&
          BinarySyntax(tokens, start, op, level, expression.left) &&
          BinarySyntax(tokens, op + 1, end, level + 1, expression.right)))
  }

  lemma JoinBinary(
    tokens: seq<Token>, start: nat, split: nat, end: nat, level: nat, op: TokenType, left: Expr, right: Expr
  )
    requires start < split < end <= |tokens| && level < |binaryOperators|
    requires At(tokens, split, op) && op in binaryOperators[level]
    requires BinarySyntax(tokens, start, split, level, left)
    requires BinarySyntax(tokens, split + 1, end, level + 1, right)
    ensures BinarySyntax(tokens, start, end, level, Binary(op, left, right))
  {
    assert exists operator: nat | start < operator < end ::
      At(tokens, operator, op) &&
      BinarySyntax(tokens, start, operator, level, left) &&
      BinarySyntax(tokens, operator + 1, end, level + 1, right);
  }

  ghost predicate UnarySyntax(tokens: seq<Token>, start: nat, end: nat, expression: Expr)
    requires start <= end <= |tokens|
    decreases end - start, 2
  {
    CallSyntax(tokens, start, end, expression) ||
    (expression.Unary? && start < end && expression.op in unaryOperators &&
      At(tokens, start, expression.op) && UnarySyntax(tokens, start + 1, end, expression.operand))
  }

  ghost predicate CallSyntax(tokens: seq<Token>, start: nat, end: nat, expression: Expr)
    requires start <= end <= |tokens|
    decreases end - start, 1
  {
    PrimarySyntax(tokens, start, end, expression) ||
    (expression.Call? &&
      (exists opening: nat | start < opening < end ::
        At(tokens, opening, LEFT_PAREN) &&
        CallSyntax(tokens, start, opening, expression.callee) &&
        ArgumentsSyntax(tokens, opening + 1, end, expression.arguments)))
  }

  lemma JoinCall(tokens: seq<Token>, start: nat, opening: nat, end: nat, callee: Expr, arguments: seq<Expr>)
    requires start < opening < end <= |tokens|
    requires At(tokens, opening, LEFT_PAREN)
    requires CallSyntax(tokens, start, opening, callee)
    requires ArgumentsSyntax(tokens, opening + 1, end, arguments)
    ensures CallSyntax(tokens, start, end, Call(callee, arguments))
  {
    assert exists paren: nat | start < paren < end ::
      At(tokens, paren, LEFT_PAREN) &&
      CallSyntax(tokens, start, paren, callee) &&
      ArgumentsSyntax(tokens, paren + 1, end, arguments);
  }

  ghost predicate PrimarySyntax(tokens: seq<Token>, start: nat, end: nat, expression: Expr)
    requires start <= end <= |tokens|
    decreases end - start, 0
  {
    start < end &&
    (if end == start + 1 then
      (tokens[start].kind in literalKinds && expression == Literal(tokens[start])) ||
      (tokens[start].kind == IDENTIFIER && expression == Identifier(tokens[start].name))
    else
      At(tokens, start, LEFT_PAREN) && At(tokens, end - 1, RIGHT_PAREN) &&
      ExpressionSyntax(tokens, start + 1, end - 1, expression))
  }

  ghost predicate ArgumentsSyntax(tokens: seq<Token>, start: nat, end: nat, arguments: seq<Expr>)
    requires start <= end <= |tokens|
    decreases end - start
  {
    start < end && At(tokens, end - 1, RIGHT_PAREN) &&
    (ArgumentSequence(tokens, start, end - 1, arguments) ||
      (|arguments| > 0 && start + 1 < end && At(tokens, end - 2, COMMA) &&
        ArgumentSequence(tokens, start, end - 2, arguments)))
  }

  ghost predicate ArgumentSequence(tokens: seq<Token>, start: nat, end: nat, arguments: seq<Expr>)
    requires start <= end <= |tokens|
    decreases end - start, |binaryOperators| + 6
  {
    if |arguments| == 0 then start == end
    else if |arguments| == 1 then ExpressionSyntax(tokens, start, end, arguments[0])
    else
      (exists comma: nat | start < comma < end ::
        At(tokens, comma, COMMA) &&
        ArgumentSequence(tokens, start, comma, arguments[..|arguments| - 1]) &&
        ExpressionSyntax(tokens, comma + 1, end, arguments[|arguments| - 1]))
  }

  lemma AppendArgument(
    tokens: seq<Token>, start: nat, pos: nat, end: nat, arguments: seq<Expr>, argument: Expr
  )
    requires start <= pos < end <= |tokens|
    requires if |arguments| == 0 then start == pos else
      start + 1 < pos && At(tokens, pos - 1, COMMA) && ArgumentSequence(tokens, start, pos - 1, arguments)
    requires ExpressionSyntax(tokens, pos, end, argument)
    ensures ArgumentSequence(tokens, start, end, arguments + [argument])
  {
    if |arguments| > 0 {
      var extended := arguments + [argument];
      assert extended[..|extended| - 1] == arguments;
      assert extended[|extended| - 1] == argument;
      assert exists comma: nat | start < comma < end ::
        At(tokens, comma, COMMA) &&
        ArgumentSequence(tokens, start, comma, extended[..|extended| - 1]) &&
        ExpressionSyntax(tokens, comma + 1, end, extended[|extended| - 1]);
    }
  }
}
