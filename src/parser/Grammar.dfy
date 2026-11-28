include "Stmt.dfy"
include "ExpressionGrammar.dfy"

module Grammar {
  import opened Statements
  import opened Expressions
  import opened Options
  import opened ExpressionGrammar
  import opened Tokens
  import opened TokenKinds

  ghost predicate ProgramSyntax(tokens: seq<Token>, statements: seq<Stmt>) {
    |tokens| > 0 && At(tokens, |tokens| - 1, EOF) &&
    ItemsSyntax(tokens, 0, |tokens| - 1, statements, false)
  }

  ghost predicate ItemsSyntax(tokens: seq<Token>, start: nat, end: nat, items: seq<Stmt>, inFunction: bool)
    requires start <= end <= |tokens|
    decreases end - start, 4
  {
    if |items| == 0 then start == end
    else
      (exists last: nat {:trigger ItemSyntax(tokens, last, end, items[|items| - 1], inFunction)}
        | start <= last < end ::
        ItemsSyntax(tokens, start, last, items[..|items| - 1], inFunction) &&
        ItemSyntax(tokens, last, end, items[|items| - 1], inFunction))
  }

  ghost predicate ItemSyntax(tokens: seq<Token>, start: nat, end: nat, item: Stmt, inFunction: bool)
    requires start <= end <= |tokens|
    decreases end - start, 3
  {
    start < end &&
    match item
    case Binding(isConst, name, initializer) =>
      start + 1 < end &&
      At(tokens, start, if isConst then CONST else LET) &&
      At(tokens, start + 1, IDENTIFIER) && tokens[start + 1].name == name &&
      (
        match initializer
        case Missing =>
          !isConst && !At(tokens, start + 2, EQ) && StatementEnd(tokens, start + 2, end)
        case Present(value) =>
          start + 2 < end && At(tokens, start + 2, EQ) &&
          ExpressionStatementSyntax(tokens, start + 3, end, value)
      )
    case Function(name, parameters, body) =>
      start + 2 < end && At(tokens, start, FUNCTION) &&
      At(tokens, start + 1, IDENTIFIER) && tokens[start + 1].name == name &&
      At(tokens, start + 2, LEFT_PAREN) &&
      (exists afterParameters: nat | start + 3 < afterParameters < end ::
        ParametersSyntax(tokens, start + 3, afterParameters, parameters) &&
        BlockSyntax(tokens, afterParameters, end, body, true))
    case _ => StatementSyntax(tokens, start, end, item, inFunction)
  }

  ghost predicate StatementSyntax(tokens: seq<Token>, start: nat, end: nat, statement: Stmt, inFunction: bool)
    requires start <= end <= |tokens|
    decreases end - start, 2
  {
    start < end &&
    match statement
    case Empty => end == start + 1 && At(tokens, start, SEMICOLON)
    case ExprStmt(expression) => ExpressionStatementSyntax(tokens, start, end, expression)
    case Block(items) => BlockSyntax(tokens, start, end, items, inFunction)
    case If(condition, thenBranch, elseBranch) =>
      At(tokens, start, IF) &&
      (
        match elseBranch
        case Missing =>
          ConditionAndBody(tokens, start, end, condition, thenBranch, inFunction) && !At(tokens, end, ELSE)
        case Present(alternative) =>
          (exists elsePos: nat | start < elsePos < end ::
            At(tokens, elsePos, ELSE) &&
            ConditionAndBody(tokens, start, elsePos, condition, thenBranch, inFunction) &&
            StatementSyntax(tokens, elsePos + 1, end, alternative, inFunction))
      )
    case While(condition, body) =>
      At(tokens, start, WHILE) && ConditionAndBody(tokens, start, end, condition, body, inFunction)
    case Return(value) =>
      inFunction && At(tokens, start, RETURN) &&
      (
        match value
        case Missing => StatementEnd(tokens, start + 1, end)
        case Present(expression) =>
          start + 1 < end && !tokens[start + 1].lineBreakBefore &&
          ExpressionStatementSyntax(tokens, start + 1, end, expression)
      )
    case _ => false
  }

  lemma JoinElse(
    tokens: seq<Token>, start: nat, elsePos: nat, end: nat,
    condition: Expr, thenBranch: Stmt, elseBranch: Stmt, inFunction: bool
  )
    requires start < elsePos < end <= |tokens|
    requires At(tokens, start, IF) && At(tokens, elsePos, ELSE)
    requires ConditionAndBody(tokens, start, elsePos, condition, thenBranch, inFunction)
    requires StatementSyntax(tokens, elsePos + 1, end, elseBranch, inFunction)
    ensures StatementSyntax(tokens, start, end, If(condition, thenBranch, Present(elseBranch)), inFunction)
  {
    assert exists split: nat | start < split < end ::
      At(tokens, split, ELSE) &&
      ConditionAndBody(tokens, start, split, condition, thenBranch, inFunction) &&
      StatementSyntax(tokens, split + 1, end, elseBranch, inFunction);
  }

  ghost predicate ConditionAndBody(
    tokens: seq<Token>, start: nat, end: nat, condition: Expr, body: Stmt, inFunction: bool
  )
    requires start <= end <= |tokens|
    decreases end - start, 1
  {
    start + 1 < end && At(tokens, start + 1, LEFT_PAREN) &&
    (exists closing: nat | start + 2 < closing && closing + 1 < end ::
      At(tokens, closing, RIGHT_PAREN) &&
      ExpressionSyntax(tokens, start + 2, closing, condition) &&
      StatementSyntax(tokens, closing + 1, end, body, inFunction))
  }

  lemma JoinConditionAndBody(
    tokens: seq<Token>, start: nat, closing: nat, end: nat, condition: Expr, body: Stmt, inFunction: bool
  )
    requires start + 2 < closing && closing + 1 < end <= |tokens|
    requires At(tokens, start + 1, LEFT_PAREN) && At(tokens, closing, RIGHT_PAREN)
    requires ExpressionSyntax(tokens, start + 2, closing, condition)
    requires StatementSyntax(tokens, closing + 1, end, body, inFunction)
    ensures ConditionAndBody(tokens, start, end, condition, body, inFunction)
  {
    assert exists stop: nat | start + 2 < stop && stop + 1 < end ::
      At(tokens, stop, RIGHT_PAREN) &&
      ExpressionSyntax(tokens, start + 2, stop, condition) &&
      StatementSyntax(tokens, stop + 1, end, body, inFunction);
  }

  ghost predicate BlockSyntax(tokens: seq<Token>, start: nat, end: nat, statements: seq<Stmt>, inFunction: bool)
    requires start <= end <= |tokens|
    decreases end - start, 1
  {
    start + 1 < end && At(tokens, start, LEFT_BRACE) && At(tokens, end - 1, RIGHT_BRACE) &&
    ItemsSyntax(tokens, start + 1, end - 1, statements, inFunction)
  }

  ghost predicate ExpressionStatementSyntax(tokens: seq<Token>, start: nat, end: nat, expression: Expr)
    requires start <= end <= |tokens|
  {
    (exists afterValue: nat | start < afterValue <= end ::
      ExpressionSyntax(tokens, start, afterValue, expression) && StatementEnd(tokens, afterValue, end))
  }

  ghost predicate StatementEnd(tokens: seq<Token>, pos: nat, end: nat) {
    pos < |tokens| &&
    (if At(tokens, pos, SEMICOLON) then end == pos + 1
     else end == pos && (tokens[pos].kind in {RIGHT_BRACE, EOF} || tokens[pos].lineBreakBefore))
  }

  ghost predicate ParametersSyntax(tokens: seq<Token>, start: nat, end: nat, parameters: seq<string>)
    requires start <= end <= |tokens|
  {
    start < end && At(tokens, end - 1, RIGHT_PAREN) &&
    (ParameterSequence(tokens, start, end - 1, parameters) ||
      (|parameters| > 0 && start + 1 < end && At(tokens, end - 2, COMMA) &&
        ParameterSequence(tokens, start, end - 2, parameters)))
  }

  ghost predicate ParameterSequence(tokens: seq<Token>, start: nat, end: nat, parameters: seq<string>)
    requires start <= end <= |tokens|
  {
    if |parameters| == 0 then start == end
    else
      end == start + 2 * |parameters| - 1 &&
      (forall i: nat | i < |parameters| ::
        At(tokens, start + 2 * i, IDENTIFIER) &&
        tokens[start + 2 * i].name == parameters[i] &&
        (i + 1 == |parameters| || At(tokens, start + 2 * i + 1, COMMA)))
  }

  lemma AppendParameter(tokens: seq<Token>, start: nat, pos: nat, parameters: seq<string>)
    requires start <= pos < |tokens| && At(tokens, pos, IDENTIFIER)
    requires if |parameters| == 0 then start == pos else
      start + 1 < pos && At(tokens, pos - 1, COMMA) && ParameterSequence(tokens, start, pos - 1, parameters)
    ensures ParameterSequence(tokens, start, pos + 1, parameters + [tokens[pos].name])
  {
    var names := parameters + [tokens[pos].name];
    forall i: nat | i < |names|
      ensures At(tokens, start + 2 * i, IDENTIFIER) &&
        tokens[start + 2 * i].name == names[i] &&
        (i + 1 == |names| || At(tokens, start + 2 * i + 1, COMMA))
    {
      if i < |parameters| {
        assert names[i] == parameters[i];
        assert At(tokens, start + 2 * i, IDENTIFIER);
      } else {
        assert names[i] == tokens[pos].name;
      }
    }
  }

  lemma AppendItem(
    tokens: seq<Token>, start: nat, pos: nat, end: nat,
    items: seq<Stmt>, item: Stmt, inFunction: bool
  )
    requires start <= pos < end <= |tokens|
    requires ItemsSyntax(tokens, start, pos, items, inFunction)
    requires ItemSyntax(tokens, pos, end, item, inFunction)
    ensures ItemsSyntax(tokens, start, end, items + [item], inFunction)
  {
    var extended := items + [item];
    assert extended[..|extended| - 1] == items;
    assert extended[|extended| - 1] == item;
    assert exists last: nat {:trigger ItemSyntax(tokens, last, end, extended[|extended| - 1], inFunction)}
      | start <= last < end ::
      ItemsSyntax(tokens, start, last, extended[..|extended| - 1], inFunction) &&
      ItemSyntax(tokens, last, end, extended[|extended| - 1], inFunction);
  }
}
