include "Frame.dfy"
include "Flow.dfy"
include "Operators.dfy"

module Evaluation {
  import opened Expressions
  import opened Statements
  import opened Values
  import opened Outcomes
  import opened TokenKinds
  import opened BindingCells
  import opened Frames
  import opened ControlFlow
  import opened Literals
  import opened Conversions
  import opened Operators

  // Pattern matching provides the AST dispatch; only the visitor executes nodes.
  class EvaluationVisitor {
    var frames: seq<Frame>
    var remaining: nat

    constructor(budget: nat)
      ensures |frames| == 1 && remaining == budget
    {
      frames := [Frame(0, map[])];
      remaining := budget;
    }

    method Put(scope: nat, name: string, binding: BindingCell)
      requires scope < |frames|
      modifies this
      ensures frames == old(frames)[scope := old(frames[scope]).(bindings := old(frames[scope].bindings)[name := binding])]
      ensures remaining == old(remaining)
    {
      frames := frames[scope := frames[scope].(bindings := frames[scope].bindings[name := binding])];
    }

    method VisitStatements(statements: seq<Stmt>, scope: nat) returns (result: Outcome<Flow>)
      requires scope < |frames|
      modifies this
      ensures |frames| >= old(|frames|) && remaining <= old(remaining)
      decreases remaining, 1
    {
      // Install lexical bindings before visiting the first statement.
      for i := 0 to |statements|
        invariant |frames| == old(|frames|) && remaining <= old(remaining)
      {
        var statement := statements[i];
        if statement.Binding? || statement.Function? {
          var name := statement.name;
          if name in frames[scope].bindings {
            return Error("Duplicate binding: " + name);
          }
          if statement.Function? {
            Put(scope, name, Cell(Closure(scope, name, statement.parameters, statement.body), true, false));
          } else {
            Put(scope, name, Cell(Undefined, false, statement.isConst));
          }
        }
      }
      for i := 0 to |statements|
        invariant |frames| >= old(|frames|) && remaining <= old(remaining)
      {
        var flow :- VisitStatement(statements[i], scope);
        if flow.Returned? {
          return Ok(flow);
        }
      }
      return Ok(Continue);
    }

    method VisitExpression(expression: Expr, scope: nat) returns (result: Outcome<Value>)
      requires scope < |frames|
      modifies this
      ensures |frames| >= old(|frames|) && remaining <= old(remaining)
      ensures old(remaining) > 0 ==> remaining < old(remaining)
      decreases remaining, 0
    {
      if remaining == 0 {
        return Error("Execution budget exhausted");
      }
      remaining := remaining - 1;

      match expression {
        case Literal(token) =>
          return LiteralValue(token.kind, token.name);
        case Identifier(name) =>
          var owner := Find(frames, scope, name);
          if owner.Missing? {
            if name == "undefined" { return Ok(Undefined); }
            if name == "NaN" { return Ok(NaN); }
            if name == "Infinity" { return Ok(Infinity(false)); }
            return Error("Unknown binding: " + name);
          }
          var binding := frames[owner.value].bindings[name];
          if !binding.initialized {
            return Error("Binding used before initialization: " + name);
          }
          return Ok(binding.value);
        case Unary(op, operand) =>
          var value :- VisitExpression(operand, scope);
          if op == BANG {
            return Ok(Bool(!Truthy(value)));
          }
          var number := ToNumber(value);
          return Ok(if op == MINUS then Negate(number) else number);
        case Binary(op, left, right) =>
          var leftValue :- VisitExpression(left, scope);
          if (op == AMP_AMP && !Truthy(leftValue)) || (op == PIPE_PIPE && Truthy(leftValue)) {
            return Ok(leftValue);
          }
          var rightValue :- VisitExpression(right, scope);
          return Ok(if op in {AMP_AMP, PIPE_PIPE} then rightValue else BinaryValue(op, leftValue, rightValue));
        case Conditional(condition, whenTrue, whenFalse) =>
          var value :- VisitExpression(condition, scope);
          result := VisitExpression(if Truthy(value) then whenTrue else whenFalse, scope);
        case Assignment(target, expression) =>
          var value :- VisitExpression(expression, scope);
          var owner := Find(frames, scope, target);
          if owner.Missing? {
            return Error("Unknown binding: " + target);
          }
          var binding := frames[owner.value].bindings[target];
          if !binding.initialized {
            return Error("Binding used before initialization: " + target);
          }
          if binding.readOnly {
            return Error("Cannot assign to const: " + target);
          }
          Put(owner.value, target, binding.(value := value));
          return Ok(value);
        case Call(callee, arguments) =>
          var functionValue :- VisitExpression(callee, scope);
          var values: seq<Value> := [];
          for i := 0 to |arguments|
            invariant |frames| >= old(|frames|) && remaining < old(remaining)
          {
            var argument :- VisitExpression(arguments[i], scope);
            values := values + [argument];
          }
          if !functionValue.Closure? || functionValue.scope >= |frames| {
            return Error("Value is not callable");
          }
          var bindings: map<string, BindingCell> := map[];
          for i := 0 to |functionValue.parameters| {
            var value := if i < |values| then values[i] else Undefined;
            bindings := bindings[functionValue.parameters[i] := Cell(value, true, false)];
          }
          var local := |frames|;
          frames := frames + [Frame(functionValue.scope, bindings)];
          var flow :- VisitStatements(functionValue.body, local);
          return Ok(if flow.Returned? then flow.value else Undefined);
      }
    }

    method VisitStatement(statement: Stmt, scope: nat) returns (result: Outcome<Flow>)
      requires scope < |frames|
      modifies this
      ensures |frames| >= old(|frames|) && remaining <= old(remaining)
      ensures old(remaining) > 0 ==> remaining < old(remaining)
      decreases remaining, 0
    {
      if remaining == 0 {
        return Error("Execution budget exhausted");
      }
      remaining := remaining - 1;

      match statement {
        case Empty => return Ok(Continue);
        case Function(_, _, _) => return Ok(Continue);
        case ExprStmt(expression) =>
          var _ :- VisitExpression(expression, scope);
          return Ok(Continue);
        case Binding(readOnly, name, initializer) =>
          var value := Undefined;
          if initializer.Present? {
            value :- VisitExpression(initializer.value, scope);
          }
          Put(scope, name, Cell(value, true, readOnly));
          return Ok(Continue);
        case Block(statements) =>
          var local := |frames|;
          frames := frames + [Frame(scope, map[])];
          result := VisitStatements(statements, local);
        case If(condition, thenBranch, elseBranch) =>
          var value :- VisitExpression(condition, scope);
          if Truthy(value) {
            result := VisitStatement(thenBranch, scope);
          } else if elseBranch.Present? {
            result := VisitStatement(elseBranch.value, scope);
          } else {
            return Ok(Continue);
          }
        case While(condition, body) =>
          while true
            invariant |frames| >= old(|frames|) && remaining < old(remaining)
            decreases remaining
          {
            if remaining == 0 {
              return Error("Execution budget exhausted");
            }
            var value :- VisitExpression(condition, scope);
            if !Truthy(value) {
              return Ok(Continue);
            }
            var flow :- VisitStatement(body, scope);
            if flow.Returned? {
              return Ok(flow);
            }
          }
        case Return(expression) =>
          var value := Undefined;
          if expression.Present? {
            value :- VisitExpression(expression.value, scope);
          }
          return Ok(Returned(value));
      }
    }
  }
}
