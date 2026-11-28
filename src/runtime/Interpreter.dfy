include "EvaluationVisitor.dfy"

module Interpreter {
  import opened Statements
  import opened Values
  import opened Outcomes
  import opened Evaluation

  method Run(statements: seq<Stmt>, budget: nat) returns (result: Outcome<map<string, Value>>) {
    var visitor := new EvaluationVisitor(budget);
    var flow :- visitor.VisitStatements(statements, 0);
    if flow.Returned? {
      return Error("Return outside a function");
    }
    var globals := visitor.frames[0].bindings;
    return Ok(map name | name in globals :: globals[name].value);
  }
}
