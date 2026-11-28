include "../../src/lexer/Lexer.dfy"
include "../../src/parser/Parser.dfy"
include "../../src/runtime/Interpreter.dfy"

module InterpreterTests {
  import Lex = Lexer
  import opened Tokenization
  import opened Parser
  import opened ParseResults
  import opened Interpreter
  import opened Values
  import opened Outcomes

  method Execute(source: string, budget: nat := 1000) returns (result: Outcome<map<string, Value>>) {
    var lexer := new Lex.Lexer(source);
    var lexed := lexer.tokenize();
    match lexed {
      case Failure(error) => return Error(error.message);
      case Success(tokens) =>
        var parsed := Parse(tokens);
        match parsed {
          case SyntaxError(error) => return Error(error.message);
          case Program(statements) => result := Run(statements, budget);
        }
    }
  }

  method {:test} EvaluatesValuesAndShortCircuits() {
    var result := Execute(
      "let cost = 4.99; let label = 'USD ' + cost; let n = 0xA + 1e1; " +
      "let maybe = null == undefined; let different = null == false; " +
      "let skipped = false && missing; let fallback = '' || 'x\\n'; let check = 1 / 0 === Infinity;"
    );
    expect result == Ok(map[
      "cost" := Number(4.99), "label" := Text("USD 4.99"), "n" := Number(20.0),
      "maybe" := Bool(true), "different" := Bool(false), "skipped" := Bool(false),
      "fallback" := Text("x\n"), "check" := Bool(true)
    ]);
  }

  method {:test} CapturesBindingsAndReturnsFromNestedBlocks() {
    var result := Execute(
      "let counter = makeCounter(); function makeCounter() { let x = 0; " +
      "function next() { x = x + 1; while (true) { return x; } } return next; } " +
      "let first = counter(); let second = counter(); let x = 100;"
    );
    expect result.Ok?;
    expect "first" in result.value && result.value["first"] == Number(1.0);
    expect "second" in result.value && result.value["second"] == Number(2.0);
    expect "x" in result.value && result.value["x"] == Number(100.0);
  }

  method {:test} HandlesRecursionAndBlockShadowing() {
    var result := Execute(
      "function fact(n) { if (n <= 1) return 1; return n * fact(n - 1); } " +
      "let x = 5; { let x = 0; while (x < 2) x = x + 1; } let answer = fact(x);"
    );
    expect result.Ok?;
    expect "answer" in result.value && result.value["answer"] == Number(120.0);
    expect "x" in result.value && result.value["x"] == Number(5.0);
  }

  method {:test} ReportsRuntimeErrors() {
    var constWrite := Execute("const n = 1; n = 2;");
    expect constWrite == Error("Cannot assign to const: n");
    var tdz := Execute("let x = 1; { x; let x = 2; }");
    expect tdz == Error("Binding used before initialization: x");
    var nonCallable := Execute("let x = 1; x();");
    expect nonCallable == Error("Value is not callable");
    var exhausted := Execute("while (true) {}", 20);
    expect exhausted == Error("Execution budget exhausted");
  }
}
