include "../src/lexer/Lexer.dfy"
include "../src/parser/Parser.dfy"
include "../src/runtime/Interpreter.dfy"

module LexerDemo {
  import Lex = Lexer
  import opened Parsing = Parser
  import opened ParseResults
  import opened Tokenization
  import Interpreter
  import opened Outcomes
  import opened Conversions

  method Main() {
    var source := @"
    function shippingCost(total) {
        if (total >= 50) {
            return 0;
        }
        return 4.99;
    }

    const orderTotal = 64.50;
    const shipping = shippingCost(orderTotal);
    const delivery = shipping === 0 ? 'Free shipping' : 'Standard shipping';
";

    print source, "\n\nOffset\tKind\tLexeme\n";

    var lexer := new Lex.Lexer(source);
    var result := lexer.tokenize();
    match result {
      case Success(tokens) =>
        for i := 0 to |tokens| {
          var token := tokens[i];
          print token.offset, "\t", token.kind, "\t", token.name, "\n";
        }
        var parsed := Parsing.Parse(tokens);
        match parsed {
          case Program(statements) =>
            var evaluated := Interpreter.Run(statements, 1000);
            match evaluated {
              case Ok(globals) =>
                if "shipping" in globals && "delivery" in globals {
                  print "\nShipping: ", Display(globals["shipping"]), "\n";
                  print "Delivery: ", Display(globals["delivery"]), "\n";
                }
              case Error(message) =>
                print "\nRuntime error: ", message, "\n";
            }
          case SyntaxError(error) =>
            print "\nSyntax error at offset ", error.offset, ": ", error.message, "\n";
        }
      case Failure(error) =>
        print "Lexical error at offset ", error.offset, ": ", error.message, "\n";
    }
  }
}
