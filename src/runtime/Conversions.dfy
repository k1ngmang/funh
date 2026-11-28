include "Literals.dfy"

module Conversions {
  import opened Values
  import opened Literals
  import opened Outcomes
  import Lexical = LexicalGrammar

  function Truthy(value: Value): bool {
    match value
    case Undefined => false
    case Null => false
    case Bool(flag) => flag
    case Number(number) => number != 0.0
    case NaN => false
    case Text(text) => |text| != 0
    case _ => true
  }

  function Trim(s: string): string
    decreases |s|
  {
    if |s| == 0 then s
    else if Lexical.IsWhitespace(s[0]) || Lexical.IsLineTerminator(s[0]) then Trim(s[1..])
    else if Lexical.IsWhitespace(s[|s|-1]) || Lexical.IsLineTerminator(s[|s|-1]) then Trim(s[..|s|-1])
    else s
  }

  function ToNumber(value: Value): Value {
    match value
    case Number(_) => value
    case Infinity(_) => value
    case Null => Number(0.0)
    case Bool(flag) => Number(if flag then 1.0 else 0.0)
    case Text(text) =>
      var trimmed := Trim(text);
      if trimmed == "" then Number(0.0)
      else if trimmed in {"Infinity", "+Infinity", "-Infinity"} then Infinity(trimmed == "-Infinity")
      else (match ReadNumber(trimmed)
        case Ok(number) => Number(number)
        case Error(_) => NaN)
    case _ => NaN
  }

  const decimalDigits := "0123456789"

  function IntegerText(n: nat): string
    decreases n
  {
    (if n < 10 then "" else IntegerText(n / 10)) + [decimalDigits[n % 10]]
  }

  function FractionText(fraction: real, digits: nat): string
    requires 0.0 <= fraction < 1.0
    decreases digits
  {
    if fraction == 0.0 || digits == 0 then ""
    else
      var scaled := fraction * 10.0;
      var digit := scaled.Floor;
      [decimalDigits[digit]] + FractionText(scaled - digit as real, digits - 1)
  }

  const displayFractionDigits := 16

  function Display(value: Value): string {
    match value
    case Undefined => "undefined"
    case Null => "null"
    case Bool(flag) => if flag then "true" else "false"
    case NaN => "NaN"
    case Infinity(negative) => if negative then "-Infinity" else "Infinity"
    case Text(text) => text
    case Closure(_, name, _, _) => "function " + name
    case Number(number) =>
      var magnitude := if number < 0.0 then -number else number;
      var fraction := magnitude - magnitude.Floor as real;
      (if number < 0.0 then "-" else "") + IntegerText(magnitude.Floor) +
      (if fraction == 0.0 then "" else "." + FractionText(fraction, displayFractionDigits))
  }
}
