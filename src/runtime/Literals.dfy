include "Value.dfy"
include "Outcome.dfy"
include "../lexer/LexicalGrammar.dfy"

module Literals {
  import opened Values
  import opened Outcomes
  import opened TokenKinds
  import Lexical = LexicalGrammar

  function Digit(c: char): int {
    if '0' <= c <= '9' then (c as int) - ('0' as int)
    else if 'a' <= c <= 'f' then (c as int) - ('a' as int) + 10
    else if 'A' <= c <= 'F' then (c as int) - ('A' as int) + 10
    else -1
  }

  function Digits(s: string, pos: nat, base: int, value: nat): Outcome<nat>
    decreases |s| - pos
  {
    if pos >= |s| then Ok(value)
    else
      var digit := Digit(s[pos]);
      if digit < 0 || digit >= base then Error("Invalid number")
      else Digits(s, pos + 1, base, value * base + digit)
  }

  function Scale(value: real, exponent: nat, divide: bool): real
    decreases exponent
  {
    if exponent == 0 then value
    else Scale(if divide then value / 10.0 else value * 10.0, exponent - 1, divide)
  }

  const maxDecimalExponent := 1000

  function Decimal(s: string, pos: nat, value: real, place: real, sawDigit: bool): Outcome<real>
    decreases |s| - pos
  {
    if pos >= |s| then
      if sawDigit then Ok(value) else Error("Invalid number")
    else if s[pos] == '.' && place == 0.0 then Decimal(s, pos + 1, value, 0.1, sawDigit)
    else if s[pos] in "eE" && sawDigit then
      var signed := pos + 1 < |s| && s[pos + 1] in "+-";
      var start := pos + (if signed then 2 else 1);
      if start >= |s| then Error("Invalid exponent")
      else
        var power :- Digits(s, start, 10, 0);
        if power > maxDecimalExponent then Error("Exponent out of range")
        else Ok(Scale(value, power, signed && s[pos + 1] == '-'))
    else if Lexical.IsDigit(s[pos]) then
      var digit := Digit(s[pos]) as real;
      if place == 0.0 then Decimal(s, pos + 1, value * 10.0 + digit, place, true)
      else Decimal(s, pos + 1, value + digit * place, place / 10.0, true)
    else Error("Invalid number")
  }

  function WithoutSeparators(s: string): string
    decreases |s|
  {
    if |s| == 0 then []
    else (if s[0] == '_' then [] else [s[0]]) + WithoutSeparators(s[1..])
  }

  function ReadNumber(s: string): Outcome<real> {
    if |s| > 2 && s[0] == '0' && s[1] in "xXoObB" then
      var base := if s[1] in "xX" then 16 else if s[1] in "oO" then 8 else 2;
      var number :- Digits(s, 2, base, 0);
      Ok(number as real)
    else if |s| > 0 && s[0] in "+-" then
      var number :- Decimal(s, 1, 0.0, 0.0, false);
      Ok(if s[0] == '-' then -number else number)
    else Decimal(s, 0, 0.0, 0.0, false)
  }

  function HexEnd(s: string, start: nat): nat
    ensures start <= HexEnd(s, start) <= (if start <= |s| then |s| else start)
    decreases |s| - start
  {
    if start < |s| && Lexical.IsHexDigit(s[start]) then HexEnd(s, start + 1) else start
  }

  function UnicodeEscape(s: string, start: nat, codeEnd: nat, next: nat): Outcome<(char, nat)>
    requires start <= codeEnd <= |s|
  {
    var code :- Digits(s[start..codeEnd], 0, 16, 0);
    if code > Lexical.maxUnicodeCodePoint || 0xD800 <= code <= 0xDFFF then
      Error("Unicode escape does not represent a scalar value")
    else Ok((code as char, next))
  }

  function Decode(s: string, pos: nat, output: string): Outcome<string>
    decreases |s| - pos
  {
    if pos >= |s| then Ok(output)
    else if s[pos] != '\\' then Decode(s, pos + 1, output + [s[pos]])
    else if pos + 1 == |s| then Error("Unfinished string escape")
    else
      var c := s[pos + 1];
      var start := pos + 2;
      if c == 'x' || c == 'u' then
        if c == 'u' && start < |s| && s[start] == '{' then
          var closing := HexEnd(s, start + 1);
          if closing == start + 1 || closing >= |s| || s[closing] != '}' then Error("Invalid Unicode escape")
          else
            var escaped :- UnicodeEscape(s, start + 1, closing, closing + 1);
            Decode(s, closing + 1, output + [escaped.0])
        else
          var next := start + (if c == 'x' then 2 else 4);
          if next > |s| then Error("Invalid string escape")
          else
            var escaped :- UnicodeEscape(s, start, next, next);
            Decode(s, next, output + [escaped.0])
      else if Lexical.IsLineTerminator(c) then
        Decode(s, if c == '\r' && start < |s| && s[start] == '\n' then start + 1 else start, output)
      else
        var decoded :=
          if c == 'n' then '\n' else if c == 'r' then '\r' else if c == 't' then '\t'
          else if c == 'b' then '\U{0008}' else if c == 'f' then '\U{000C}'
          else if c == 'v' then '\U{000B}' else if c == '0' then '\0'
          else c;
        Decode(s, start, output + [decoded])
  }

  function LiteralValue(kind: TokenType, raw: string): Outcome<Value> {
    if kind == TRUE then Ok(Bool(true))
    else if kind == FALSE then Ok(Bool(false))
    else if kind == NULL then Ok(Null)
    else if kind == NUMBER then
      var number :- ReadNumber(WithoutSeparators(raw));
      Ok(Number(number))
    else if kind == STRING && |raw| >= 2 then
      var text :- Decode(raw[1..|raw|-1], 0, "");
      Ok(Text(text))
    else Error("Invalid literal")
  }
}
