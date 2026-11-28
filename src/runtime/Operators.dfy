include "Conversions.dfy"

module Operators {
  import opened Values
  import opened Conversions
  import opened TokenKinds

  function StrictEqual(left: Value, right: Value): bool {
    !left.NaN? && !right.NaN? && left == right
  }

  function LooseEqual(left: Value, right: Value): bool {
    if StrictEqual(left, right) then true
    else if left.Null? || left.Undefined? || right.Null? || right.Undefined? then
      (left.Null? || left.Undefined?) && (right.Null? || right.Undefined?)
    else if left.Bool? || right.Bool? ||
      (left.Text? && (right.Number? || right.Infinity?)) ||
      (right.Text? && (left.Number? || left.Infinity?)) then
      StrictEqual(ToNumber(left), ToNumber(right))
    else false
  }

  function Negative(value: Value): bool {
    (value.Number? && value.number < 0.0) || (value.Infinity? && value.negative)
  }

  function Negate(value: Value): Value {
    if value.Number? then Number(-value.number)
    else if value.Infinity? then Infinity(!value.negative)
    else NaN
  }

  function LessText(left: string, right: string): bool
    decreases |left|
  {
    if |left| == 0 then |right| > 0
    else if |right| == 0 then false
    else if left[0] != right[0] then left[0] < right[0]
    else LessText(left[1..], right[1..])
  }

  function Less(left: Value, right: Value): bool {
    if left.Text? && right.Text? then LessText(left.text, right.text)
    else
      var a := ToNumber(left);
      var b := ToNumber(right);
      if a.NaN? || b.NaN? then false
      else if a.Infinity? && b.Infinity? then a.negative && !b.negative
      else if a.Infinity? then a.negative
      else if b.Infinity? then !b.negative
      else a.Number? && b.Number? && a.number < b.number
  }

  function Arithmetic(op: TokenType, a: Value, b: Value): Value {
    if a.NaN? || b.NaN? then NaN
    else if op == PLUS || op == MINUS then
      var right := if op == PLUS then b else Negate(b);
      if a.Infinity? && right.Infinity? && a.negative != right.negative then NaN
      else if a.Infinity? then a
      else if right.Infinity? then right
      else if a.Number? && right.Number? then Number(a.number + right.number)
      else NaN
    else if op == STAR then
      if a.Number? && b.Number? then Number(a.number * b.number)
      else if (a.Number? && a.number == 0.0) || (b.Number? && b.number == 0.0) then NaN
      else Infinity(Negative(a) != Negative(b))
    else if op == SLASH then
      if a.Infinity? && b.Infinity? then NaN
      else if b.Infinity? then Number(0.0)
      else if a.Number? && b.Number? && b.number != 0.0 then Number(a.number / b.number)
      else if a.Number? && a.number == 0.0 then NaN
      else Infinity(Negative(a) != Negative(b))
    else if op == PERCENT && a.Number? then
      if b.Infinity? then a
      else if b.Number? && b.number != 0.0 then
        var ratio := a.number / b.number;
        var quotient := if ratio < 0.0 then -(-ratio).Floor else ratio.Floor;
        Number(a.number - b.number * (quotient as real))
      else NaN
    else NaN
  }

  function BinaryValue(op: TokenType, left: Value, right: Value): Value {
    if op == EQ_EQ_EQ || op == BANG_EQ_EQ then Bool(StrictEqual(left, right) == (op == EQ_EQ_EQ))
    else if op == EQ_EQ || op == BANG_EQ then Bool(LooseEqual(left, right) == (op == EQ_EQ))
    else if op == LT then Bool(Less(left, right))
    else if op == GT then Bool(Less(right, left))
    else if op in {LTE, GTE} then
      var equal := if left.Text? && right.Text? then StrictEqual(left, right)
                   else StrictEqual(ToNumber(left), ToNumber(right));
      Bool(equal || (if op == LTE then Less(left, right) else Less(right, left)))
    else if op == PLUS && (left.Text? || right.Text?) then Text(Display(left) + Display(right))
    else Arithmetic(op, ToNumber(left), ToNumber(right))
  }
}
