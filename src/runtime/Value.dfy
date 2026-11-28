include "../parser/Stmt.dfy"

module Values {
  import opened Statements

  datatype Value =
    Undefined
    | Null
    | Bool(flag: bool)
    | Number(number: real)
    | NaN
    | Infinity(negative: bool)
    | Text(text: string)
    | Closure(scope: nat, name: string, parameters: seq<string>, body: seq<Stmt>)
}
