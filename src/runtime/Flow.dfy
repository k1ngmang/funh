include "Value.dfy"

module ControlFlow {
  import opened Values

  datatype Flow = Continue | Returned(value: Value)
}
