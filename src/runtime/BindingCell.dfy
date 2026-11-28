include "Value.dfy"

module BindingCells {
  import opened Values

  datatype BindingCell = Cell(value: Value, initialized: bool, readOnly: bool)
}
