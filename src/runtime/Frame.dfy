include "BindingCell.dfy"

module Frames {
  import opened Options
  import opened BindingCells

  datatype Frame = Frame(parent: nat, bindings: map<string, BindingCell>)

  function Find(frames: seq<Frame>, scope: nat, name: string): Optional<nat>
    requires scope < |frames|
    ensures Find(frames, scope, name).Present? ==>
      Find(frames, scope, name).value <= scope &&
      name in frames[Find(frames, scope, name).value].bindings
    decreases scope
  {
    if name in frames[scope].bindings then Present(scope)
    else if frames[scope].parent < scope then Find(frames, frames[scope].parent, name)
    else Missing
  }
}
