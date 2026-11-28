module Outcomes {

  datatype Outcome<T> = Ok(value: T) | Error(message: string) {
    predicate IsFailure() { Error? }
    function PropagateFailure<U>(): Outcome<U>
      requires Error?
    {
      Error(message)
    }
    function Extract(): T
      requires Ok?
    {
      value
    }
  }
}
