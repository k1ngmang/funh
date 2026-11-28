include "../lexer/LanguageException.dfy"

module ParseSteps {
  import opened LanguageErrors

  datatype Step<T> =
    Parsed(value: T, next: nat)
    | Rejected(error: LanguageException)
  {
    predicate IsFailure() { Rejected? }

    function PropagateFailure<U>(): Step<U>
      requires Rejected?
    {
      Rejected(error)
    }

    function Extract(): (T, nat)
      requires Parsed?
    {
      (value, next)
    }
  }
}
