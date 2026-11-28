module Options {
  datatype Optional<T> = Missing | Present(value: T)
}
