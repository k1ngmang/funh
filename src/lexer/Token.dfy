include "TokenType.dfy"

module Tokens {
  import opened TokenKinds

  datatype Token = Token(name: string, kind: TokenType, offset: nat, lineBreakBefore: bool := false)
}
