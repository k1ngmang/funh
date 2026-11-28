include "TokenType.dfy"

module LexicalGrammar {
  import opened TokenKinds

  datatype Element =
    Lexeme(end: nat, kind: TokenType)
    | Trivia(end: nat, hasLineBreak: bool)
    | Invalid(message: string, offset: nat)

  const keywords := map[
    "let" := LET,
    "const" := CONST,
    "var" := VAR,
    "function" := FUNCTION,
    "return" := RETURN,
    "if" := IF,
    "else" := ELSE,
    "while" := WHILE,
    "do" := DO,
    "for" := FOR,
    "break" := BREAK,
    "continue" := CONTINUE,
    "true" := TRUE,
    "false" := FALSE,
    "null" := NULL,
    "this" := THIS,
    "typeof" := TYPEOF,
    "void" := VOID,
    "delete" := DELETE,
    "in" := IN,
    "instanceof" := INSTANCEOF,
    "new" := NEW,
    "case" := RESERVED_WORD,
    "catch" := RESERVED_WORD,
    "class" := RESERVED_WORD,
    "debugger" := RESERVED_WORD,
    "default" := RESERVED_WORD,
    "enum" := RESERVED_WORD,
    "export" := RESERVED_WORD,
    "extends" := RESERVED_WORD,
    "finally" := RESERVED_WORD,
    "import" := RESERVED_WORD,
    "super" := RESERVED_WORD,
    "switch" := RESERVED_WORD,
    "throw" := RESERVED_WORD,
    "try" := RESERVED_WORD,
    "with" := RESERVED_WORD
  ]

  const punctuators := map[
    "=" := EQ,
    "==" := EQ_EQ,
    "===" := EQ_EQ_EQ,
    "!" := BANG,
    "!=" := BANG_EQ,
    "!==" := BANG_EQ_EQ,
    "<" := LT,
    "<=" := LTE,
    ">" := GT,
    ">=" := GTE,
    "+" := PLUS,
    "-" := MINUS,
    "*" := STAR,
    "/" := SLASH,
    "%" := PERCENT,
    "**" := STAR_STAR,
    "++" := PLUS_PLUS,
    "--" := MINUS_MINUS,
    "&" := AMP,
    "|" := PIPE,
    "^" := CARET,
    "~" := TILDE,
    "&&" := AMP_AMP,
    "||" := PIPE_PIPE,
    "??" := QUESTION_QUESTION,
    "<<" := LT_LT,
    ">>" := GT_GT,
    ">>>" := GT_GT_GT,
    "+=" := PLUS_EQ,
    "-=" := MINUS_EQ,
    "*=" := STAR_EQ,
    "/=" := SLASH_EQ,
    "%=" := PERCENT_EQ,
    "**=" := STAR_STAR_EQ,
    "&=" := AMP_EQ,
    "|=" := PIPE_EQ,
    "^=" := CARET_EQ,
    "&&=" := AMP_AMP_EQ,
    "||=" := PIPE_PIPE_EQ,
    "??=" := QUESTION_QUESTION_EQ,
    "<<=" := LT_LT_EQ,
    ">>=" := GT_GT_EQ,
    ">>>=" := GT_GT_GT_EQ,
    "(" := LEFT_PAREN,
    ")" := RIGHT_PAREN,
    "{" := LEFT_BRACE,
    "}" := RIGHT_BRACE,
    "[" := LEFT_BRACKET,
    "]" := RIGHT_BRACKET,
    "," := COMMA,
    ";" := SEMICOLON,
    ":" := COLON,
    "." := DOT,
    "..." := DOT_DOT_DOT,
    "?" := QUESTION,
    "?." := QUESTION_DOT,
    "=>" := ARROW
  ]

  predicate IsDigit(c: char) { '0' <= c <= '9' }
  predicate IsHexDigit(c: char) { IsDigit(c) || 'a' <= c <= 'f' || 'A' <= c <= 'F' }
  predicate IsOctalDigit(c: char) { '0' <= c <= '7' }
  predicate IsBinaryDigit(c: char) { c == '0' || c == '1' }

  predicate IsIdentifierStart(c: char) {
    'a' <= c <= 'z' || 'A' <= c <= 'Z' || c == '_' || c == '$'
  }

  predicate IsIdentifierPart(c: char) { IsIdentifierStart(c) || IsDigit(c) }

  const lineTerminators := {
    '\n', '\r',
    '\U{2028}', // Line separator.
    '\U{2029}'  // Paragraph separator.
  }

  const whitespaceCharacters := {
    ' ', '\t',
    '\U{000B}', // Vertical tab.
    '\U{000C}', // Form feed.
    '\U{00A0}', // No-break space.
    '\U{1680}', // Ogham space mark.
    '\U{202F}', // Narrow no-break space.
    '\U{205F}', // Medium mathematical space.
    '\U{3000}', // Ideographic space.
    '\U{FEFF}'  // Zero-width no-break space (BOM).
  }

  // The contiguous range of Unicode spaces from en quad to hair space.
  const enQuad := '\U{2000}'
  const hairSpace := '\U{200A}'

  predicate IsLineTerminator(c: char) { c in lineTerminators }

  predicate IsWhitespace(c: char) {
    c in whitespaceCharacters || enQuad <= c <= hairSpace
  }

  predicate Matches(input: string, start: nat, spelling: string) {
    start + |spelling| <= |input| && input[start..start + |spelling|] == spelling
  }

  function {:tailrecursion true} RunEnd(input: string, start: nat, accepts: char -> bool): (end: nat)
    requires start <= |input|
    ensures start <= end <= |input|
    ensures end == |input| || !accepts(input[end])
    ensures forall i :: start <= i < end ==> accepts(input[i])
    decreases |input| - start
  {
    if start < |input| && accepts(input[start]) then RunEnd(input, start + 1, accepts) else start
  }

  const blockCommentClose := "*/"

  function {:tailrecursion true} BlockComment(input: string, start: nat, hasLineBreak: bool): (element: Element)
    requires start <= |input|
    ensures element.Trivia? ==> start + |blockCommentClose| <= element.end <= |input|
    ensures element.Trivia? ==> Matches(input, element.end - |blockCommentClose|, blockCommentClose)
    ensures element.Trivia? ==> (
      element.hasLineBreak == (
        hasLineBreak || (exists i ::
          start <= i < element.end - |blockCommentClose| && IsLineTerminator(input[i]))
      )
    )
    ensures forall i ::
      start <= i < (if element.Trivia? then element.end - |blockCommentClose| else |input|) ==>
        !Matches(input, i, blockCommentClose)
    ensures element.Trivia? || element == Invalid("Unterminated block comment", |input|)
    decreases |input| - start
  {
    if Matches(input, start, blockCommentClose) then Trivia(start + |blockCommentClose|, hasLineBreak)
    else if start == |input| then Invalid("Unterminated block comment", start)
    else BlockComment(input, start + 1, hasLineBreak || IsLineTerminator(input[start]))
  }

  function {:tailrecursion true} DigitsEnd(input: string, start: nat, isDigit: char -> bool): (end: nat)
    requires start <= |input|
    ensures start <= end <= |input|
    ensures (start < end) == (start < |input| && isDigit(input[start]))
    decreases |input| - start
  {
    if start == |input| || !isDigit(input[start]) then start
    else
      var next := start + 1;
      var skipSeparator := next + 1 < |input| && input[next] == '_' && isDigit(input[next + 1]);
      DigitsEnd(input, if skipSeparator then next + 1 else next, isDigit)
  }

  function FinishNumber(input: string, end: nat): (element: Element)
    requires end <= |input|
    ensures element == Lexeme(end, NUMBER) || (element.Invalid? && element.offset == end)
  {
    if end < |input| && (IsIdentifierPart(input[end]) || input[end] == '\\') then
      Invalid("Invalid character after number", end)
    else
      Lexeme(end, NUMBER)
  }

  function BasedNumber(input: string, start: nat, isDigit: char -> bool): (element: Element)
    requires start <= |input|
    ensures element.Lexeme? ==> start < element.end <= |input|
    ensures element.Invalid? ==> start <= element.offset <= |input|
    ensures !element.Trivia?
  {
    var end := DigitsEnd(input, start, isDigit);
    if end == start then Invalid("Expected a digit after numeric base prefix", start)
    else FinishNumber(input, end)
  }

  function DecimalNumber(input: string, start: nat): (element: Element)
    requires start < |input|
    requires IsDigit(input[start]) ||
      (input[start] == '.' && start + 1 < |input| && IsDigit(input[start + 1]))
    ensures element.Lexeme? ==> start < element.end <= |input|
    ensures element.Invalid? ==> start < element.offset <= |input|
    ensures !element.Trivia?
  {
    var first := input[start];
    if first == '0' && start + 1 < |input| && (IsDigit(input[start + 1]) || input[start + 1] == '_') then
      Invalid("Invalid digit or separator after leading zero", start + 1)
    else
      var integerEnd := if first == '0' then start + 1 else DigitsEnd(input, start, IsDigit);
      var fractionEnd :=
        if integerEnd < |input| && input[integerEnd] == '.' then
          DigitsEnd(input, integerEnd + 1, IsDigit)
        else
          integerEnd;
      if fractionEnd < |input| && input[fractionEnd] in "eE" then
        var exponentStart :=
          if fractionEnd + 1 < |input| && input[fractionEnd + 1] in "+-" then
            fractionEnd + 2
          else
            fractionEnd + 1;
        var end := DigitsEnd(input, exponentStart, IsDigit);
        if end == exponentStart then Invalid("Expected a digit in number exponent", exponentStart)
        else FinishNumber(input, end)
      else FinishNumber(input, fractionEnd)
  }

  function HexValue(c: char): nat
    requires IsHexDigit(c)
  {
    if IsDigit(c) then (c as int) - ('0' as int)
    else if 'A' <= c <= 'F' then (c as int) - ('A' as int) + 10
    else (c as int) - ('a' as int) + 10
  }

  const maxUnicodeCodePoint := 0x10FFFF
  const hexRadix := 16
  const invalidEscapeEnd := 0

  function {:tailrecursion true} CodePointEnd(input: string, start: nat, value: nat): (end: nat)
    requires start <= |input|
    ensures end == invalidEscapeEnd || start < end <= |input|
    decreases |input| - start
  {
    if start == |input| || value > maxUnicodeCodePoint then invalidEscapeEnd
    else if input[start] == '}' then start + 1
    else if IsHexDigit(input[start]) then
      CodePointEnd(input, start + 1, value * hexRadix + HexValue(input[start]))
    else invalidEscapeEnd
  }

  function EscapeEnd(input: string, start: nat): (end: nat)
    requires start < |input|
    ensures end == invalidEscapeEnd || start < end <= |input|
  {
    if start + 1 == |input| then invalidEscapeEnd
    else
      var c := input[start + 1];
      var next := start + 2;
      if c == '\r' && next < |input| && input[next] == '\n' then next + 1
      else if c == 'u' && next < |input| && input[next] == '{' then
        var firstDigit := next + 1;
        if firstDigit < |input| && IsHexDigit(input[firstDigit]) then
          CodePointEnd(input, firstDigit, 0)
        else
          invalidEscapeEnd
      else if c in "xu" then
        // The fixed-width forms are \xHH and \uHHHH.
        var hexDigits := if c == 'x' then 2 else 4;
        var hexEnd := next + hexDigits;
        if hexEnd <= |input| && (forall i | next <= i < hexEnd :: IsHexDigit(input[i])) then
          hexEnd
        else
          invalidEscapeEnd
      else if IsDigit(c) && (c != '0' || (next < |input| && IsDigit(input[next]))) then invalidEscapeEnd
      else next
  }

  function {:tailrecursion true} StringLiteral(input: string, start: nat, quote: char): (element: Element)
    requires start <= |input|
    ensures element.Lexeme? ==> start < element.end <= |input| && element.kind == STRING
    ensures element.Invalid? ==> start <= element.offset <= |input|
    ensures !element.Trivia?
    decreases |input| - start
  {
    if start == |input| || input[start] in "\r\n" then Invalid("Unterminated string", start)
    else if input[start] == quote then Lexeme(start + 1, STRING)
    else
      var end := if input[start] == '\\' then EscapeEnd(input, start) else start + 1;
      if end == invalidEscapeEnd then Invalid("Invalid string escape", start)
      else StringLiteral(input, end, quote)
  }

  predicate IsPunctuator(input: string, start: nat, length: nat) {
    var end := start + length;
    end <= |input| && input[start..end] in punctuators &&
    !(input[start..end] == "?." && end < |input| && IsDigit(input[end]))
  }

  const maxPunctuatorLength := |">>>="|

  function PunctuatorLength(input: string, start: nat, length: nat): (matched: nat)
    requires start < |input|
    requires 0 < length <= maxPunctuatorLength
    ensures matched == 0 || (0 < matched <= length && IsPunctuator(input, start, matched))
    ensures forall longer: nat :: matched < longer <= length ==> !IsPunctuator(input, start, longer)
    decreases length
  {
    if IsPunctuator(input, start, length) then length
    else if length > 1 then PunctuatorLength(input, start, length - 1)
    else 0
  }

  function Scan(input: string, start: nat): (element: Element)
    requires start < |input|
    ensures !element.Invalid? ==> start < element.end <= |input|
    ensures element.Invalid? ==> start <= element.offset <= |input|
  {
    var c := input[start];
    if IsWhitespace(c) then Trivia(RunEnd(input, start + 1, IsWhitespace), false)
    else if IsLineTerminator(c) then Trivia(RunEnd(input, start + 1, IsLineTerminator), true)
    else if Matches(input, start, "//") || (start == 0 && Matches(input, start, "#!")) then
      Trivia(RunEnd(input, start + 2, c => !IsLineTerminator(c)), false)
    else if Matches(input, start, "/*") then BlockComment(input, start + 2, false)
    else if IsIdentifierStart(c) then
      var end := RunEnd(input, start + 1, IsIdentifierPart);
      var name := input[start..end];
      Lexeme(end, if name in keywords then keywords[name] else IDENTIFIER)
    else if c in "'\"" then StringLiteral(input, start + 1, c)
    else if c == '0' && start + 1 < |input| && input[start + 1] in "xXoObB" then
      var prefix := input[start + 1];
      var isDigit :=
        if prefix in "xX" then IsHexDigit
        else if prefix in "oO" then IsOctalDigit
        else IsBinaryDigit;
      BasedNumber(input, start + 2, isDigit)
    else if IsDigit(c) || (c == '.' && start + 1 < |input| && IsDigit(input[start + 1])) then
      DecimalNumber(input, start)
    else
      var length := PunctuatorLength(input, start, maxPunctuatorLength);
      if length > 0 then Lexeme(start + length, punctuators[input[start..start + length]])
      else Invalid("Unexpected character '" + [c] + "'", start)
  }
}
