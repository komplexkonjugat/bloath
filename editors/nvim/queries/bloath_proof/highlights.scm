(comment) @comment
(selector) @string
(integer) @number
(hole) @punctuation.special

[
  "prelude" "import" "let" "fn" "pred" "lemma" "attach"
  "requires" "ensures" "have" "calc" "from" "summarize" "as" "within"
  "at" "rewrite" "forward" "backward" "split" "cases" "induction"
  "finish" "by" "using" "where" "enumerate" "in" "witness"
] @keyword

["true" "false"] @boolean
["nil" "fork"] @constant.builtin
["fold" "exists"] @function.builtin
["ref" "impl" "lhs" "rhs" "goal"] @variable.builtin
["loop" "bounds" "read" "expr" "call"] @property

(identifier) @variable
(prelude (identifier) @module)
(import (identifier) @module)
(definition name: (identifier) @function)
(lemma name: (identifier) @function)
(attachment name: (identifier) @label)
(parameter name: (identifier) @variable.parameter)
(_ sort: (identifier) @type)
(field name: (identifier) @property)
(override name: (identifier) @property)
(reference (identifier) @module ".")
(call (reference (identifier) @function .))
(method (reference (identifier) @function .))

((call (reference . (identifier) @function.builtin .))
 (#any-of? @function.builtin "select" "left" "right" "fst" "snd" "nat" "int" "Def" "Holds"
   "wrapping_add" "wrapping_sub" "wrapping_mul" "wrapping_neg"
   "checked_add" "checked_sub" "checked_mul" "checked_div" "checked_rem" "checked_neg"))
((call (reference . (identifier) @module (identifier) @function.builtin .))
 (#eq? @module "math")
 (#any-of? @function.builtin "pow2" "capacity" "narrow"))
((method (reference . (identifier) @function.builtin .))
 (#any-of? @function.builtin "refl" "compute" "congr" "symm" "trans" "exact" "assumption"
   "logic" "auto" "reduce" "decide" "word" "bv" "simp" "normalize" "obvious"
   "recurrence" "scan" "shift_count" "halve_count" "lanes" "midpoint" "exits" "columns" "thresholds"))
[
  "wrapping_add" "wrapping_sub" "wrapping_mul" "wrapping_neg"
  "checked_add" "checked_sub" "checked_mul" "checked_div" "checked_rem" "checked_neg"
] @function.builtin

["(" ")" "[" "]" "{" "}"] @punctuation.bracket
["." "," ":" ";"] @punctuation.delimiter
[
  "=" "=>" "->" ".." "||" "&&" "==" "!=" "<" "<=" ">" ">="
  "|" "^" "&" "<<" ">>" "+" "-" "+%" "-%" "*" "/" "%" "*%" "!" "~"
] @operator
