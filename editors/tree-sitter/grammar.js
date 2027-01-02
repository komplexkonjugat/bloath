// Headerless Bloath proofs. Keep in sync with declarative/{syntax,parser}.blood.
const keywords = [
  'prelude', 'import', 'attach', 'summarize', 'have', 'calc', 'from',
  'split', 'at', 'within', 'rewrite', 'forward', 'backward', 'finish',
  'by', 'using', 'where', 'enumerate', 'in', 'lemma', 'requires',
  'ensures', 'pred', 'fn', 'let', 'witness', 'fold', 'induction',
  'cases', 'as', 'true', 'false', 'nil', 'fork', 'exists',
];
const forbidden = ['_', 'Type', 'Sigma', 'qed', 'sorry', 'admit', 'axiom', 'assume', 'trust', 'unsafe'];

// Tree-sitter's reserved sets require tokens used in productions. The
// forbidden names have no production, and a hole is a single token. Build
// their lexical exclusions by prefix, keeping names such as `trusted`.
function nameExcept(words, first = true) {
  const alphabet = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_' + (first ? '' : '0123456789');
  const initials = [...new Set(words.map(w => w[0]))];
  const other = [...alphabet].filter(c => !initials.includes(c)).join('');
  return choice(
    seq(new RegExp(`[${other}]`), /[A-Za-z_0-9]*/),
    ...initials.map(c => {
      const tails = words.filter(w => w.startsWith(c) && w.length > 1).map(w => w.slice(1));
      const suffix = tails.length ? nameExcept(tails, false) : /[A-Za-z_0-9]+/;
      return seq(c, words.includes(c) ? suffix : optional(suffix));
    }),
  );
}
const negations = ['wrapping_neg', 'checked_neg'];
const binaryMethods = [
  'wrapping_add', 'wrapping_sub', 'wrapping_mul',
  'checked_add', 'checked_sub', 'checked_mul', 'checked_div', 'checked_rem',
];
// Lowest to highest, all left associative.
const infix = [
  ['||'], ['&&'], ['==', '!=', '<', '<=', '>', '>='],
  ['|'], ['^'], ['&'], ['<<', '>>'],
  ['+', '-', '+%', '-%'], ['*', '/', '%', '*%'],
];

function list(item) {
  return seq(item, repeat(seq(',', item)));
}

module.exports = grammar({
  name: 'bloath_proof',
  word: $ => $.identifier,
  extras: $ => [/[ \t\r\n\v\f]/, $.comment],
  // The token after '.' distinguishes a qualified name from a word method.
  conflicts: $ => [[$.reference]],
  reserved: {
    global: _ => keywords,
    member: _ => [...keywords, ...negations, ...binaryMethods],
  },

  rules: {
    source_file: $ => choice(
      seq(optional($.prelude), repeat($.import), repeat1($.attachment)),
      seq(repeat($.import), repeat1(choice($.definition, $.lemma))),
    ),
    comment: _ => token(seq('//', /[^\n]*/)),
    identifier: _ => token(nameExcept(forbidden)),
    prelude: $ => seq('prelude', $.identifier, $._header_end),
    import: $ => seq('import', $.identifier, $._header_end),
    _header_end: _ => choice(';', seq(token(prec(1, '\n')), optional(';'))),

    attachment: $ => seq('attach', field('name', $.identifier), $.block),
    definition: $ => seq(
      choice(
        seq(choice(
          seq('let', field('name', $.identifier)),
          seq('fn', field('name', $.identifier), $.parameters),
        ), optional(seq(choice(':', '->'), field('sort', $.identifier)))),
        seq('pred', field('name', $.identifier), $.parameters),
      ),
      choice(seq('=', $._expression, ';'), $.expression_body),
    ),
    expression_body: $ => seq('{', $._expression, '}'),
    parameters: $ => seq('(', optional(list($.parameter)), ')'),
    parameter: $ => seq(field('name', $.identifier), optional(seq(':', field('sort', $.identifier)))),
    lemma: $ => seq(
      'lemma', field('name', $.identifier), $.parameters,
      repeat($.requires), $.ensures, $.block,
    ),
    requires: $ => seq('requires', $.field, ';'),
    ensures: $ => seq('ensures', $._expression, ';'),
    field: $ => seq(field('name', $.identifier), ':', $._expression),

    // Exactly one closing command, including in a nested justification.
    block: $ => seq(
      '{', repeat(choice($.have, $.summarize, $.calc, $.at, $.rewrite)),
      choice($.split, $.induction, $.finish), '}',
    ),
    have: $ => seq('have', $.field, $.reason, ';'),
    summarize: $ => seq('summarize', $.site, 'as', field('name', $.identifier), $.reason, ';'),
    at: $ => seq('at', $.site, $.block),
    site: $ => seq(
      choice('ref', 'impl'), '.', choice('loop', 'bounds', 'read', 'expr', 'call'),
      $.selector, optional(seq('within', $.selector)),
    ),
    selector: _ => /`([^`]|``)+`/,
    calc: $ => seq('calc', field('name', $.identifier), '{',
      'from', $._expression, ';', repeat1($.link), '}'),
    link: $ => seq('==', $._expression, $.reason, ';'),
    rewrite: $ => seq(
      'rewrite', $.method, choice('forward', 'backward'), 'at',
      choice('lhs', 'rhs', 'goal', $.site), optional($.using), optional($.where), ';',
    ),
    split: $ => seq(choice('split', 'cases'), $._expression, '{',
      'true', '=>', $.block, 'false', '=>', $.block, '}'),
    induction: $ => seq('induction', $.identifier, '{',
      'nil', '=>', $.block, 'fork', '(', $.identifier, ',', $.identifier, ')', '=>', $.block, '}'),
    finish: $ => seq(choice(seq('finish', $.reason), $.enumerate, $.witness), ';'),
    reason: $ => seq('by', choice(
      $.hole, $.enumerate, $.witness, $.block,
      seq($.method, optional($.using), optional($.where)),
    )),
    hole: _ => token(seq('?', optional(nameExcept([...keywords, ...forbidden])))),
    enumerate: $ => seq('enumerate', $.identifier, 'in', $._expression, '..', '=', $._expression, $.reason),
    witness: $ => seq('witness', $._expression, $.reason),
    method: $ => seq($.reference, optional($.fields)),
    fields: $ => seq('{', list($.field), optional(','), '}'),
    using: $ => seq('using', '[', optional(list($.reference)), ']'),
    where: $ => seq('where', '{', repeat1($.override), '}'),
    override: $ => seq(field('name', $.identifier), $.reason, ';'),

    reference: $ => seq($.identifier, repeat(seq('.', reserved('member', $.identifier)))),
    _expression: $ => choice(
      $.integer, 'true', 'false', 'nil', $.parenthesized_expression,
      $.reference, 'fork', 'fold', 'exists', $.call, $.method_call,
      $.unary_expression, $.binary_expression,
    ),
    integer: _ => /(?:0[xX][a-fA-F0-9](_?[a-fA-F0-9])*|0b[01](_?[01])*|[0-9](_?[0-9])*)([iu](8|16|32|64))?/,
    parenthesized_expression: $ => seq('(', $._expression, ')'),
    call: $ => seq(choice($.reference, 'fork', 'fold', 'exists'), $.arguments),
    arguments: $ => seq('(', optional(list($._expression)), ')'),
    method_call: $ => prec.left(11, seq($._expression, '.', choice(
      seq(choice(...negations), '(', ')'),
      seq(choice(...binaryMethods), '(', $._expression, ')'),
    ))),
    unary_expression: $ => prec(10, seq(choice('!', '-', '~'), $._expression)),
    binary_expression: $ => choice(...infix.map((ops, i) =>
      prec.left(i + 1, seq($._expression, ops.length === 1 ? ops[0] : choice(...ops), $._expression)))),
  },
});
