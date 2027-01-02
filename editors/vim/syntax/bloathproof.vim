" Headerless declarative Bloath proofs
if exists('b:current_syntax')
  finish
endif

syn case match
syn match bloathproofIdentifier "\<[A-Za-z_][A-Za-z_0-9]*\>"
syn match bloathproofNamespace "\<[A-Za-z_][A-Za-z_0-9]*\ze\s*\.\.\@!"
syn match bloathproofCall "\<[A-Za-z_][A-Za-z_0-9]*\ze\s*("
syn match bloathproofDeclName "[A-Za-z_][A-Za-z_0-9]*\>" contained
syn match bloathproofModule "[A-Za-z_][A-Za-z_0-9]*\>" contained
syn match bloathproofRole "[A-Za-z_][A-Za-z_0-9]*\>" contained
syn keyword bloathproofHeader prelude import nextgroup=bloathproofModule skipwhite skipnl
syn keyword bloathproofDecl let fn pred lemma nextgroup=bloathproofDeclName skipwhite skipnl
syn keyword bloathproofAttach attach nextgroup=bloathproofRole skipwhite skipnl
syn keyword bloathproofContract requires ensures
syn keyword bloathproofStep have calc from forward backward split cases
syn keyword bloathproofStep induction witness as finish enumerate in using where within
syn keyword bloathproofStep by rewrite nextgroup=bloathproofMethod skipwhite skipnl
syn keyword bloathproofStep at summarize nextgroup=bloathproofSite skipwhite skipnl
syn keyword bloathproofSite lhs rhs goal contained
syn keyword bloathproofSite ref impl contained nextgroup=bloathproofDot skipwhite skipnl
syn match bloathproofDot "\." contained nextgroup=bloathproofKind skipwhite skipnl
syn keyword bloathproofKind loop bounds read expr call contained
syn keyword bloathproofMethod refl compute congr symm trans exact assumption logic auto reduce contained
syn keyword bloathproofMethod decide word bv simp normalize obvious contained
syn keyword bloathproofMethod recurrence scan shift_count halve_count lanes midpoint exits columns thresholds contained
syn keyword bloathproofTree nil fork true false
syn keyword bloathproofBuiltin fold exists select left right fst snd Def Holds
syn keyword bloathproofBuiltin wrapping_add wrapping_sub wrapping_mul wrapping_neg
syn keyword bloathproofBuiltin checked_add checked_sub checked_mul checked_div checked_rem checked_neg
syn match bloathproofBuiltin "\<math\.\%(pow2\|capacity\|narrow\)\ze\s*("
syn keyword bloathproofSort Tree tree Nat Int bool u8 u16 u32 u64 i8 i16 i32 i64
syn match bloathproofSort "\<\%(nat\|int\)\>"
syn match bloathproofBuiltin "\<\%(nat\|int\)\ze\s*("
syn match bloathproofNumber "\<\%(0[xX]\x\%(_\?\x\)*\|0b[01]\%(_\?[01]\)*\|\d\%(_\?\d\)*\)\%([iu]\%(8\|16\|32\|64\)\)\?\>"
syn match bloathproofPunct "[(){}.,:;]\|\[\|\]"
syn match bloathproofOperator "=>\|->\|==\|!=\|<=\|>=\|&&\|||\|<<\|>>\|\.\.=\?\|[-+*]%\|[-+*/%~!=<>^&|]"
syn match bloathproofHole "?\%([A-Za-z_][A-Za-z_0-9]*\)\?"
syn region bloathproofSelector start="`" skip="``" end="`"
syn match bloathproofComment "//.*$"

highlight default link bloathproofIdentifier Identifier
highlight default link bloathproofNamespace Include
highlight default link bloathproofCall Function
highlight default link bloathproofDeclName Function
highlight default link bloathproofModule Include
highlight default link bloathproofRole Label
highlight default link bloathproofHeader Include
highlight default link bloathproofDecl Keyword
highlight default link bloathproofAttach Keyword
highlight default link bloathproofContract Statement
highlight default link bloathproofStep Statement
highlight default link bloathproofSite Special
highlight default link bloathproofDot Delimiter
highlight default link bloathproofKind Label
highlight default link bloathproofMethod Function
highlight default link bloathproofTree Constant
highlight default link bloathproofBuiltin Function
highlight default link bloathproofSort Special
highlight default link bloathproofNumber Number
highlight default link bloathproofPunct Delimiter
highlight default link bloathproofOperator Operator
highlight default link bloathproofHole Todo
highlight default link bloathproofSelector String
highlight default link bloathproofComment Comment

let b:current_syntax = 'bloathproof'
