" Headerless declarative Bloath proofs, 0.10.0
if exists('b:current_syntax')
  finish
endif

syn case match
syn match oathproofIdentifier "\<[A-Za-z_][A-Za-z_0-9]*\>"
syn match oathproofNamespace "\<[A-Za-z_][A-Za-z_0-9]*\ze\."
syn match oathproofCall "\<[A-Za-z_][A-Za-z_0-9]*\ze\s*("
syn match oathproofDeclName "[A-Za-z_][A-Za-z_0-9]*\>" contained
syn match oathproofModule "[A-Za-z_][A-Za-z_0-9]*\>" contained
syn match oathproofRole "[A-Za-z_][A-Za-z_0-9]*\>" contained
syn keyword oathproofHeader prelude import nextgroup=oathproofModule skipwhite
syn keyword oathproofDecl let fn pred lemma nextgroup=oathproofDeclName skipwhite
syn keyword oathproofAttach attach nextgroup=oathproofRole skipwhite
syn keyword oathproofContract requires ensures
syn keyword oathproofStep have calc from at rewrite forward backward split case cases
syn keyword oathproofStep induction witness summarize as finish enumerate in by using where within
syn keyword oathproofMethod refl compute congr symm trans exact assumption logic auto reduce
syn keyword oathproofMethod decide word bv simp normalize obvious
syn keyword oathproofTree nil fork true false
syn keyword oathproofBuiltin fold exists select left right fst snd nat int Def Holds
syn keyword oathproofSort Tree tree Nat Int bool u8 u16 u32 u64 i8 i16 i32 i64
syn match oathproofNumber "\<\%(0[xX][0-9A-Fa-f_]\+\|0b[01_]\+\|[0-9][0-9_]*\)\%([iu]\%(8\|16\|32\|64\)\)\?\>"
syn match oathproofPunct "[(){}.,:;]\|\[\|\]"
syn match oathproofOperator "=>\|->\|==\|!=\|<=\|>=\|&&\|||\|<<\|>>\|\.\.=\|[-+*]%\|[-+*/%~!=<>^&|]"
syn match oathproofHole "?\%([A-Za-z_][A-Za-z_0-9]*\)\?"
syn region oathproofSelector start="`" skip="``" end="`"
syn match oathproofComment "//.*$"

highlight default link oathproofIdentifier Identifier
highlight default link oathproofNamespace Include
highlight default link oathproofCall Function
highlight default link oathproofDeclName Function
highlight default link oathproofModule Include
highlight default link oathproofRole Label
highlight default link oathproofHeader Include
highlight default link oathproofDecl Keyword
highlight default link oathproofAttach Keyword
highlight default link oathproofContract Statement
highlight default link oathproofStep Statement
highlight default link oathproofMethod Function
highlight default link oathproofTree Constant
highlight default link oathproofBuiltin Function
highlight default link oathproofSort Special
highlight default link oathproofNumber Number
highlight default link oathproofPunct Delimiter
highlight default link oathproofOperator Operator
highlight default link oathproofHole Todo
highlight default link oathproofSelector String
highlight default link oathproofComment Comment

let b:current_syntax = 'oathproof'
