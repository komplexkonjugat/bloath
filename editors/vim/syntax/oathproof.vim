" Vim syntax file
" Language: Bloath Proof (.proof)

if exists('b:current_syntax')
  finish
endif

syn case match

" Comments
syn match oathproofComment "//.*$"

" Imports and linked proof derivations
syn match oathproofImportKw "^\s*\zsimport\ze " nextgroup=oathproofNamespace skipwhite
syn match oathproofDeriveKw "^derive\ze \s*\%(double\|scale\|finite\%( \s*[+]\?[0-9]\+\)\?\)\s*\r\?$" nextgroup=oathproofNamespace skipwhite
syn match oathproofNamespace "[A-Za-z_][A-Za-z_0-9]*\>" contained

" Declarations
syn keyword oathproofDeclKw def theorem nextgroup=oathproofDeclName skipwhite
syn match oathproofDeclName "[A-Za-z_][A-Za-z_0-9]*\>" contained

syn match oathproofAttachKw "\<attach\ze\s\+\%(entry\|live\|domain\|expected\)\>" nextgroup=oathproofRole skipwhite
syn keyword oathproofRole entry live domain expected contained

" Keywords
syn keyword oathproofKeyword fn forall let cases induction infix

" Built-in universe and types
syn keyword oathproofType Type Nat Vector Id Sigma Bool List

" Built-in constructors
syn keyword oathproofConstructor Zero Succ Nil Cons Refl Pair True False Empty Link

" Built-in eliminators
syn keyword oathproofEliminator NatElim VecElim IdElim First Second BoolElim BoolElim1 ListElim ListElim1

" Built-in combinators and untrusted tactics
syn keyword oathproofTactic rw refl cong symm trans rewrite pair fst snd
syn keyword oathproofTactic by_poly by_word by_finite by_lanes by_bv
syn keyword oathproofTactic num_add num_mul num_lt num_le num_bound

" Literals
syn match oathproofHexNumber "\<0[xX][0-9a-fA-F]\+\>"
syn match oathproofNumber "\<[0-9]\+\>"

" Holes and wildcards
syn match oathproofHole "?"
syn match oathproofWildcard "\<_\>"

" Qualified references (module.member)
syn match oathproofQualMod "\<[A-Za-z_][A-Za-z_0-9]*\ze\.[A-Za-z_]" nextgroup=oathproofQualDot
syn match oathproofQualDot "\." contained nextgroup=oathproofQualMem
syn match oathproofQualMem "[A-Za-z_][A-Za-z_0-9]*\>" contained

" Operators
syn match oathproofOperator "=>\|->\|==\|:=\|[+\-*=]"

" Default highlight links
hi def link oathproofComment     Comment
hi def link oathproofImportKw    Include
hi def link oathproofDeriveKw    Include
hi def link oathproofNamespace   Include
hi def link oathproofDeclKw      Keyword
hi def link oathproofDeclName    Function
hi def link oathproofAttachKw    Keyword
hi def link oathproofRole        Identifier
hi def link oathproofKeyword     Keyword
hi def link oathproofType        Type
hi def link oathproofConstructor Constant
hi def link oathproofEliminator  Function
hi def link oathproofTactic      Special
hi def link oathproofHexNumber   Number
hi def link oathproofNumber      Number
hi def link oathproofHole        Todo
hi def link oathproofWildcard    Identifier
hi def link oathproofQualMod     Structure
hi def link oathproofQualDot     Delimiter
hi def link oathproofQualMem     Function
hi def link oathproofOperator    Operator

let b:current_syntax = 'oathproof'
