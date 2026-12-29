import Oath.Source.Lexer

/- Unresolved syntax. Names are byte spellings, and a literal retains its
   suffix and escapes. There is deliberately no type inference, evaluation
   or rewriting of a compound assignment into multiple reads of a place. -/
namespace Oath.Source
set_option backward.match.sparseCases false

abbrev Path := List Bytes

inductive Ty where
  | named (path : Path) (args : List Ty)
  | tuple (items : List Ty)
  | slice (elem : Ty)
  | array (elem : Ty) (size : Nat)
  | simd (lane : Bytes) (size : Nat)
  | view (elem : Ty)
  | arrow (input output : Ty)

inductive Pattern where
  | wild
  | name (id : Bytes)
  | literal (spelling : Bytes)
  | tuple (items : List Pattern)
  | variant (path : Path) (items : List Pattern)
  | record (path : Path) (fields : List (Bytes × Pattern)) (rest : Bool)
  | alternatives (choices : List Pattern)

inductive Binder where
  | view | mut | move
  deriving BEq

-- A block keeps the statements in source order. A final expression is
-- the tail even when followed by a semicolon. Binding nodes occur only
-- in blocks. A leading dot in a constructor has an empty receiver.
inductive Expr where
  | name (id : Bytes)
  | literal (spelling : Bytes)
  | unary (op : Bytes) (arg : Expr)
  | binary (op : Bytes) (left right : Expr)
  | test (value : Expr) (pat : Pattern)
  | range (lo hi : Expr) (inclusive : Bool)
  | assign (op : Bytes) (place value : Expr)
  | field (base : Expr) (member : Bytes)
  | index (base i : Expr)
  | slice (base : Expr) (lo hi : Option Expr) (inclusive : Bool)
  | applyTypes (base : Expr) (args : List Ty)
  | call (callee : Expr) (args : List (Binder × Option Bytes × Expr))
  | method (receiver : Expr) (member : Bytes) (types : List Ty)
      (args : List (Binder × Option Bytes × Expr))
  | variant (member : Bytes)
  | construct (head : Expr) (fields : List (Bytes × Expr)) (update : Option Expr)
  | tuple (items : List Expr)
  | array (items : List Expr)
  | repeat (value : Expr) (size : Nat)
  | comprehension (item : Expr) (pat : Pattern) (ty : Option Ty) (access : Binder)
      (source : Expr) (filter : Option Expr)
  | block (items : List Expr)
  | binding (pat : Pattern) (ty : Option Ty) (value : Expr) (asserted : Bool) (fallback : Option Expr)
  | branch (cond yes : Expr) (no : Option Expr)
  | whileLoop (cond body : Expr)
  | forLoop (pat : Pattern) (ty : Option Ty) (access : Binder) (src body : Expr) (fallback : Option Expr)
  | loop (state : List (Bytes × Option Ty × Expr)) (body : Expr)
  | cases (value : Expr) (arms : List (Pattern × Option Expr × Expr))
  | ret (value : Option Expr)
  | exit (value : Option Expr)
  | next (args : List Expr)
  | check (cond : Expr)
  | propagate (value : Expr)

inductive Contract where
  | requires (cond : Expr)
  | ensures (result : Option Bytes) (cond : Expr)

structure Attribute where
  path : Path
  args : List (Option Bytes × Expr)

inductive Visibility where
  | unspecified | pub | priv
  deriving BEq

structure Param where
  attrs : List Attribute
  access : Binder
  name : Bytes
  ty : Ty
  initial : Option Expr

structure Generic where
  name : Bytes
  bounds : List (Bool × Ty)
  initial : Option Ty

structure Field where
  attrs : List Attribute
  vis : Visibility
  name : Bytes
  ty : Ty
  initial : Option Expr

structure Variant where
  attrs : List Attribute
  vis : Visibility
  name : Bytes
  fields : List Field
  positional : List Ty

structure Function where
  generics : List Generic
  params : List Param
  result : Option Ty
  origins : Option (List Bytes)
  needs : Option (List Path)
  fails : Option (List Path)
  contracts : List Contract
  body : Expr

inductive Item where
  | function (fn : Function)
  | constant (ty : Ty) (value : Expr)
  | alias (ty : Ty) (rule : Option Expr)
  | record (generics : List Generic) (fields : List Field)
  | enumeration (generics : List Generic) (variants : List Variant)
  | bundle (providers : List Ty)
  | test (property : Bool) (params : List Param) (condition : Option Expr) (body : Expr)

structure Decl where
  attrs : List Attribute
  vis : Visibility
  name : Path
  item : Item

inductive Top where
  | scope (path : Path)
  | decl (d : Decl)

-- A package descriptor is a separate entry point. A `Package` value
-- cannot stand in for a compilation unit or be appended to one.
inductive File where
  | module (items : List Top)
  | package (value : Expr)

end Oath.Source
