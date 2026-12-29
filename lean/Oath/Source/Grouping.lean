import Oath.Source.Exact

/- Project only the constructors needed for the closed precedence
   examples. The round trip below upgrades a successful comparison to
   equality of the complete expression, without comparing token offsets. -/
namespace Oath.Source
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private inductive Tree where
  | name (n : Bytes)
  | lit (n : Bytes)
  | bin (op : Bytes) (l r : Tree)
  deriving DecidableEq

private def tree : Expr → Option Tree
  | .name n => some (.name n)
  | .literal v => some (.lit v)
  | .binary op x y => do return .bin op (← tree x) (← tree y)
  | _ => none

private def embed : Tree → Expr
  | .name n => .name n
  | .lit v => .literal v
  | .bin op l r => .binary op (embed l) (embed r)

private theorem tree_exact {x : Expr} {t : Tree} (h : tree x = some t) : x = embed t := by
  induction t generalizing x with
  | name n =>
    cases x <;> simp only [tree, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      reduceCtorEq, Tree.name.injEq, exists_false, and_false] at h
    subst n
    rfl
  | lit n =>
    cases x <;> simp only [tree, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      reduceCtorEq, Tree.lit.injEq, exists_false, and_false] at h
    subst n
    rfl
  | bin op l r left right =>
    cases x <;> simp only [tree, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      reduceCtorEq, Tree.bin.injEq] at h
    obtain ⟨_,hx,_,hy,rfl,rfl,rfl⟩ := h
    rw [left hx,right hy]
    rfl

private theorem parsed (t : Tree) {b : Bytes} (h : (parseExpr b).bind tree = some t) :
    parseExpr b = some (embed t) := by
  obtain ⟨e,he,ht⟩ := Option.bind_eq_some_iff.mp h
  rw [he,tree_exact ht]

private def lo := Tree.name (bytes "lo")
private def hi := Tree.name (bytes "hi")
private def diff := Tree.bin (bytes "-") hi lo

theorem midpoint :
    parseExpr (bytes "lo + (hi - lo) / 2") = some (.binary (bytes "+") (.name (bytes "lo"))
      (.binary (bytes "/") (.binary (bytes "-") (.name (bytes "hi")) (.name (bytes "lo")))
        (.literal (bytes "2")))) := by
  apply parsed (.bin (bytes "+") lo (.bin (bytes "/") diff (.lit (bytes "2"))))
  decide +kernel

theorem naive :
    parseExpr (bytes "(lo + hi) / 2") = some (.binary (bytes "/")
      (.binary (bytes "+") (.name (bytes "lo")) (.name (bytes "hi"))) (.literal (bytes "2"))) := by
  apply parsed (.bin (bytes "/") (.bin (bytes "+") lo hi) (.lit (bytes "2")))
  decide +kernel

theorem shift :
    parseExpr (bytes "lo + (hi - lo) >> 1") = some (.binary (bytes ">>")
      (.binary (bytes "+") (.name (bytes "lo"))
        (.binary (bytes "-") (.name (bytes "hi")) (.name (bytes "lo")))) (.literal (bytes "1"))) := by
  apply parsed (.bin (bytes ">>") (.bin (bytes "+") lo diff) (.lit (bytes "1")))
  decide +kernel

theorem grouped_shift :
    parseExpr (bytes "lo + ((hi - lo) >> 1)") = some (.binary (bytes "+") (.name (bytes "lo"))
      (.binary (bytes ">>") (.binary (bytes "-") (.name (bytes "hi")) (.name (bytes "lo")))
        (.literal (bytes "1")))) := by
  apply parsed (.bin (bytes "+") lo (.bin (bytes ">>") diff (.lit (bytes "1"))))
  decide +kernel

theorem left_associative :
    parseExpr (bytes "hi - lo - 1") = some (.binary (bytes "-")
      (.binary (bytes "-") (.name (bytes "hi")) (.name (bytes "lo"))) (.literal (bytes "1"))) := by
  apply parsed (.bin (bytes "-") diff (.lit (bytes "1")))
  decide +kernel

-- `is` takes a pattern and binds above conjunction, below equality.
private def testShape : Option Expr → Option (List Bytes)
  | some (.binary outer (.test (.binary inner (.name a) (.name b)) .wild) (.name c)) =>
    some [outer,inner,a,b,c]
  | _ => none

theorem is_precedence :
    testShape (parseExpr (bytes "a == b is _ && c")) =
      some (["&&","==","a","b","c"].map bytes) := by decide +kernel

private def viewArrow : Option Ty → Option (Bytes × Bytes)
  | some (.arrow (.view (.named [a] [])) (.named [b] [])) => some (a,b)
  | _ => none

theorem view_precedence :
    viewArrow ((lex (bytes "view A -> B")).bind (complete Reader.ty)) =
      some (bytes "A", bytes "B") := by decide +kernel

-- The final block executes independently of the branch or loop.
theorem variant_blocks :
    (parseExpr (bytes "{ if x is .A {}\n{ 1u32 } }") matches
      some (.block [.branch (.test _ (.variant _ [])) (.block []) none,.block [.literal _]])) = true ∧
    (parseExpr (bytes "{ while x is .A {}\n{ 1u32 } }") matches
      some (.block [.whileLoop (.test _ (.variant _ [])) (.block []),.block [.literal _]])) = true ∧
    (parseExpr (bytes "{ if x is .A\n{ a }\n{ 1u32 } }") matches
      some (.block [.branch (.test _ (.variant _ [])) (.block [.name _]) none,.block [.literal _]])) =
        true := by decide +kernel

end Oath.Source
