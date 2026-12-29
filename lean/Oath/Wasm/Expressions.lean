import Oath.Wasm.Fragments

namespace Oath.Wasm.Structural
set_option backward.match.sparseCases false

def extendOp (op : Nat) : List Instr := if op ≤ 0x5a then [.numeric 0xad] else []

-- Check the actual residual regions, including the loop restart copy.
-- These checks depend only on static shapes, never on a sample argument.
def Expr.ready (l : Layout) (c : Site) : Expr → List Instr → Types → Bool
  | .read x,rest,ts => l.has x && c.ready (.localGet (l.addr x)::rest) ts && c.ready rest (.i64::ts)
  | .lit n,rest,ts => c.ready (i64 n::rest) ts && c.ready rest (.i64::ts)
  | .bin k x y,rest,ts =>
    let tail := extendOp k ++ rest
    let next := Instr.numeric k::tail
    x.ready l c (y.ops l ++ next) ts && y.ready l c next (.i64::ts) &&
      c.ready tail ((if k ≤ 0x5a then .i32 else .i64)::ts) && c.ready rest (.i64::ts)
  | .choose d x y,rest,ts =>
    let last := Instr.select none::rest
    let tail := Instr.numeric 0xa7::last
    x.ready l c (y.ops l ++ d.ops l ++ tail) ts &&
      y.ready l c (d.ops l ++ tail) (.i64::ts) &&
      d.ready l c tail (.i64::.i64::ts) && c.ready last (.i32::.i64::.i64::ts) &&
      c.ready rest (.i64::ts)

def compute (k a b : Nat) : Option Nat := do
  let t := if k ≤ 0x5a then Val.i32 else Val.i64
  let some ⟨[.i64,.i64],[u]⟩ := Numeric.effect k | none
  guard (u = t)
  let .exact z := Numeric.two k (raw a).bits (raw b).bits | none
  return (word t z).bits

def Expr.eval (v : BIR.Generic.Values) : Expr → Option Nat
  | .read x => (v x).bind BIR.Generic.Datum.asWord
  | .lit n => if n < 2^64 then some n else none
  | .bin k x y => do compute k (← x.eval v) (← y.eval v)
  | .choose d x y => do
    let a ← x.eval v
    let b ← y.eval v
    let n ← d.eval v
    return if (flag (raw n).bits).bits = 0 then b else a

variable {c : Site} {ls : Locals} {fs : List Frame} {ops : List Instr} {xs : Stack}
  {k a b n : Nat} {l : Layout} {v : BIR.Generic.Values}

theorem computed (ok : compute k a b = some n) :
    let t := if k ≤ 0x5a then Val.i32 else Val.i64
    dispatch (c.atOps ls fs (.numeric k::ops) (raw b::raw a::xs)) =
      some (.tick (c.atOps ls fs ops (word t n::xs))) ∧ n < 2^t.width := by
  unfold compute at ok
  dsimp only at ok
  split at ok
  · next u eff =>
    obtain ⟨_,h,done⟩ := Option.bind_eq_some_iff.mp ok
    have eq : u = (if k ≤ 0x5a then Val.i32 else Val.i64) := by
      apply Decidable.byContradiction
      intro bad
      rw [guard,ite_eq_right bad] at h
      contradiction
    subst u
    split at done
    · next z eval =>
      cases done
      have same (t : Val) : word t (word t z).bits = word t z := by
        simp only [word,Nat.mod_mod]
      dsimp only
      rw [same]
      exact ⟨two_words eff eval,(word _ _).bounded⟩
    · contradiction
  · contradiction

theorem expr_value (e : Env c ls fs) (live : Readable l v c ls) (x : Expr)
    (ready : x.ready l c ops (types xs) = true) (eval : x.eval v = some n) :
    Leads (c.atOps ls fs (x.ops l ++ ops) xs) (c.atOps ls fs ops (raw n::xs)) ∧
      c.ready ops (.i64::types xs) = true := by
  induction x generalizing n xs ops with
  | read x =>
    obtain ⟨w,read,h⟩ := Option.bind_eq_some_iff.mp eval
    cases w <;> cases h
    obtain ⟨_,_,ty,get⟩ := live.get read
    obtain ⟨first,post⟩ := Bool.and_eq_true_iff.mp ready
    have pre := (Bool.and_eq_true_iff.mp first).2
    exact ⟨straight (ys := raw n::xs) e pre post (get_word ty get),post⟩
  | lit z =>
    rw [Expr.eval] at eval
    split at eval
    · next small =>
      cases eval
      obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp ready
      exact ⟨straight (ys := raw _::xs) e pre post (literal_word small),post⟩
    · contradiction
  | bin k x y ix iy =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp eval
    obtain ⟨b,hb,hk⟩ := Option.bind_eq_some_iff.mp rest
    simp only [Expr.ready,Bool.and_eq_true_iff] at ready
    obtain ⟨⟨⟨rx,ry⟩,mid⟩,last⟩ := ready
    obtain ⟨p,_⟩ := ix rx ha
    obtain ⟨q,before⟩ := iy (xs := raw a::xs) ry hb
    obtain ⟨d,lt⟩ := computed (c := c) (ls := ls) (fs := fs)
      (ops := extendOp k ++ ops) (xs := xs) hk
    have r : Leads _ _ := straight (xs := raw b::raw a::xs)
      (ys := word (if k ≤ 0x5a then .i32 else .i64) n::xs) e before mid d
    simp only [Expr.ops,List.append_assoc,List.singleton_append]
    refine ⟨p.thenDo (q.thenDo (r.thenDo ?_)),last⟩
    unfold extendOp at *
    split <;> rename_i test
    · simp only [ite_eq_left test] at mid lt
      have h : (flag n).bits = n := Nat.mod_eq_of_lt lt
      apply straight (op := .numeric 0xad) (xs := flag n::xs) (ys := raw n::xs) e mid last
      change some (Plan.tick (c.atOps ls fs ops (raw (flag n).bits::xs))) = _
      rw [h]
      rfl
    · exact fun h => h
  | choose cond x y ic ix iy =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp eval
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z,hz,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    simp only [Expr.ready,Bool.and_eq_true_iff,List.append_assoc] at ready
    obtain ⟨⟨⟨⟨rx,ry⟩,rc⟩,sel⟩,last⟩ := ready
    obtain ⟨p,_⟩ := ix rx ha
    obtain ⟨q,_⟩ := iy (xs := raw a::xs) ry hb
    obtain ⟨r,pre⟩ := ic (xs := raw b::raw a::xs) rc hz
    simp only [Expr.ops,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨p.thenDo (q.thenDo (r.thenDo ?_)),last⟩
    have wrap : Leads _ _ := straight (xs := raw z::raw b::raw a::xs)
      (ys := flag (raw z).bits::raw b::raw a::xs) e pre sel rfl
    apply wrap.thenDo
    apply straight (xs := flag (raw z).bits::raw b::raw a::xs)
      (ys := raw (if (flag (raw z).bits).bits = 0 then b else a)::xs) e sel last
    change some (Plan.tick (c.atOps ls fs ops
      ((if (flag (raw z).bits).bits = 0 then raw b else raw a)::xs))) = _
    split <;> rfl

end Oath.Wasm.Structural
