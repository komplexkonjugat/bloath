import Oath.Wasm.Expressions

/- Reconstruct the entry to a block using the machine's own delimiter
   splitter. Each skipped arm costs one test and one end instruction.
   The proof works for arbitrary local values and suspended callers. -/
namespace Oath.Wasm.Structural
set_option backward.match.sparseCases false

deriving instance DecidableEq for Label, Site

structure Point where
  site : Site
  ops : List Instr
  deriving DecidableEq

def Point.state (p : Point) (ls : Locals) (fs : List Frame) := p.site.atOps ls fs p.ops []

def Point.size (p : Point) := p.ops.length + (p.site.labels.map (·.after.length)).sum

def label (a : Cursor.Arms) (back : Bool) : Label :=
  ⟨[],a.after,[],if back then some ([],a.yes) else none⟩

def arm (c : Site) (a : Cursor.Arms) (back take : Bool) : Point :=
  ⟨{c with labels := label a back::c.labels},if take then a.yes else a.no⟩

def Point.inside (p : Point) (back take : Bool) : Option Point := do
  let a ← Cursor.splitArms p.ops 0 [] none
  let q := arm p.site a back take
  if q.size ≤ p.size && q.site.ready q.ops [] then some q else none

def Point.test (p : Point) (pc b k : Nat) (tail : List Instr) :=
  p.site.ty pc == some .i64 && k < 2^64 &&
  decide (p.ops = blockTest pc k ++ tail) &&
  p.site.ready p.ops [] &&
  p.site.ready (i64 k::.numeric 0x51::.branchIf .empty::tail) [.i64] &&
  p.site.ready (.numeric 0x51::.branchIf .empty::tail) [.i64,.i64] &&
  p.site.ready (.branchIf .empty::tail) [.i32] && b < 2^64

def Point.choose (p : Point) (pc b k : Nat) (tail : List Instr) : Option Point :=
  if p.test pc b k tail then (Point.mk p.site tail).inside false (b == k) else none

def Point.close (p : Point) : Option Point := do
  let [Instr.finish] := p.ops | none
  let l::ls := p.site.labels | none
  guard (l.saved.isEmpty && l.result.isEmpty)
  let q := Point.mk {p.site with labels := ls} l.after
  if q.site.ready q.ops [] then some q else none

def seek (pc b : Nat) : List Nat → Point → Option Point
  | [],_ => none
  | k::ks,p => do
    let q ← p.choose pc b k (p.ops.drop 4)
    if b = k then return q
    seek pc b ks (← q.close)

def top (m : Module) (f : Definition) : Point := ⟨⟨m,f,[]⟩,f.body.ops⟩

def header (m : Module) (f : Definition) : Option Point := do
  let p := top m f
  let .loop .empty::tail := p.ops | none
  guard (p.site.ready p.ops [])
  (Point.mk p.site tail).inside true true

variable {p q : Point} {ls : Locals} {fs : List Frame} {pc b k : Nat} {tail : List Instr}

theorem Env.move {c d : Site} (e : Env c ls fs) (f : d.fn = c.fn) (m : d.m = c.m) :
    Env d ls fs := by
  obtain ⟨_,_,_⟩ := d
  cases f; cases m
  exact ⟨e.healthy,e.fn,e.bindings,e.params,e.callers⟩

theorem inside_step {back take : Bool} (h : p.inside back take = some q) :
    ∃ a, Cursor.splitArms p.ops 0 [] none = some a ∧ q = arm p.site a back take ∧
      q.size ≤ p.size ∧ q.site.ready q.ops [] = true := by
  obtain ⟨a,ok,rest⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at rest
  split at rest
  · next valid =>
    cases rest
    exact ⟨a,ok,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1,
      (Bool.and_eq_true_iff.mp valid).2⟩
  · contradiction

theorem entered {back take : Bool} {a : Cursor.Arms}
    (split : Cursor.splitArms p.ops 0 [] none = some a) :
    Cursor.enter ⟨store p.site.m,result,p.site.frame ls p.ops [],fs⟩ .empty back take =
      some (.tick ((arm p.site a back take).state ls fs)) := by
  simp only [Cursor.enter,Module.blockSig,Site.frame,split,bind,Option.bind]
  rfl

theorem loop_head {m : Module} {f : Definition} (ok : header m f = some q) :
    q.site.fn = f ∧ q.site.m = m ∧ (top m f).site.ready (top m f).ops [] = true := by
  unfold header at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,check,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rfl,_⟩ := inside_step rest
    unfold guard at check
    split at check
    · next valid => exact ⟨rfl,rfl,valid⟩
    · contradiction
  · contradiction

theorem loop_entry {m : Module} {f : Definition} (ok : header m f = some q)
    (e : Env (top m f).site ls fs) :
    Leads ((top m f).state ls fs) (q.state ls fs) ∧ q.site.fn = f ∧ q.site.m = m := by
  unfold header at ok
  dsimp only at ok
  split at ok
  · next tail ops =>
    obtain ⟨_,check,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,split,rfl,smaller,ready⟩ := inside_step rest
    unfold guard at check
    split at check <;> try contradiction
    refine ⟨?_,rfl,rfl⟩
    intro u more
    let p := Point.mk (top m f).site tail
    have d : dispatch ((top m f).state ls fs) =
        some (.tick ((arm p.site a true true).state ls fs)) := by
      unfold Point.state
      rw [ops]
      exact entered (p := p) split
    refine .more (issuing (e.typed (xs := []) (ops := (top m f).ops) ?_)
      (Env.typed (c := (arm p.site a true true).site) (xs := []) (e.move rfl rfl) ready) rfl d) ?_ more
    · assumption
    · change (arm p.site a true true).size + _ < (top m f).size + _
      unfold Point.size at smaller ⊢
      rw [ops,List.length_cons,Nat.succ_add,Nat.succ_add]
      exact Nat.succ_le_succ (Nat.add_le_add_right smaller _)
  · contradiction

theorem branch_entry {c : Site} {n : Nat} {take : Bool}
    (choice : ((flag n).bits != 0) = take)
    (h : (Point.mk c tail).inside false take = some q)
    (e : Env c ls fs) (ready : c.ready (.branchIf .empty::tail) [.i32] = true) :
    Leads (c.atOps ls fs (.branchIf .empty::tail) [flag n]) (q.state ls fs) ∧
      q.site.fn = c.fn ∧ q.site.m = c.m ∧ q.site.ready q.ops [] = true := by
  obtain ⟨a,split,rfl,smaller,ok⟩ := inside_step h
  refine ⟨?_,rfl,rfl,ok⟩
  intro u more
  subst take
  refine .more (issuing (e.typed (xs := [flag n]) ready)
    (Env.typed (c := (arm c a false ((flag n).bits != 0)).site) (xs := []) (e.move rfl rfl) ok) rfl
    (entered (p := ⟨c,tail⟩) split)) ?_ more
  simp only [rank,Site.atOps,weight,Site.frame,List.length_cons,Nat.succ_add]
  exact Nat.succ_le_succ (Nat.add_le_add_right smaller _)

theorem close_step (ok : p.close = some q) (e : Env p.site ls fs)
    (ready : p.site.ready p.ops [] = true) :
    Leads (p.state ls fs) (q.state ls fs) ∧ q.site.fn = p.site.fn ∧ q.site.m = p.site.m := by
  obtain ⟨⟨m,f,labs⟩,code⟩ := p
  unfold Point.close at ok
  dsimp only at ok
  split at ok
  ·
    cases labs with
    | nil => contradiction
    | cons l labs =>
      obtain ⟨saved,after,out,back⟩ := l
      cases saved <;> cases out <;> try contradiction
      change (if Site.ready ⟨m,f,labs⟩ after [] then some ⟨⟨m,f,labs⟩,after⟩ else none) = some q at ok
      split at ok
      · next post =>
        cases ok
        refine ⟨?_,rfl,rfl⟩
        intro u more
        refine .more (issuing (e.typed (xs := []) ready)
          (Env.typed (c := ⟨m,f,labs⟩) (xs := []) (e.move rfl rfl) post) rfl rfl) ?_ more
        simp only [rank,Point.state,Site.atOps,weight,Site.frame,List.length_cons,List.length_nil,
          List.map_cons,List.sum_cons,Nat.succ_add,Nat.zero_add]
        exact Nat.lt_succ_self _
      · contradiction
  · contradiction

theorem test_step (ok : p.choose pc b k tail = some q) (e : Env p.site ls fs)
    (slot : p.site.get ls pc = some (raw b)) :
    Leads (p.state ls fs) (q.state ls fs) ∧ q.site.fn = p.site.fn ∧ q.site.m = p.site.m ∧
      q.site.ready q.ops [] = true := by
  unfold Point.choose at ok
  split at ok
  · next valid =>
    simp only [Point.test,Bool.and_eq_true_iff,decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨ty,small⟩,eq⟩,first⟩,a⟩,bpre⟩,c⟩,bound⟩ := valid
    rw [eq] at first
    let m := (b == k).toNat
    have cmp : Numeric.two 0x51 (raw b).bits (raw k).bits = .exact m := by
      rw [show (raw b).bits = b from Nat.mod_eq_of_lt bound,
        show (raw k).bits = k from Nat.mod_eq_of_lt small]
      rfl
    have matchPC : ((flag m).bits != 0) = (b == k) := by
      unfold m
      cases b == k <;> rfl
    obtain ⟨last,h⟩ := branch_entry matchPC ok e c
    refine ⟨?_,h⟩
    unfold Point.state
    rw [eq]
    have addr : p.site.ty pc = some .i64 := by
      cases h : p.site.ty pc with
      | none => rw [h] at ty; contradiction
      | some t => rw [h] at ty; cases t <;> first | rfl | contradiction
    have get : Leads _ _ := straight (xs := []) (ys := [raw b]) (op := .localGet pc)
      e first a (get_word addr slot)
    have lit : Leads _ _ := straight (xs := [raw b]) (ys := [raw k,raw b])
      e a bpre (literal_word small)
    have compare : Leads _ _ := straight (xs := [raw k,raw b]) (ys := [flag m])
      e bpre c (two_words rfl cmp)
    intro u h
    exact get (lit (compare (last h)))
  · contradiction

theorem dispatch_pc {blocks : List Nat} (ok : seek pc b blocks p = some q)
    (e : Env p.site ls fs) (slot : p.site.get ls pc = some (raw b)) :
    Leads (p.state ls fs) (q.state ls fs) ∧ q.site.fn = p.site.fn ∧ q.site.m = p.site.m := by
  induction blocks generalizing p with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨a,choice,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨go,f,m,ready⟩ := test_step choice e slot
    split at rest
    · cases rest; exact ⟨go,f,m⟩
    · obtain ⟨u,closed,after⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨back,g,n⟩ := close_step closed (e.move f m) ready
      have fn := g.trans f
      have modEq := n.trans m
      have read := (Site.get_move fn ls pc).trans slot
      obtain ⟨finish,r,s⟩ := ih after (e.move fn modEq) read
      exact ⟨go.thenDo (back.thenDo finish),r.trans fn,s.trans modEq⟩

end Oath.Wasm.Structural
