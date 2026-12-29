import Oath.Wasm.Linear.Trap

namespace Oath.Wasm.Structural.Linear
set_option backward.match.sparseCases false

variable {p q : Point} {ls : Locals} {fs : List Frame} {pc b k n : Nat}
  {tail : List Instr} {c : Site} {r : Ram} {back take : Bool}

theorem enter {a : Cursor.Arms} (split : Cursor.splitArms p.ops 0 [] none = some a) :
    Cursor.enter ⟨r.install p.site.m,result,p.site.frame ls p.ops [],fs⟩ .empty back take =
      some (.tick (r.atPoint (arm p.site a back take) ls fs)) := by
  simp only [Cursor.enter,Module.blockSig,Site.frame,split,bind,Option.bind]
  rfl

theorem branch (choice : ((flag n).bits != 0) = take)
    (h : (Point.mk c tail).inside false take = some q)
    (env : Context c r ls fs) (ready : c.ready (.branchIf .empty::tail) [.i32]) :
    Leads (r.run c ls fs (.branchIf .empty::tail) [flag n]) (r.atPoint q ls fs) ∧
      q.site.fn = c.fn ∧ q.site.m = c.m ∧ q.site.ready q.ops [] := by
  obtain ⟨a,split,rfl,smaller,ok⟩ := inside_step h
  refine ⟨?_,rfl,rfl,ok⟩
  intro u more
  subst take
  refine .more (issuing (env.typed (xs := [flag n]) ready)
    (Context.typed (c := (arm c a false ((flag n).bits != 0)).site) (xs := []) (env.move rfl rfl) ok)
    rfl (enter (p := ⟨c,tail⟩) split)) ?_ more
  simp only [rank,Ram.run,weight,Site.frame,List.length_cons,Nat.succ_add]
  exact Nat.succ_le_succ (Nat.add_le_add_right smaller _)

theorem close (ok : p.close = some q) (env : Context p.site r ls fs)
    (ready : p.site.ready p.ops []) :
    Leads (r.atPoint p ls fs) (r.atPoint q ls fs) ∧ q.site.fn = p.site.fn ∧ q.site.m = p.site.m := by
  obtain ⟨⟨m,f,labs⟩,code⟩ := p
  cases code with
  | nil => contradiction
  | cons op rest =>
    cases op <;> try contradiction
    cases rest <;> try contradiction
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
        refine .more (issuing (env.typed (xs := []) ready)
          (Context.typed (c := ⟨m,f,labs⟩) (xs := []) (env.move rfl rfl) post) rfl rfl) ?_ more
        simp only [rank,Ram.atPoint,Ram.run,weight,Site.frame,List.length_cons,List.length_nil,
          List.map_cons,List.sum_cons,Nat.succ_add,Nat.zero_add]
        exact Nat.lt_succ_self _
      · contradiction

def passes (c : Site) (tail rest : List Instr) :=
  (Point.mk c tail).inside false false |>.any fun q => decide (q.close = some ⟨c,rest⟩)

theorem pass (env : Context c r ls fs) (pre : c.ready (.branchIf .empty::tail) [.i32])
    (ok : passes c tail rest) :
    Leads (r.run c ls fs (.branchIf .empty::tail) [flag 0]) (r.run c ls fs rest []) := by
  obtain ⟨q,inside,closed⟩ := any_some ok
  obtain ⟨first,fn,m,typed⟩ := branch (n := 0) rfl inside env pre
  obtain ⟨last,_⟩ := close (of_decide_eq_true closed) (env.move fn m) typed
  exact first.thenDo last

theorem choose (ok : p.choose pc b k tail = some q) (e : Context p.site r ls fs)
    (slot : p.site.get ls pc = some (raw b)) :
    Leads (r.atPoint p ls fs) (r.atPoint q ls fs) ∧ q.site.fn = p.site.fn ∧
      q.site.m = p.site.m ∧ q.site.ready q.ops [] := by
  unfold Point.choose at ok
  split at ok
  · next valid =>
    simp only [Point.test,Bool.and_eq_true_iff,decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨ty,small⟩,eq⟩,first⟩,a⟩,bpre⟩,pre⟩,bound⟩ := valid
    rw [eq] at first
    have addr : p.site.ty pc = some .i64 := by
      cases h : p.site.ty pc with
      | none => rw [h] at ty; contradiction
      | some t => rw [h] at ty; cases t <;> first | rfl | contradiction
    have cmp : Numeric.two 0x51 (raw b).bits (raw k).bits = .exact (b == k).toNat := by
      rw [raw_bits bound,raw_bits small]; rfl
    have matchPC : ((flag (b == k).toNat).bits != 0) = (b == k) := by cases b == k <;> rfl
    obtain ⟨last,h⟩ := branch matchPC ok e pre
    have path : Flow p.site r ls []
        [(.localGet pc,[]),(i64 k,[.i64]),(.numeric 0x51,[.i64,.i64])] r ls [flag (b == k).toNat] :=
      ((Flow.get addr slot).seq (.lit small)).seq (.two rfl cmp)
    obtain ⟨_,_,go⟩ := path.run e (rest := .branchIf .empty::tail)
      (Bool.and_eq_true_iff.mpr ⟨first,Bool.and_eq_true_iff.mpr
        ⟨a,Bool.and_eq_true_iff.mpr ⟨bpre,rfl⟩⟩⟩) pre
    unfold Ram.atPoint
    rw [eq]
    exact ⟨go.thenDo last,h⟩
  · contradiction

theorem route {blocks : List Nat} (ok : seek pc b blocks p = some q)
    (e : Context p.site r ls fs) (slot : p.site.get ls pc = some (raw b)) :
    Leads (r.atPoint p ls fs) (r.atPoint q ls fs) ∧ q.site.fn = p.site.fn ∧ q.site.m = p.site.m := by
  induction blocks generalizing p with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨a,choice,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨go,f,m,ready⟩ := choose choice e slot
    split at rest
    · cases rest; exact ⟨go,f,m⟩
    · obtain ⟨u,closed,after⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨back,g,n⟩ := close closed (e.move f m) ready
      have fn := g.trans f
      have modEq := n.trans m
      have read := (Site.get_move fn ls pc).trans slot
      obtain ⟨finish,r,s⟩ := ih after (e.move fn modEq) read
      exact ⟨go.thenDo (back.thenDo finish),r.trans fn,s.trans modEq⟩

theorem restart (target : jumpTarget c = some p) :
    dispatch (r.run c ls fs (.br 1::tail) []) = some (.tick (r.atPoint p ls fs)) := by
  obtain ⟨m,fn,labs⟩ := c
  cases labs with
  | nil => contradiction
  | cons _ ls =>
    cases ls with
    | nil => contradiction
    | cons loop ls =>
      cases ls <;> try contradiction
      obtain ⟨_,_,_,back⟩ := loop
      cases back with
      | none => contradiction
      | some pair =>
        obtain ⟨ts,ops⟩ := pair
        cases ts <;> try contradiction
        cases target; rfl

end Oath.Wasm.Structural.Linear
