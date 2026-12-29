import Oath.BIR.EntryDenial
import Oath.BIR.Validate

/- Connect the checked graph and entry selection to the complete batch.
   The command supplies the same bytes to both validators. Transport the
   resulting closed executions to each measured release independently. -/
namespace Oath.BIR
open Generic
set_option backward.match.sparseCases false

-- Projecting the result of a wire reader preserves its failure and
-- precise remainder. In particular no projection accepts a trailing byte.
theorem Generic.project_read (reader : Wire.Read α) (f : α → β) (bs : List Nat) :
    ((f <$> reader).run bs) = (reader.run bs).map (fun (a,rest) => (f a,rest)) := by
  simp only [StateT.run,Functor.map,StateT.map]
  cases reader bs <;> rfl

theorem Generic.project_exact (reader : Wire.Read α) (f : α → β) (bs : List Nat) (limit : Nat) :
    Wire.readExact limit (f <$> reader) bs = (Wire.readExact limit reader bs).map f := by
  unfold Wire.readExact
  rw [project_read]
  by_cases h : bs.length ≤ limit
  · simp only [h,guard,ite_true,pure,bind,Option.bind_some]
    cases reader.run bs with
    | none => rfl
    | some row => obtain ⟨_,rest⟩ := row; cases rest <;> rfl
  · simp only [guard,h,ite_false]; rfl

theorem Generic.guard_passed (ok : checked s m o c .checked = .tick (.run t) u) :
    Precondition c s m ∧ checked s m o c .proved = checked s m o c .checked := by
  have pre : Precondition c s m := by
    cases ev : c.eval s m with
    | none => cases c <;> simp [checked,checked.resolve,ev,finish] at ok
    | some result =>
      cases result with
      | ok v => exact ⟨v,ev⟩
      | error => simp [checked,checked.resolve,ev,finish] at ok
  exact ⟨pre,replacement pre o⟩

namespace Generic.Batch

structure Edit (p : Code) (rows : List Request) (src dst : List Nat) : Prop where
  read : ∃ a, V31.decode src = some a ∧ p = a.code ∧
    V31.decode dst = some (candidate a rows) ∧ Exact a rows src dst

theorem edit (old : V31.decodeModule src = some m) (ok : validate rows src dst = true) :
    Edit m.image.code rows src dst := by
  obtain ⟨a,hs,hd,exact⟩ := validated ok
  rw [V31.decode,old,Option.map_some] at hs
  cases hs
  exact ⟨m.image,by rw [V31.decode,old]; rfl,rfl,hd,exact⟩

structure ViewChange (p q : Immutable.Image) (rows : List Request) (src dst : List Nat) : Prop where
  original : Immutable.decode src = some p
  candidate : Immutable.decode dst = some q
  signature : q.main = p.main
  helpers : q.leaves = p.leaves
  code : q.code = rewrite p.code (sites rows)
  bytes : Edit p.code rows src dst

theorem viewEdit (old : Immutable.decode src = some p) (ok : validate rows src dst = true)
    (same : Validate.viewInterface src dst = true) :
    ∃ q, ViewChange p q rows src dst := by
  rw [Validate.viewInterface,old,Option.any_some] at same
  obtain ⟨q,new,shape⟩ := (Option.any_eq_true ..).mp same
  obtain ⟨main,leaves⟩ := of_decide_eq_true shape
  obtain ⟨m,read,_,eq⟩ := Immutable.decoded old
  obtain ⟨n,after,_,eq'⟩ := Immutable.decoded new
  have bytes := edit read ok
  refine ⟨q,old,new,main,leaves,?_,by rw [eq]; exact bytes⟩
  obtain ⟨⟨a,_,code,linked,_⟩⟩ := bytes
  rw [V31.decode,after,Option.map_some] at linked
  rw [eq,eq',code]
  exact congrArg V31.Image.code (Option.some.inj linked)

theorem Edit.nonidentity (h : Edit p rows src dst) (mem : row ∈ rows) :
    src ≠ dst ∧ p ≠ rewrite p (sites rows) := by
  obtain ⟨⟨a,_,rfl,_,bytes⟩⟩ := h
  obtain ⟨_,i,_,hit,coords,_⟩ := bytes.located row mem
  obtain ⟨_,_,_,_,_,_,op,_,_,fields,_⟩ := coords
  constructor
  · cases e : row.fields with
    | nil =>
      rw [e] at fields
      cases chk : row.check <;> simp [chk,Check.roles] at fields
    | cons s rest =>
      have ne := bytes.changed mem s (by rw [e]; exact .head _)
      exact fun eq => ne (by rw [eq])
  · intro same
    have change := fetch_rewrite a.code (sites rows) row.site
    rw [← same,hit,Option.map_some] at change
    have bad := congrArg Instruction.action (Option.some.inj change)
    have active : row.site ∈ sites rows := List.mem_map_of_mem mem
    simp [select,active,promote,op] at bad

structure Preserves (p : Code) (rows : List Request) (entry : Config) (v : Datum) : Prop where
  original : Execution p entry (.returned v)
  candidate : Execution (rewrite p (sites rows)) entry (.returned v)
  guards : Authorized p rows entry
  same : Equivalent p (rewrite p (sites rows)) entry

theorem Edit.preserve (h : Edit p rows src dst) (run : Execution p entry (.returned v)) :
    Preserves p rows entry v := by
  obtain ⟨⟨_,_,rfl,_,bytes⟩⟩ := h
  have safe := run.safe (sites rows)
  have eq := simultaneous safe
  exact ⟨run,run.transport eq.packets,bytes.authorized safe,eq⟩

theorem Preserves.excludes_gap (h : Preserves p rows entry v)
    (gap : Reachable (rewrite p (sites rows)) entry (.stop z (.proofGap site),w)) : False := by
  have bad := h.candidate.unique gap
  contradiction

theorem uncovered {entry : α → Prop} {allowed : α → Bool} (actual : entry x) (bad : allowed x = false) :
    ¬ (∀ y, entry y → allowed y = true) :=
  fun h => Bool.noConfusion (bad.symm.trans (h x actual))

def SameDenial (p : Code) (rows : List Request) (entry : Config) :=
  let q := rewrite p (sites rows)
  (∃ o, Execution p entry (.trap 4 o) ∧ Execution q entry (.trap 4 o)) ∧
  ∀ s w, (Reachable p entry (.run s,w) ∨ Reachable q entry (.run s,w)) → point s ∉ sites rows

theorem Edit.denial (h : Edit p rows src dst) (run : Recursion.Rejects p entry) :
    SameDenial p rows entry := by
  obtain ⟨⟨m,_,rfl,_,bytes⟩⟩ := h
  obtain ⟨⟨o,fin⟩,quiet⟩ := run
  have away {s w} (seen : Reachable m.code entry (.run s,w)) : point s ∉ sites rows := by
    intro active
    obtain ⟨row,mem,coord⟩ := List.mem_map.mp active
    obtain ⟨_,i,_,hit,info,_⟩ := bytes.located row mem
    rw [coord] at hit
    exact quiet s w seen i hit _ _ info.2.2.2.2.2.2.1
  have safe : Safe m.code (sites rows) entry := by
    rintro k mem s w ⟨seen,rfl⟩
    exact False.elim (away seen mem)
  have eq := simultaneous safe
  exact ⟨⟨o,fin,fin.transport eq.packets⟩,fun _ _ visit => away (visit.elim id (eq.visits _).mp)⟩

end Generic.Batch

namespace Public
open Generic.Batch

theorem scalarEdit {c : Generic.Scalar.Bounded} (ok : checkGraph fuel g = true)
    (selected : scalarReady g roles = true) (accepted : c.verify src g budget = true)
    (change : Batch.validate rows src dst = true) :
    ∃ p l d f, V31.decodeModule src = some p ∧ Recursion.Side.signatureAt p c.name = some l ∧
      Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate d f p l ∧
      Batch.Edit p.image.code rows src dst ∧ ∀ x, d x = true →
        Preserves p.image.code rows (Generic.Scalar.start l (Generic.Scalar.Bounded.inputs x) .frozen) (.word (f x)) := by
  obtain ⟨p,l,d,f,read,sig,pub,good⟩ := scalar ok selected accepted
  have bytes := edit read change
  exact ⟨p,l,d,f,read,sig,pub,good,bytes,fun x yes => bytes.preserve (good.point x yes).2⟩

theorem viewEdit {c : Immutable.Spec} (ok : checkGraph fuel g = true)
    (selected : viewReady g roles c = true) (accepted : c.validate req src g = true)
    (change : Batch.validate rows src dst = true) (same : Validate.viewInterface src dst = true) :
    ∃ p q s, View (definitionAt (Graph.statements g)) c s ∧
      c.Adequate req s p ∧ Batch.ViewChange p q rows src dst ∧
      ∀ xs, xs.map Immutable.Arg.ty = c.params → s.safe xs = true →
        ∃ n, Preserves p.code rows (Immutable.start xs) (.word n) ∧ s.post xs n := by
  obtain ⟨p,s,read,pub,good⟩ := view ok selected accepted
  obtain ⟨q,edit⟩ := Batch.viewEdit read change same
  refine ⟨p,q,s,pub,good,edit,?_⟩
  intro xs ty yes
  obtain ⟨n,run,post⟩ := good.point xs ty yes
  exact ⟨n,edit.bytes.preserve run,post⟩

theorem totalEdit (ok : checkGraph fuel g = true) (accepted : Immutable.Total.validate req src g = true)
    (change : Batch.validate rows src dst = true) (same : Validate.viewInterface src dst = true) :
    ∃ p q, Immutable.Total.Adequate req p ∧
      Batch.ViewChange p q rows src dst ∧ ∀ xs, Immutable.Total.eligible p xs →
        ∃ n, Preserves p.code rows (Immutable.start xs) (.word n) := by
  obtain ⟨p,read,good⟩ := checked_immutable_total ok accepted
  obtain ⟨q,edit⟩ := Batch.viewEdit read change same
  refine ⟨p,q,good,edit,?_⟩
  intro xs valid
  obtain ⟨n,run⟩ := good.all xs valid
  exact ⟨n,edit.bytes.preserve run⟩

end Public

namespace Validate
open Generic.Recursion

-- Coordinates come from the selected entry of the decoded module. The
-- batch reader checks the corresponding frame bounds and literal bytes.
theorem requested (hit : request m k = some row) :
    row.site = k ∧ k.definition = m.entry ∧ enabled m.abi row.check = true ∧
      ∃ i, fetch m.image.code k = some i ∧ i.action = .guard row.check .checked ∧
        i.frame = row.frame ∧ i.origin = row.origin ∧ i.fields = row.fields := by
  obtain ⟨_,entry,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at entry
  cases atSite : fetch m.image.code k with
  | none => rw [atSite] at rest; contradiction
  | some i =>
    rw [atSite] at rest
    dsimp only at rest
    cases action : i.action <;> rw [action] at rest <;> try contradiction
    rename_i check bounds
    cases bounds <;> try contradiction
    obtain ⟨_,yes,eq⟩ := Option.bind_eq_some_iff.mp rest
    simp [guard] at yes
    cases eq
    exact ⟨rfl,entry,yes,i,rfl,action,rfl,rfl,rfl⟩

theorem covers {c : Reference.Request} (full : coversExport c p budget = true)
    (sig : Side.signatureAt p c.implementation = some l)
    (shape : l.params.map Prod.snd = [c.input])
    (edit : Batch.Edit p.image.code rows src dst) (word : x < 2^c.input.width)
    (out : c.interval.inside x = false) :
    Batch.SameDenial p.image.code rows (Scalar.start l (Scalar.Bounded.inputs x) .frozen) := by
  simp only [coversExport,Bool.and_eq_true,bne_iff_ne] at full
  obtain ⟨⟨⟨one,_⟩,unsigned⟩,full⟩ := full
  obtain ⟨a,sel,front⟩ := (Option.any_eq_true ..).mp full
  cases Option.some.inj ((Side.selected_signature sel).symm.trans sig)
  have small : x < 2^c.input.bits := by rw [Ty.bits,ite_eq_right unsigned]; exact word
  apply edit.denial
  apply Side.rejected (Side.selected sel) (Nat.eq_of_beq_eq_true one) _ (Prefix.outside front small out)
  rw [shape]
  intro i t slot
  cases i with
  | zero => cases slot; exact small
  | succ => contradiction

theorem directEdit {c : Reference.Request} (ok : checkGraph fuel g = true)
    (accepted : validateRecursiveReference c ref src budget g = true)
    (change : Batch.validate rows src dst = true) :
    ∃ p q l r, V31.decodeModule ref = some p ∧ V31.decodeModule src = some q ∧
      Side.signatureAt p c.reference = some l ∧ Side.signatureAt q c.implementation = some r ∧
      Direct.Adequate c p q l r ∧ Batch.Edit q.image.code rows src dst ∧
      (∀ x, c.interval.inside x = true → ∃ n,
        Execution p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .frozen) (.returned (.word n)) ∧
        Batch.Preserves q.image.code rows (Scalar.start r (Scalar.Bounded.inputs x) .frozen) (.word n)) ∧
      (coversExport c q budget = true → ∀ x, x < 2^c.input.width → c.interval.inside x = false →
        Batch.SameDenial q.image.code rows (Scalar.start r (Scalar.Bounded.inputs x) .frozen)) := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  obtain ⟨a,first,more⟩ := (Option.any_eq_true ..).mp accepted
  obtain ⟨b,second,pass⟩ := (Option.any_eq_true ..).mp more
  obtain ⟨p,hp,left⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨q,hq,right⟩ := Option.bind_eq_some_iff.mp second
  have good := Direct.accepted c (checked_interface d) (Side.selected left) (Side.selected right) pass
  have bytes := Batch.edit hq change
  have sig := Side.selected_signature right
  refine ⟨p,q,_,_,hp,hq,Side.selected_signature left,sig,good,bytes,?_,?_⟩
  · intro x inside
    obtain ⟨n,run,original⟩ := (good.point x inside).2
    exact ⟨n,run,bytes.preserve original⟩
  · exact fun full _ => covers full sig good.signature.2.2.2.1 bytes

end Validate

namespace Opt.Release
variable {r : Roster} {rows : List Batch.Request} {a b : V31.Module}

-- Discard only the absolute byte positions. In particular the caller
-- stack, trap origin and all intermediate states survive relocation.
theorem relative_execution (same : Immutable.relative p = Immutable.relative q)
    (run : Execution p entry e) : Execution q entry e := by
  apply run.transport
  intro i _
  rw [← Immutable.dispatch_relative q,← same,Immutable.dispatch_relative]

theorem Bound.scalar (link : Bound r host arch rows src dst before after a b)
    {c : Scalar.Bounded} {f : Nat → Nat} (good : c.Adequate d f a l) :
    c.Adequate d f b l := by
  have point (x) (yes : d x = true) : Scalar.Bounded.Returns b l x (f x) :=
    ⟨(good.point x yes).1,relative_execution link.linked.relative (good.point x yes).2⟩
  exact ⟨good.signature,point,good.admitted.1,point _ good.admitted.1⟩

theorem Bound.direct (link : Bound r host arch rows src dst before after a b)
    (good : Recursion.Direct.Adequate c p a l u) :
    Recursion.Direct.Adequate c p b l u := by
  have point (x) (yes : c.interval.inside x = true) :
      x < 2^c.input.bits ∧ Recursion.Direct.Agree p b l u x := by
    obtain ⟨small,n,ref,impl⟩ := good.point x yes
    exact ⟨small,n,ref,relative_execution link.linked.relative impl⟩
  exact ⟨good.signature,point,good.outside,good.admitted.1,(point _ good.admitted.1).2⟩

theorem Bound.views (link : Bound r host arch rows src dst before after a b)
    (read : Immutable.decode src = some p)
    (views : Validate.viewLink src dst before after = true) :
    ∃ q u v, Immutable.decode dst = some q ∧ p.key = u.key ∧ q.key = v.key ∧
      Batch.ViewChange u v (rows.map (relocate b.image)) before after := by
  rw [Validate.viewLink,read,Option.any_some] at views
  obtain ⟨q,new,views⟩ := (Option.any_eq_true ..).mp views
  obtain ⟨u,first,views⟩ := (Option.any_eq_true ..).mp views
  obtain ⟨v,last,views⟩ := (Option.any_eq_true ..).mp views
  obtain ⟨x,y,sig,leaves⟩ := of_decide_eq_true views
  have same : Validate.viewInterface before after = true := by
    rw [Validate.viewInterface,first,Option.any_some,last,Option.any_some]
    exact decide_eq_true ⟨sig,leaves⟩
  obtain ⟨_,change⟩ := Batch.viewEdit first link.relocated same
  cases Option.some.inj (change.candidate.symm.trans last)
  exact ⟨q,u,_,new,x,y,change⟩

theorem Bound.preserve (link : Bound r host arch rows src dst before after a b)
    (run : Execution a.image.code entry (.returned v)) :
    Batch.Edit b.image.code (rows.map (relocate b.image)) before after ∧
    Batch.Preserves a.image.code rows entry v ∧
    Batch.Preserves b.image.code (rows.map (relocate b.image)) entry v := by
  have bytes := Batch.edit link.release link.relocated
  exact ⟨bytes,(Batch.edit link.source link.checked).preserve run,
    bytes.preserve (relative_execution link.linked.relative run)⟩

theorem Bound.denial (link : Bound r host arch rows src dst before after a b)
    (run : Batch.SameDenial a.image.code rows entry) :
    Batch.SameDenial b.image.code (rows.map (relocate b.image)) entry ∧
    ∃ o, Execution a.image.code entry (.trap 4 o) ∧ Execution b.image.code entry (.trap 4 o) := by
  obtain ⟨⟨o,fin,old⟩,away⟩ := run
  have same := link.linked.relative
  obtain ⟨u,v,du,dv,next⟩ := link.candidates
  have change {p q : V31.Module} {rs : List Batch.Request} {x y : Bytes}
      (hp : V31.decodeModule x = some p) (hq : V31.decodeModule y = some q)
      (ok : Batch.validate rs x y) : q.image.code = Generic.rewrite p.image.code (Batch.sites rs) := by
    obtain ⟨_,source,dest,_⟩ := Batch.validated ok
    rw [V31.decode,hp,Option.map_some] at source
    cases source
    rw [V31.decode,hq,Option.map_some] at dest
    exact congrArg V31.Image.code (Option.some.inj dest)
  have edited := next.relative
  rw [change link.source du link.checked,change link.release dv link.relocated] at edited
  have moved := relative_execution same fin
  refine ⟨⟨⟨o,moved,relative_execution edited old⟩,?_⟩,o,fin,moved⟩
  intro s w visit
  have back {p q : Code} (eq : Immutable.relative p = Immutable.relative q)
      (seen : Reachable q entry (.run s,w)) : Reachable p entry (.run s,w) :=
    Visits.fixed (((relative_wide (policy := some Policy.fixed) eq).visits _).mp (Visits.packet seen _))
  have miss := away s w (visit.imp (back same) (back edited))
  simpa only [Batch.sites,List.map_map,Function.comp_def,relocate] using miss

end Opt.Release

end Oath.BIR
