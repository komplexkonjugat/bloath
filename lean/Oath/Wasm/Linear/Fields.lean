import Oath.Wasm.Linear.Init

/- A product occupies a private span of eight-byte cells. The first
   cell carries the discriminant. Nominal identity and active variant
   are checked by the BIR projection before using the field equation. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Datum Form sliceWord World Instruction execute gather projectField updateField)
set_option backward.match.sparseCases false

variable {g : Image} {l : Layout} {c : Site} {ls : Locals} {r : Ram} {cmd : Cmd}
  {s : BIR.Generic.State} {w : World} {row : Instruction} {x y : Loc} {take : Bool}
  {i z n off cap dst slot src : Nat} {xs vs : List Nat} {f form : Form} {a : Datum}

theorem copy_effect (h : Row g l c r ls s w row) (act : row.action = .copy x y take)
    (low : memoryCmd (g.plan l) l row.action = some cmd) : Effect g l c r ls s w row cmd := by
  rw [act] at low
  obtain ⟨test,eq⟩ := guarded low
  cases eq
  obtain ⟨both,obj⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨dst,same⟩ := Bool.and_eq_true_iff.mp both
  have ty := of_decide_eq_true same
  cases hit : s.frame.get y with
  | none => exact False.elim (h.ok.supported (by simp only [execute,act,hit]))
  | some datum =>
    let d := g.plan l
    let len := (d.kind l y).bytes
    have room := h.window.bound (l := l) x
    rw [ty] at room
    have move : ∃ u, Flow c r ls [] (if len = 0 then [] else copyOps
        (d.offset l x) (d.offset l y) len) {r with mem := u} ls [] ∧
        Copy r.mem u (r.sp+d.offset l x) (r.sp+d.offset l y) len := by
      split
      · next zero =>
        exact ⟨r.mem,.nil,.refl ..,fun _ lt => False.elim (Nat.not_lt_zero _ (zero ▸ lt))⟩
      · next ne =>
        obtain ⟨u,copy⟩ := can_copy room (h.window.bound y)
        exact ⟨u,.copy (Nat.pos_of_ne_zero ne) (h.window.small y) copy,copied copy⟩
    obtain ⟨u,flow,transfer⟩ := move
    refine h.done (t := s.write x datum (if take then some y else none))
      (by simp only [execute,act,hit]) (h.object dst flow ?_ ?_)
    · rw [ty]; exact transfer.toPatch
    · rw [ty]
      have data := (h.live _ _ hit).2
      unfold len d at transfer
      generalize (g.plan l).kind l y = kind at data transfer room obj ⊢
      cases data with
      | scalar | view => contradiction
      | owned cells => exact .owned (cells.move transfer room (Nat.le_refl _))
      | fields le cells =>
        exact .fields le (cells.move transfer room (Nat.mul_le_mul_left 8 (Nat.succ_le_succ le)))

theorem make_effect (h : Row g l c r ls s w row) (act : row.action = .make dst form xs)
    (ty : (g.plan l).kind l (.reg dst) = .fields cap) (mem : l.has (.reg dst))
    (fits : xs.length ≤ cap) (small : tag form < 2^64)
    (all : xs.all fun j => Scalar (g.plan l) l (.reg j)) :
    let off := (g.plan l).offset l (.reg dst)
    Effect g l c r ls s w row (.next (saveTag off (tag form) ++
      saveList (off+8) .wide (regList (g.plan l) l xs))) := by
  intro off
  cases value : gather s xs with
  | none => exact False.elim (h.ok.supported (by simp only [execute,act,value]))
  | some ds =>
    obtain ⟨vs,rfl,args⟩ := gather_words h value all
    have len : (regList (g.plan l) l xs).length = vs.length := by
      generalize regList (g.plan l) l xs = ids at args ⊢
      clear value
      induction args with
      | nil => rfl
      | cons _ _ _ ih => exact congrArg Nat.succ ih
    rw [regList,List.length_map] at len
    rw [len] at fits
    have room := h.window.bound (l := l) (.reg dst)
    rw [ty] at room
    have le : 8*(vs.length+1) ≤ 8*(cap+1) := Nat.mul_le_mul_left 8 (Nat.succ_le_succ fits)
    have total := Nat.le_trans (Nat.add_le_add_left le (r.sp+off)) room
    rw [Nat.mul_succ,Nat.add_comm (8*_),← Nat.add_assoc] at total
    obtain ⟨u,store⟩ := can_store (Nat.le_trans (Nat.le_add_right ..) total) (tag form)
    have first : Flow c r ls [] (saveTag off (tag form)) {r with mem := u} ls [] :=
      ((Flow.sp.seq (.wrap (widen32 (Nat.le_trans (Nat.le_add_right ..)
        (Nat.le_trans h.window.high (mem_cap _)))))).seq (.lit small)).seq
          (.store (k := .wide) small store)
    obtain ⟨v,flow,patch,tail⟩ := args.save (r := {r with mem := u}) (off := off+8)
      (by change r.sp+_+_ ≤ u.size; unfold Memory.size; rw [(replaced store).pages,← Nat.add_assoc]; exact total)
    change Patch u v (r.sp+_) _ at patch
    change Cells v (r.sp+_) _ _ _ at tail
    rw [← Nat.add_assoc] at patch tail
    obtain ⟨allWrite,cells⟩ := prepend (k := .wide) store small patch tail
    refine h.done (t := s.write (.reg dst) (form.pack (vs.map Datum.word)))
      (by simp only [execute,act,value]) (h.object mem (first.seq flow) ?_ ?_)
    · rw [ty]; exact allWrite.extend (Nat.le_refl _) (Nat.add_le_add_left le _)
    · rw [ty]; exact .fields fits cells

private theorem unpack (eq : f.unpack (form.pack (vs.map Datum.word)) = some ds) :
    f = form ∧ ds = vs.map Datum.word := by
  cases form <;> simp only [Form.pack,Form.unpack] at eq
  all_goals split at eq <;> first | contradiction | (cases eq; exact ⟨by assumption,rfl⟩)

private theorem field (hit : BIR.Wire.itemAt (vs.map Datum.word) i = some a) :
    i < vs.length ∧ a = .word (sliceWord vs i) := by
  induction vs generalizing i with
  | nil => cases i <;> contradiction
  | cons x vs ih =>
    cases i with
    | zero => cases hit; exact ⟨Nat.succ_pos _,rfl⟩
    | succ i =>
      obtain ⟨lt,eq⟩ := ih (i := i) hit
      exact ⟨Nat.succ_lt_succ lt,eq⟩

theorem field_effect (h : Row g l c r ls s w row)
    (low : fieldRead (g.plan l) l dst x off = some cmd)
    (defined : ∀ a, s.frame.get x = a → a ≠ none)
    (get : ∀ form vs, s.frame.get x = some (Form.pack form (vs.map Datum.word)) →
      off < vs.length+1 ∧ execute g.p.code w.mode s w.memory row =
        .tick (.run (BIR.Generic.write s dst (payload form vs off))) w.memory) :
    Effect g l c r ls s w row cmd := by
  obtain ⟨test,eq⟩ := guarded low
  cases eq
  obtain ⟨dstOK,fields⟩ := Bool.and_eq_true_iff.mp test
  cases hit : s.frame.get x with
  | none => exact False.elim (defined _ hit rfl)
  | some a =>
    have data := (h.live _ _ hit).2
    generalize (g.plan l).kind l x = kind at data fields
    cases data with
    | scalar | view | owned => contradiction
    | @fields vs _ form _ cells =>
      obtain ⟨lt,run⟩ := get form vs hit
      obtain ⟨load,small⟩ := cells off lt
      rw [Nat.add_assoc] at load
      have sp := widen32 (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans h.window.high (mem_cap _)))
      exact h.done run (h.word dstOK small
        ((Flow.sp.seq (.wrap sp)).seq (.load (k := .wide) load)))

theorem extract_effect (h : Row g l c r ls s w row)
    (low : fieldRead (g.plan l) l dst x (i+1) = some cmd)
    (read : ∀ a, projectField s x [(f,i)] = some a → execute g.p.code w.mode s w.memory row =
      .tick (.run (s.write (.reg dst) a)) w.memory)
    (miss : projectField s x [(f,i)] ≠ none) : Effect g l c r ls s w row cmd := by
  refine field_effect h low (fun _ hit eq => miss (by rw [projectField,hit,eq]; rfl)) ?_
  intro form vs hit
  cases value : projectField s x [(f,i)] with
  | none => exact False.elim (miss value)
  | some a =>
    have run := read a value
    rw [projectField,hit] at value
    change (form.pack (vs.map Datum.word)).readPath [(f,i)] = some a at value
    rw [Datum.readPath] at value
    obtain ⟨ds,unpackHit,next⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨_,rfl⟩ := unpack unpackHit
    obtain ⟨b,atField,eq⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨lt,rfl⟩ := field atField
    cases eq
    exact ⟨Nat.succ_lt_succ lt,run⟩

theorem tag_effect {width id : Nat} (h : Row g l c r ls s w row)
    (act : row.action = .enumTag dst width id src)
    (low : fieldRead (g.plan l) l dst (.reg src) 0 = some cmd) :
    Effect g l c r ls s w row cmd := by
  refine field_effect h low ?_ ?_
  · intro _ hit eq
    apply h.ok.supported
    simp [execute,act,BIR.Generic.readTag,hit,eq]
  · intro form vs hit
    refine ⟨Nat.succ_pos _,?_⟩
    cases form with
    | tuple | record =>
      exact False.elim (h.ok.supported (by simp [execute,act,BIR.Generic.readTag,hit,Form.pack]))
    | variant decl k =>
      by_cases good : decl = id ∧ k < 2^width
      · simp [execute,act,BIR.Generic.readTag,hit,Form.pack,guard,good]; rfl
      · exact False.elim (h.ok.supported (by simp [execute,act,BIR.Generic.readTag,hit,Form.pack,guard,good]; rfl))

private theorem slice_set (vs : List Nat) (lt : i < vs.length) (z : Nat) :
    sliceWord (vs.set i z) = BIR.storeByte (sliceWord vs) i z := by
  funext j
  induction vs generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons a vs ih =>
    cases i <;> cases j <;> try rfl
    next i j =>
      have h := ih (i := i) (Nat.lt_of_succ_lt_succ lt) j
      unfold BIR.storeByte at *
      simp only [Nat.succ_inj]
      exact h

theorem update_effect (h : Row g l c r ls s w row)
    (act : row.action = .update slot src [(f,i)] take)
    (scalar : Scalar (g.plan l) l (.reg src))
    (fields : ((g.plan l).kind l (.slot slot) matches .fields _) = true) :
    Effect g l c r ls s w row (.next (save ((g.plan l).offset l (.slot slot)+8*(i+1))
      ((g.plan l).addr l (.reg src)) .wide)) := by
  cases value : updateField s slot src [(f,i)] with
  | none => exact False.elim (h.ok.supported (by simp only [execute,act,value]))
  | some a =>
    obtain ⟨obj,hit,next⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨datum,read,write⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨z,rfl,small,val⟩ := h.live.scalar read (of_decide_eq_true (Bool.and_eq_true_iff.mp scalar).2)
    obtain ⟨mem,data⟩ := h.live _ _ hit
    generalize ty : (g.plan l).kind l (.slot slot) = kind at data fields
    cases data with
    | scalar | view | owned => contradiction
    | @fields vs cap form le cells =>
      rw [Datum.writePath] at write
      obtain ⟨ds,parts,next⟩ := Option.bind_eq_some_iff.mp write
      obtain ⟨rfl,rfl⟩ := unpack parts
      obtain ⟨child,atField,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨lt,_⟩ := field atField
      obtain ⟨_,eq,done⟩ := Option.bind_eq_some_iff.mp next
      cases eq; cases done
      have inside := Nat.succ_lt_succ lt
      have room := Memory.load_bound (cells (i+1) inside).1
      obtain ⟨u,store⟩ := can_store room z
      have flow := store
      rw [Nat.add_assoc] at flow
      refine h.done (t := s.write (.slot slot) (f.pack ((vs.map Datum.word).set i (.word z)))
        (if take then some (.reg src) else none))
        (by simp only [execute,act,value])
        (h.object mem (Flow.saveWord (k := .wide) val small flow) ?_ ?_)
      · rw [ty]
        refine (replaced store).extend (Nat.le_add_right ..) ?_
        rw [Nat.add_assoc (r.sp+_)]
        exact Nat.add_le_add_left (cell_end .wide (Nat.lt_of_lt_of_le inside (Nat.succ_le_succ le))) _
      · rw [ty,← List.map_set]
        refine .fields (by rw [List.length_set]; exact le) ?_
        rw [List.length_set]
        have same : payload f (vs.set i z) = BIR.storeByte (payload f vs) (i+1) z :=
          slice_set (tag f::vs) inside z
        rw [same]; exact cells.set small store

end Oath.Wasm.Structural.Linear
