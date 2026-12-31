import Oath.X64.LLVM.Calls.Clamp

namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic (FP)
open Arch
open Oath.X64.LLVM.Target (File Image)
set_option backward.match.sparseCases false
variable {b : World} {j : Option Continuation} {q : Bank} {m : Machine} {d : GP}

def register (e : Image) (q : Bank) (act : Act) (d : GP) (ne : d.val ≠ 4)
    (r : Batch) (ready : q.ready = true ∧ r.ready q.fresh = true ∧ r.count = 1)
    (run : ∀ {b j m}, Valid b j q m → ∃ y w mx u, r.Good b.arg (fun _ => y) ∧
      act m = .ok (.exact {m with core := m.core.put d y w,mxcsr := mx}) ∧
      MXCSR.valid mx = true ∧ (m.core.regs.write d w y).value d = some u ∧ u.toNat = y) :
    Transition e q act :=
  let g := q.emit r
  ⟨{g with file := g.file.set d.val (.word (names q.fresh r.width 0))},Nat.le_add_right ..,by
    intro b j m _ _ v
    obtain ⟨y,w,mx,u,good,step,valid,write,eq⟩ := run v
    refine ⟨_,step,?_⟩
    rintro z (h : z = _)
    subst z
    have a := v.emit ready.1 ready.2.1 good
    have rel : Rel (Loops.withArgs b (bindWords b.arg q.fresh (fun _ => y))) j 0 g.file
        {m with mxcsr := mx} := {a.rel with mx := valid}
    have lt := (good 0 (by rw [ready.2.2]; decide)).1
    refine ⟨_,oldWords b.arg q.fresh (fun _ => y),rel.set d ne write ?_,a.safe,a.env,a.views,fun _ h => nomatch h⟩
    exact eq.trans (newWord b.arg q.fresh (fun _ => y) (i := 0) lt).symm⟩

def IntWidth (w : Nat) := w = 32 ∨ w = 64
instance (w) : Decidable (IntWidth w) := by unfold IntWidth; infer_instance
theorem width_ok (ok : IntWidth w) : 0 < w ∧ w-1 ≤ 64 ∧ 2^(w-1) < 2^w := by
  rcases ok with rfl|rfl <;> decide

theorem reg_write (regs : Regs) (d : GP) (ok : IntWidth w) (lt : y < 2^w) :
    ∃ u, (regs.write d w y).value d = some u ∧ u.toNat = y := by
  rcases ok with rfl|rfl
  · have eq := Regs.write32 regs d y
    rw [Nat.mod_eq_of_lt lt] at eq
    exact Option.map_eq_some_iff.mp eq
  · exact ⟨_,Regs.write64 ..,Nat.mod_eq_of_lt lt⟩

def cvtt (e : Image) (q : Bank) (f : FP) (d w : Nat) (a : Operand) :
    Option (Transition e q (fun m => do
      let z := SSE.trunc f w (Lane.copy f.width (← m.read a))
      return .exact {(m.raise z.status) with core := ← m.core.write (.reg d w) z.value})) := do
  let x ← (q.file.readFP f.width a).attach
  let r := single (.trunc w) f w x.val x.val
  if h : d < 16 ∧ d ≠ 4 ∧ IntWidth w ∧ q.ready = true ∧ r.ready q.fresh = true then
    let dest : GP := ⟨d,h.1⟩
    return register e q _ dest h.2.1 r ⟨h.2.2.2.1,h.2.2.2.2,rfl⟩ (by
      intro b j m v
      obtain ⟨y,read,low⟩ := v.rel.readFP (by cases f <;> decide) x.property
      let z := SSE.trunc f w (Lane.copy f.width y)
      have lt : z.value < 2^w := by
        unfold z
        simp only [SSE.trunc,SSE.toInt]
        split
        · exact (width_ok h.2.2.1).2.2
        · exact FP.toInt_lt ..
      obtain ⟨u,put,eq⟩ := reg_write m.core.regs dest h.2.2.1 lt
      refine ⟨z.value,w,(m.raise z.status).mxcsr,u,fun _ _ => ⟨lt,?_⟩,?_,
        (MXCSR.controls ..).trans v.rel.mx,put,eq⟩
      · simp only [z,SSE.trunc,low]; rfl
      · delta State.write
        simp only [read,State.index,dite_eq_left h.1,bind,pure,Except.bind,Except.pure]; rfl)
  else none

def fpRead (e : Image) (s : File) (w : Nat) (a : Operand) : Option Expr :=
  match a with
  | .mem ⟨true,_,none,_,off⟩ k => do
    guard (w = k)
    return .lit ((← constant e (Word.wrap 64 (s.pc + off)) (w/8))%2^w)
  | _ => s.readFP w a

theorem fpRead_ok (v : Valid b j q m) (loaded : Loaded b) (le : w ≤ 64)
    (ok : fpRead b.image q.file w a = some x) :
    ∃ y, m.read a = .ok y ∧ Lane.copy w y = x.eval b.arg := by
  unfold fpRead at ok
  split at ok
  · simp only [guard] at ok
    split at ok <;> try contradiction
    rename_i same
    subst w
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,hit,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    refine ⟨y,?_,rfl⟩
    delta Machine.read State.read
    simp only [ite_eq_left le,State.address,ite_true,State.load,
      show m.core.component none = .ok 0 from rfl,bind,pure,Except.bind,Except.pure,
      Int.natCast_zero,Int.zero_mul,Int.add_zero,v.rel.pc,loaded.constant_eq v.safe hit]; rfl
  · exact v.rel.readFP le ok

def compare (e : Image) (q : Bank) (f : FP) (a z : Operand) :
    Option (Transition e q (fun m => do
      let x := Lane.copy f.width (← m.read a)
      let y := Lane.copy f.width (← m.read z)
      return .exact {(m.raise (SSE.compareStatus f false x y)) with
        core := {m.core with flags := SSE.compareFlags f x y}})) := do
  let x ← (q.file.readFP f.width a).attach
  let y ← (fpRead e q.file f.width z).attach
  return exactOp e q _ {q.blank with cmp := some ⟨f,x.val,y.val⟩} rfl (by
    intro b j m image loaded v
    have le : f.width ≤ 64 := by cases f <;> decide
    obtain ⟨l,hl,left⟩ := v.rel.readFP le x.property
    have get : fpRead b.image q.file f.width z = some y.val := by rw [image]; exact y.property
    obtain ⟨r,hr,right⟩ := fpRead_ok v loaded le get
    let t := m.raise (SSE.compareStatus f false (x.val.eval b.arg) (y.val.eval b.arg))
    let g := SSE.compareFlags f (x.val.eval b.arg) (y.val.eval b.arg)
    refine ⟨{t with core := {m.core with flags := g}},?_,
      ⟨{v.rel with flags := unknown _ _,mx := (MXCSR.controls ..).trans v.rel.mx},v.safe,v.env,v.views,?_⟩⟩
    · simp only [hl,hr,left,right,bind,pure,Except.bind,Except.pure]; rfl
    · intro c h; cases h; rfl)

def immediate (e : Image) (q : Bank) (vex : Bool) (d w x k : Nat) :
    Option (Transition e q (basic vex .mov [.reg d w,.imm x k])) := do
  let u ← (q.file.copy false (.reg d w) (.imm x k)).attach
  return exactOp e q _ {q with file := u.val} rfl (by
    intro b j m _ _ v
    obtain ⟨s,op,rel⟩ := v.rel.copy u.property
    change m.core.dispatch .mov [.reg d w,.imm x k] = .ok s at op
    refine ⟨{m with core := s},by rw [basic,dispatched,op],rel,?_,v.env,v.views,?_⟩
    all_goals
      change m.core.write (.reg d w) (Word.sext k w x) = .ok s at op
      delta State.write at op
      simp only [State.index,bind,pure,Except.bind,Except.pure] at op
      split at op <;> cases op
    · exact v.safe
    · exact v.cmp)

def seta (e : Image) (q : Bank) (vex : Bool) (d : Nat) :
    Option (Transition e q (basic vex (.setcc 7) [.reg d 8])) := do
  let c ← q.cmp.attach
  let g := c.val
  let r := single (.compare 25) g.format 1 g.x g.y
  if h : d < 16 ∧ d ≠ 4 ∧ q.file.gp d = .word (.lit 0) ∧ q.ready = true ∧ r.ready q.fresh = true then
    let dest : GP := ⟨d,h.1⟩
    return register e q _ dest h.2.1 r ⟨h.2.2.2.1,h.2.2.2.2,rfl⟩ (by
      intro b j m v
      let bit := g.format.predicate 25 (g.x.eval b.arg) (g.y.eval b.arg)
      have cc : m.core.condition 7 = .ok bit := by
        rw [State.condition,v.cmp g c.property,flags_above]; rfl
      obtain ⟨x,hit,den⟩ := v.rel.gp dest
      rw [show q.file.gp dest.val = .word (.lit 0) from h.2.2.1] at den
      have zero : x.toNat = 0 := den
      refine ⟨bit.toNat,8,m.mxcsr,Regs.splice x (2^8) bit.toNat,fun _ _ => ⟨?_,rfl⟩,?_,v.rel.mx,?_,?_⟩
      · change bit.toNat < 2^1; cases bit <;> decide
      · have step : m.core.dispatch (.setcc 7) [.reg d 8] = .ok (m.core.put dest bit.toNat 8) := by
          change m.core.single (.setcc 7) (.reg d 8) = _
          delta State.single State.write
          simp only [cc,State.index,dite_eq_left h.1,
            bind,pure,Except.bind,Except.pure]; rfl
        rw [basic,dispatched,step]
      · simp only [Regs.write,Regs.set_same,hit]; rfl
      · rw [Regs.splice,zero]; cases bit <;> decide)
  else none

theorem writeSelf {s : State} (h : s.read (.reg d.val 64) = .ok y) :
    s.put d y 64 = s := by
  delta State.read at h
  simp only [State.index,dite_eq_left d.isLt,Fin.eta,bind,Except.bind,State.gp,
    Regs.read,need] at h
  cases eq : s.regs.value d <;> rw [eq] at h <;> try contradiction
  rename_i x
  simp only [Option.map_some,Bool.false_eq_true,ite_false,Nat.div_one,Nat.mod_eq_of_lt x.toNat_lt] at h
  cases h
  have same : s.regs.write d 64 x.toNat = s.regs := by
    congr 1
    apply (show ∀ a b : Regs, a.value = b.value → a = b from by rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl)
    funext i
    by_cases e : d = i
    · subst i; rw [Regs.write64,eq,Nat.toUInt64_eq,UInt64.ofNat_toNat]
    · exact Regs.write_other _ e
  unfold State.put
  rw [same]

theorem moved {s : State} (ok : IntWidth w) (taken : s.condition cc = .ok bit)
    (src : s.read (.reg a w) = .ok x) (dst : s.read (.reg d.val w) = .ok y) :
    s.dispatch (.cmov cc) [.reg d.val w,.reg a w] = .ok (s.put d (if bit then x else y) w) := by
  change s.pair (.cmov cc) (.reg d.val w) (.reg a w) = _
  delta State.pair State.write
  cases bit
  · rcases ok with rfl|rfl
    · simp only [src,taken,dst,Operand.width,State.index,
        dite_eq_left d.isLt,Fin.eta,bind,pure,Except.bind,Except.pure]; rfl
    · rw [ite_eq_right Bool.false_ne_true,writeSelf dst]
      simp only [src,taken,bind,Except.bind]; rfl
  · simp only [src,taken,State.index,dite_eq_left d.isLt,
      Fin.eta,bind,pure,Except.bind,Except.pure]; rfl

def upper (e : Image) (q : Bank) (vex : Bool) (d a w : Nat) :
    Option (Transition e q (basic vex (.cmov 6) [.reg d w,.reg a w])) := do
  let c ← q.cmp.attach
  let g := c.val
  let r := single (.upper w) g.format w g.x g.y
  let t ← (q.log.get (.trunc w) g.format g.x g.x).attach
  if h : d < 16 ∧ d ≠ 4 ∧ IntWidth w ∧ q.ready = true ∧ r.ready q.fresh = true ∧
      q.file.scalar w (.reg d w) = some (.lit (2^(w-1)-1)) ∧ q.file.scalar w (.reg a w) = some t.val then
    let dest : GP := ⟨d,h.1⟩
    return register e q _ dest h.2.1 r ⟨h.2.2.2.1,h.2.2.2.2.1,rfl⟩ (by
      intro b j m v
      obtain ⟨_,_,width,_,_,dl,sl⟩ := h
      obtain ⟨dst,dlt⟩ := v.rel.num rfl dl
      obtain ⟨src,slt⟩ := v.rel.num rfl sl
      let bit := g.format.predicate 25 (g.x.eval b.arg) (g.y.eval b.arg)
      have cc : m.core.condition 6 = .ok (!bit) := by
        rw [State.condition,v.cmp g c.property,flags_below]; rfl
      have step := moved (d := dest) width cc src dst
      let y := if !bit then t.val.eval b.arg else 2^(w-1)-1
      have lt : y < 2^w := by unfold y; split; exact slt; exact dlt
      obtain ⟨u,put,eq⟩ := reg_write m.core.regs dest width lt
      refine ⟨y,w,m.mxcsr,u,fun _ _ => ⟨lt,?_⟩,?_,v.rel.mx,put,eq⟩
      · change (if bit then 2^(w-1)-1 else SSE.toInt g.format w (g.x.eval b.arg)) = y
        rw [show SSE.toInt g.format w (g.x.eval b.arg) = _ from Log.read v.env t.property]
        unfold y; cases bit <;> rfl
      · change m.core.dispatch (.cmov 6) [.reg d w,.reg a w] = _ at step
        rw [basic,dispatched,step]; rfl)
  else none

def signed (e : Image) (q : Bank) (vex : Bool) (d a w : Nat) :
    Option (Transition e q (basic vex (.cmov 11) [.reg d w,.reg a w])) := do
  let c ← q.cmp.attach
  let g := c.val
  let r := single (.signed w) g.format w g.x g.x
  let t ← (q.log.get (.upper w) g.format g.x (.lit (cutoff g.format w))).attach
  if h : d < 16 ∧ d ≠ 4 ∧ IntWidth w ∧ q.ready = true ∧ r.ready q.fresh = true ∧ g.y = g.x ∧
      q.file.scalar w (.reg d w) = some (.lit 0) ∧ q.file.scalar w (.reg a w) = some t.val then
    let dest : GP := ⟨d,h.1⟩
    return register e q _ dest h.2.1 r ⟨h.2.2.2.1,h.2.2.2.2.1,rfl⟩ (by
      intro b j m v
      obtain ⟨_,_,width,_,_,same,dl,sl⟩ := h
      obtain ⟨dst,dlt⟩ := v.rel.num rfl dl
      obtain ⟨src,slt⟩ := v.rel.num rfl sl
      let bit := GroundVector.unordered g.format (g.x.eval b.arg) (g.x.eval b.arg)
      have cc : m.core.condition 11 = .ok (!bit) := by
        rw [State.condition,v.cmp g c.property,same]; rfl
      have step := moved (d := dest) width cc src dst
      let y := if !bit then t.val.eval b.arg else 0
      have lt : y < 2^w := by unfold y; split; exact slt; exact dlt
      obtain ⟨u,put,eq⟩ := reg_write m.core.regs dest width lt
      refine ⟨y,w,m.mxcsr,u,fun _ _ => ⟨lt,?_⟩,?_,v.rel.mx,put,eq⟩
      · change g.format.toInt w true (g.x.eval b.arg) = y
        have high := Log.read v.env t.property
        simp only [Operation.means,Expr.eval] at high
        rw [← clamp _ _ (width_ok width).1 (width_ok width).2.1]
        change (if bit then 0 else _) = _
        unfold y; cases bit
        · exact high
        · rfl
      · change m.core.dispatch (.cmov 11) [.reg d w,.reg a w] = _ at step
        rw [basic,dispatched,step]; rfl)
  else none

end Oath.X64.LLVM.Calls
