import Oath.Wasm.LLVM.Loops.Stores
import Oath.Wasm.LLVM.Loops.Discover

namespace Oath.Wasm.LLVM.Loops
set_option backward.match.sparseCases false
namespace Owned
variable {a : Owned} {k : Graph} {q : Point}

theorem pre_valid {r : Model} {v : Args} (size : count.eval r.env = v.n) :
    Valid (a.pre (decide (v.n ≤ a.capacity))) r := by
  have h : (Law.test (lt (.num a.capacity) count) (!decide (v.n ≤ a.capacity))).holds r := by
    by_cases ok : v.n ≤ a.capacity
    · rw [decide_eq_true ok]; exact testNo (by rw [size]; exact Nat.not_lt_of_ge ok)
    · rw [decide_eq_false ok]; exact testYes (by rw [size]; exact Nat.lt_of_not_ge ok)
  have inv := testInv h
  rw [Bool.not_not] at inv
  exact cons.mpr ⟨h,cons.mpr ⟨inv,empty _⟩⟩

theorem at_valid {r : Model} {v : Args} (ok : a.soundShape k) (ix : pos.eval r.env = v.atIx) :
    Valid (a.atIndex (decide (v.atIx < a.size))) r := by
  refine cons.mpr ⟨?_,cons.mpr ⟨?_,empty _⟩⟩
  · rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,ix,E.eval]
  · rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,ix,E.eval]
    have succ : a.size-1+1 = a.size := Nat.sub_add_cancel ok.2.2.1
    have e : a.size-1 < v.atIx ↔ a.size ≤ v.atIx := by
      change a.size-1+1 ≤ v.atIx ↔ _
      rw [succ]
    by_cases h : v.atIx < a.size
    · rw [decide_eq_true h,decide_eq_false (fun g => Nat.not_le_of_lt h (e.mp g))]; rfl
    · rw [decide_eq_false h,decide_eq_true (e.mpr (Nat.le_of_not_lt h))]; rfl

theorem refusal (ok : a.soundShape k) (checked : (a.book k.p k.spec).Checked k q)
    (v : Args) (fits : Fits k.p v.mem) (mode : BIR.Mode)
    (bad : ¬(v.n ≤ a.capacity ∧ v.atIx < a.size)) :
    Runs k q (v.input a k.p) mode (setup a k q v mode).cut := by
  obtain ⟨size,org,id,_⟩ := ok.2.2.2.2.2.2.2.2
  have space : k.spec.base+20 ≤ v.mem.size := by unfold Memory.size; rw [fits.1]; exact size
  obtain ⟨ms,initial,live,laws,patch,words,flag⟩ := retireSteps (spec := k.spec) (o := a.origin)
    fits space org id
  let good := decide (v.n ≤ a.capacity)
  let c := a.denied k.p k.spec good
  have member : c ∈ (a.book k.p k.spec).entries := by unfold c; cases good <;> simp [book]
  let f := v.model a 0 (fun _ => 0) (fun _ => 0) ms
  apply executeCase checked.start f c member
  · intro r
    have eq := input_eq v a k.p 0 (fun _ => 0) (fun _ => 0) ms r
    rw [initial] at eq
    refine ⟨rfl,eq,live,append.mpr ⟨append.mpr ⟨pre_valid (Nat.mod_eq_of_lt v.len),?_⟩,laws _ rfl⟩⟩
    by_cases h : good = true
    · have fail : ¬ v.atIx < a.size := fun hit => bad ⟨of_decide_eq_true h,hit⟩
      have no := at_valid (r := f r) (v := v) ok (Nat.mod_eq_of_lt v.raw)
      rw [decide_eq_false fail] at no
      rw [ite_eq_left h]; exact no
    · rw [ite_eq_right h]; exact empty _
  · intro r s i post
    exact Setup.fault (u := setup a k q v mode) (r := f r) (v := 5) (kind := 4)
      (o := a.origin) patch words flag post

theorem start (ok : a.soundShape k) (checked : (a.book k.p k.spec).Checked k q)
    (v : Args) (fits : Fits k.p v.mem) (mode : BIR.Mode)
    (le : v.n ≤ a.capacity) (hit : v.atIx < a.size) :
    Runs k q (v.input a k.p) mode (setup a k q v mode).cut := by
  have can : ∃ u, v.mem.fill a.area.base a.byte a.size = some u := by
    unfold Memory.fill Memory.replace
    rw [ite_eq_left (fitsMemory ok fits)]
    exact ⟨_,rfl⟩
  obtain ⟨u,put⟩ := can
  obtain ⟨patch,live⟩ := filled ok.2.1 put
  let active := taken v.n
  let f := v.model a 0 (fun _ => 0) (fun _ => a.byte) (versions v.mem u)
  have member : a.beginAt k.p active ∈ (a.book k.p k.spec).entries := by
    cases active <;> simp [book]
  apply executeCase checked.start f _ member
  · intro r
    have size : count.eval (f r).env = v.n := Nat.mod_eq_of_lt v.len
    have ix : pos.eval (f r).env = v.atIx := Nat.mod_eq_of_lt v.raw
    have pre := pre_valid (a := a) (v := v) size
    have good := at_valid (v := v) ok ix
    rw [decide_eq_true le] at pre
    rw [decide_eq_true hit] at good
    refine ⟨rfl,input_eq v a k.p 0 _ _ _ r,versions_live fits patch,append.mpr ⟨append.mpr
      ⟨append.mpr ⟨pre,good⟩,cons.mpr ⟨?_,cons.mpr ⟨testInv (congrArg taken size),
        cons.mpr ⟨rfl,cons.mpr ⟨put,empty _⟩⟩⟩⟩⟩,peek_valid ok live ix hit rfl⟩⟩
    rw [Law.holds,lt,E.make_eval,Op.eval,E.eval,size,test_lt]
    unfold active
    cases v.n <;> rfl
  · intro r s i post
    by_cases cont : active = true
    · simp only [beginAt,cont,ite_true] at post
      apply Setup.next _ post
      exact ⟨0,u,fun _ => a.byte,le,hit,Nat.pos_of_ne_zero (of_decide_eq_true cont),patch,live,
        state_eq ok v hit (f r) 1 (Nat.mod_eq_of_lt v.len) (Nat.mod_eq_of_lt v.raw) rfl⟩
    · simp only [beginAt,ite_eq_right cont] at post
      exact Setup.ret (r := f r) (v := 1) (x := .num a.byte) patch post

theorem sound (ok : a.soundShape k) (checked : (a.book k.p k.spec).Checked k q)
    (v : Args) (fits : Fits k.p v.mem) (mode : BIR.Mode) :
    Setup.Certified k q (v.input a k.p) mode a.area := by
  apply Setup.certify (setup a k q v mode)
  · exact if h : v.n ≤ a.capacity ∧ v.atIx < a.size then start ok checked v fits mode h.1 h.2
      else refusal ok checked v fits mode h
  · exact cycle ok checked v fits mode

end Owned

namespace Plan
def latch (iv : Nat) : List Instr → Option Nat
  | .localGet i :: .int32 n :: .numeric 0x6a :: .localTee j :: .numeric 0x47 :: _ =>
    if i = iv ∧ j = iv then some (intWord .i32 n).bits else none
  | _::xs => latch iv xs
  | [] => none

def owned (a : Plan) (len probe : Nat) : Option Owned := do
  let iv::_ := a.reads | none
  let (array,size,byte) ← (rows a.spec).findSome? fun (site,i) => do
    let .fill d n x 8 := i.action | none
    let xs := block a.spec site.block
    let arr ← xs.findSome? fun
      | .copy (.slot slot) (.reg r) _ => if d = r then some slot else none
      | _ => none
    -- The initializer may dominate the block containing the fill.
    return (arr,n,← literal ((rows a.spec).map (·.2.action)) x)
  let origin ← (rows a.spec).findSome? fun (_,i) =>
    match i.action with | .trap 4 => some i.origin | _ => none
  let divisor := (rows a.spec).findSome? fun (site,i) => do
    let .guard (.arithmetic _ _ .div _ y) _ := i.action | none
    literal (block a.spec site.block) y
  let k := (divisor.getD 1).log2
  guard (k ≤ 3)
  let .globalGet g :: .int32 n :: .numeric 0x6b :: .localTee targetBase :: .globalSet g' :: _ :=
    a.entry.ops | none
  let top ← Wasm.lookup a.p.inst.globals g
  let reserve := (intWord .i32 n).bits
  guard (g = g' ∧ size ≤ reserve ∧ reserve ≤ top.bits)
  -- LLVM places the array at the high end of the aligned reservation.
  -- The book checks the fill, probe and loop accesses against this proposal.
  let pad := reserve-size
  let r : Owned := ⟨len,probe,iv,array,0,targetBase,0,g,top.bits-reserve,reserve,pad,size,byte,k,0,origin⟩
  let (_,t) ← a.before (r.book a.p a.spec)
  let targetIV ← carried t (.num 0)
  let targetAddr ← t.frame.locals.findSome? fun (i,x) => if x.e = r.addr then some i else none
  let stride ← latch targetIV t.frame.code
  return {r with targetIV,targetAddr,stride}

end Plan
end Oath.Wasm.LLVM.Loops
