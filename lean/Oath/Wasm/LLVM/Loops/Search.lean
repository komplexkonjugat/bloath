import Oath.Wasm.LLVM.Loops.Invariant

/- The incoming upper bound and the original extent may share a local
   only when the old extent is no longer needed. Both selects consume
   the same predicate and the old pair of bounds. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Generic (sliceWord bits bits_range)
set_option backward.match.sparseCases false

structure Search where
  view : Nat
  needle : Nat
  lower : Nat
  upper : Nat
  targetLo : Nat
  targetHi : Nat

namespace Search
def base := var32 0
def count := var32 1
def key := var32 2
def lo := var32 3
def hi := var32 4
def shift := var32 5
def item := var32 6
def band := E.make (.band 32) lo hi
def diff := E.make (.xor 32) lo hi
def mid := add band shift
def takeLo (b : Bool) := if b then inc mid else lo
def takeHi (b : Bool) := if b then hi else mid

def inputs (a : Search) (p : Image) : Ports :=
  ⟨[(a.view,.slice),(a.needle,.scalar key)],[(0,base),(1,count),(2,key)],p.inst.globals,0⟩

def ports (a : Search) (p : Image) (l h : E) : Ports :=
  ⟨(a.lower,.scalar l)::(a.upper,.scalar h)::(a.inputs p).slots,
    (a.targetLo,l)::(a.targetHi,h)::(a.inputs p).regs,p.inst.globals,0⟩

def beginAt (a : Search) (p : Image) (nz active : Bool) : Case :=
  ⟨viewGuard base count nz active ++ [.test (lt (.num 0) count) active],
    if active then .next (a.ports p (.num 0) count) else .ret (.num 0) 0⟩

def laws : Laws :=
  [.test (lt lo hi) true,
   .same (E.make (.band 32) hi lo) band,.same (E.make (.xor 32) hi lo) diff,
   .arith u32 .shr diff (.num 1) shift,.numeric 0x76 diff (.num 1) shift,
   .arith u32 .add band shift mid,.test (eqz (lt mid count)) false,
   .read .slice mid item,.load 0 4 (offset base mid) item,
   .arith u32 .add mid (.num 1) (inc mid)]

def turn (a : Search) (p : Image) (b again : Bool) : Case :=
  ⟨laws ++ [.test (lt item key) b,.test (lt (takeLo b) (takeHi b)) again],
    if again then .next (a.ports p (takeLo b) (takeHi b)) else .ret (takeLo b) 0⟩

def book (a : Search) (p : Image) : Book :=
  ⟨a.inputs p,[a.beginAt p true true,a.beginAt p true false,a.beginAt p false false],
    a.ports p lo hi,[a.turn p true true,a.turn p true false,a.turn p false true,a.turn p false false]⟩

structure Args where
  mem : Memory
  xs : List Nat
  addr : Nat
  value : Nat
  small : value < 2^32
  view : Slice mem addr xs

def Args.input (v : Args) (a : Search) (p : Image) : Data :=
  ⟨[(a.view,.slice 32 v.xs),(a.needle,.word v.value)],
   [(0,v.addr),(1,v.xs.length),(2,v.value)],p.inst.globals,v.mem⟩

def Args.row (v : Args) (a : Search) (p : Image) (l h : Nat) : Data :=
  ⟨(a.lower,.word l)::(a.upper,.word h)::(v.input a p).slots,
   (a.targetLo,l)::(a.targetHi,h)::(v.input a p).regs,p.inst.globals,v.mem⟩

def Args.r (v : Args) (l h : Nat) := model v.mem v.xs fun
  | 0 => v.addr | 1 => v.xs.length | 2 => v.value | 3 => l | 4 => h
  | 5 => bits (· != ·) 32 l h / 2 | _ => sliceWord v.xs (half 32 l h)

def Args.inv (v : Args) (a : Search) (p : Image) (d : Data) :=
  ∃ l h, l < h ∧ h ≤ v.xs.length ∧ d = v.row a p l h

theorem args (v : Args) (l h : Nat) (rest : Nat → Nat) :
    base.eval (v.r l h rest).env = v.addr ∧ count.eval (v.r l h rest).env = v.xs.length ∧
    key.eval (v.r l h rest).env = v.value :=
  ⟨Nat.mod_eq_of_lt v.view.address,Nat.mod_eq_of_lt v.view.length,Nat.mod_eq_of_lt v.small⟩

theorem input_eq (v : Args) (a : Search) (p : Image) (l h : Nat) (rest : Nat → Nat) :
    (a.inputs p).eval (v.r l h rest) = v.input a p := by
  obtain ⟨b,n,x⟩ := args v l h rest
  simp only [inputs,Ports.eval,Args.input,List.map_cons,List.map_nil,Prod.map_apply,id_eq,
    Cell.value,b,n,x]; rfl

theorem row_eq (v : Args) (a : Search) (p : Image) {l h i j : Nat} {rest : Nat → Nat}
    {u z : E} (low : u.eval (v.r l h rest).env = i) (high : z.eval (v.r l h rest).env = j) :
    (a.ports p u z).eval (v.r l h rest) = v.row a p i j := by
  obtain ⟨b,n,x⟩ := args v l h rest
  simp only [ports,inputs,Ports.eval,Args.row,Args.input,List.map_cons,List.map_nil,Prod.map_apply,
    id_eq,Cell.value,b,n,x,low,high]; rfl

theorem middle (v : Args) {l h : Nat} (live : l < h) (bound : h ≤ v.xs.length)
    (rest : Nat → Nat) :
    Valid laws (v.r l h rest) ∧ mid.eval (v.r l h rest).env = half 32 l h ∧
    lo.eval (v.r l h rest).env = l ∧ hi.eval (v.r l h rest).env = h ∧
    (inc mid).eval (v.r l h rest).env = half 32 l h + 1 := by
  let r := v.r l h rest
  have hr := Nat.lt_of_le_of_lt bound v.view.length
  have lr := Nat.lt_trans live hr
  have low : lo.eval r.env = l := Nat.mod_eq_of_lt lr
  have high : hi.eval r.env = h := Nat.mod_eq_of_lt hr
  have d : diff.eval r.env = bits (· != ·) 32 l h := by
    rw [diff,E.make_eval,Op.eval,low,high]
  have andEq : band.eval r.env = bits (· && ·) 32 l h := by
    rw [band,E.make_eval,Op.eval,low,high]
  have shr : shift.eval r.env = bits (· != ·) 32 l h / 2 :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (Nat.lt_of_lt_of_le (bits_range ..) (Nat.le_mul_of_pos_right _ (by decide))))
  have below := (midpoint live hr).2.2
  have within := Nat.lt_of_lt_of_le below bound
  have small := Nat.lt_trans within v.view.length
  have incSmall := Nat.lt_of_le_of_lt below hr
  have sum : band.eval r.env + shift.eval r.env = half 32 l h := by rw [andEq,shr]; rfl
  have correct : mid.eval r.env = half 32 l h :=
    plusStep _ _ r (sum.symm ▸ small) sum.symm
  have next := addOne incSmall mid r correct
  obtain ⟨addr,load,raw⟩ := v.view.access within
  have read : item.eval r.env = sliceWord v.xs (half 32 l h) := Nat.mod_eq_of_lt raw
  have baseEq : base.eval r.env = v.addr := (args ..).1
  have len : count.eval r.env = v.xs.length := (args ..).2.1
  refine ⟨?_,correct,low,high,next⟩
  change Valid laws r
  refine cons.mpr ⟨testYes (by rw [low,high]; exact live),cons.mpr ⟨?_,cons.mpr ⟨?_,
    cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨?_,
    cons.mpr ⟨?_,empty _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · rw [Law.holds,E.make_eval,Op.eval,high,low,andEq]
    exact bits_swap (by intro a b; cases a <;> cases b <;> rfl) _ _ _
  · rw [Law.holds,E.make_eval,Op.eval,high,low,d]
    exact bits_swap (by intro a b; cases a <;> cases b <;> rfl) _ _ _
  · rw [Law.holds,d,shr,E.eval,(BIR.Generic.shift_exact (t := u32) (b := 1) (by decide) _).2,
      BIR.Generic.logical_right (t := u32) (bits_range (· != ·) 32 l h) rfl]
  · rw [Law.holds,d,shr,E.eval]; exact ⟨_,rfl,rfl⟩
  · rw [Law.holds,correct,checkedAdd (sum.symm ▸ small),sum]
  · exact testInv (b := true) (testYes (by rw [correct,len]; exact within))
  · rw [Law.holds,correct,read]; exact ⟨within,Nat.lt_trans v.view.length (by decide),rfl⟩
  · rw [Law.holds,indexAddress baseEq correct addr,read]; exact load
  · rw [Law.holds,correct,next,E.eval,checkedAdd incSmall]

theorem sound {a : Search} {k : Graph} {q : Point} (checked : (a.book k.p).Checked k q)
    (v : Args) (fits : Fits k.p v.mem) (m : BIR.Mode) :
    Setup.Certified k q (v.input a k.p) m clean := by
  let u : Setup := ⟨k,q,v.input a k.p,m,clean,v.inv a k.p⟩
  apply Setup.certify u
  · let c := a.beginAt k.p (taken v.addr) (taken v.xs.length)
    have mem : c ∈ (a.book k.p).entries := by
      cases ea : taken v.addr <;> cases en : taken v.xs.length <;> simp [c,book,ea,en]
      have z : v.addr = 0 := Decidable.of_not_not (of_decide_eq_false ea)
      rw [v.view.null.resolve_right (fun ne => ne z)] at en; contradiction
    apply executeCase checked.start (v.r 0 0) c mem
    · intro r
      obtain ⟨b,n,_⟩ := args v 0 0 r
      obtain ⟨life,g⟩ := startView fits v.view (fun _ => rfl) rfl b n
      refine ⟨rfl,input_eq ..,life,append.mpr ⟨g,cons.mpr ⟨?_,empty _⟩⟩⟩
      rw [Law.holds,lt,E.make_eval,Op.eval,E.eval,n,test_lt]
      cases v.xs.length <;> rfl
    · intro r s i post
      by_cases active : taken v.xs.length = true
      · simp only [c,beginAt,active,ite_true] at post
        apply Setup.next _ post
        exact ⟨0,v.xs.length,Nat.pos_of_ne_zero (of_decide_eq_true active),Nat.le_refl _,
          row_eq v a k.p rfl (args v 0 0 r).2.1⟩
      · simp only [c,beginAt,ite_eq_right active] at post
        exact Setup.ret (.refl ..) post
  · rintro q' mem _ ⟨l,h,live,bound,rfl⟩
    let b := decide (sliceWord v.xs (half 32 l h) < v.value)
    let nextLo := if b then half 32 l h+1 else l
    let nextHi := if b then h else half 32 l h
    let more := decide (nextLo < nextHi)
    have present : a.turn k.p b more ∈ (a.book k.p).iterations := by
      cases b <;> cases more <;> simp [book]
    have below := (midpoint live (Nat.lt_of_le_of_lt bound v.view.length)).2.2
    have e (r) : (takeLo b).eval (v.r l h r).env = nextLo ∧
        (takeHi b).eval (v.r l h r).env = nextHi := by
      obtain ⟨_,eq,low,high,next⟩ := middle v live bound r
      unfold takeLo takeHi nextLo nextHi
      cases b
      · exact ⟨low,eq⟩
      · exact ⟨next,high⟩
    apply executeCase (checked.cycle q' mem) (v.r l h) _ present
    · intro r
      obtain ⟨ok,_,low,high,_⟩ := middle v live bound r
      have read : item.eval (v.r l h r).env = sliceWord v.xs (half 32 l h) :=
        Nat.mod_eq_of_lt (v.view.access (Nat.lt_of_lt_of_le below bound)).2.2
      refine ⟨rfl,row_eq v a k.p low high,fun _ => fits,append.mpr ⟨ok,cons.mpr ⟨?_,
        cons.mpr ⟨?_,empty _⟩⟩⟩⟩
      · rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,read,(args v l h r).2.2]
      · rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,(e r).1,(e r).2]
    · intro r s i post
      by_cases active : more = true
      · simp only [turn,active,ite_true] at post
        apply Setup.next _ post
        refine ⟨nextLo,nextHi,of_decide_eq_true active,?_,row_eq v a k.p (e r).1 (e r).2⟩
        unfold nextHi
        split
        · exact bound
        · exact Nat.le_trans (Nat.le_of_lt below) bound
      · simp only [turn,ite_eq_right active] at post
        exact Setup.ret (.refl ..) post

end Search
end Oath.Wasm.LLVM.Loops
