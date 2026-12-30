import Oath.Wasm.LLVM.Loops.Invariant

/- A promoted IV denotes i+1 at the target header and i at the source
   header. The accumulator expression is recovered from one symbolic
   traversal of the linked graph. The checker validates it afresh on
   both exits as well as on the recurrence. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Generic (sliceWord Datum)
set_option backward.match.sparseCases false

def independent : E → Bool
  | .reply .. => false
  | .bin _ a b => independent a && independent b
  | _ => true

theorem independent_eval {e : E} (h : independent e) (ρ σ : Env) (eq : ρ.arg = σ.arg) :
    e.eval ρ = e.eval σ := by
  induction e with
  | num => rfl
  | param => simp only [E.eval,eq]
  | reply => contradiction
  | bin _ _ _ l r =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [E.eval,E.eval,l a,r b]

def commute : E → Laws
  | .bin (.xor w) x y => [.same (.bin (.xor w) y x) (.bin (.xor w) x y)]
  | .bin (.add w) x y => [.same (.bin (.add w) y x) (.bin (.add w) x y)]
  | .bin (.mul w) x y => [.same (.bin (.mul w) y x) (.bin (.mul w) x y)]
  | _ => []

theorem commute_valid (x : E) (r : Model) : Valid (commute x) r := by
  cases x with
  | bin op x y =>
    cases op <;> first | exact empty _ | refine cons.mpr ⟨?_,empty _⟩
    · rw [Law.holds,E.eval,E.eval,Op.eval,Op.eval,Nat.add_comm]
    · rw [Law.holds,E.eval,E.eval,Op.eval,Op.eval,Nat.mul_comm]
    · exact bits_swap (f := (· != ·)) (by intro a b; cases a <;> cases b <;> rfl) _ _ _
  | _ => exact empty _

structure Rotation where
  view : Bool
  arg : Nat
  iv : Nat
  acc : Nat
  targetIV : Nat
  targetAcc : Nat
  seed : Nat
  stop : Nat
  update : E

namespace Rotation
def base := var32 0
def count := var32 1
def index := var32 2
def value := var32 3
def item := var32 4
def ptr := offset base index
def j := inc index

def soundShape (a : Rotation) :=
  a.seed < 2^32 ∧ a.seed ≠ a.stop ∧ a.update.hi < 2^32 ∧ independent a.update
instance (a : Rotation) : Decidable a.soundShape := by unfold soundShape; infer_instance

def inputs (a : Rotation) (p : Image) : Ports :=
  ⟨[(a.arg,if a.view then .slice else .scalar count)],
   if a.view then [(0,base),(1,count)] else [(0,count)],p.inst.globals,0⟩

def ports (a : Rotation) (p : Image) (i acc next address : E) : Ports :=
  ⟨(a.iv,.scalar i)::(a.acc,.scalar acc)::(a.inputs p).slots,
    (a.targetIV,next)::(a.targetAcc,acc)::(if a.view then [(0,address),(1,count)] else [(0,count)]),
    p.inst.globals,0⟩

def beginAt (a : Rotation) (p : Image) (nz active : Bool) : Case :=
  ⟨(if a.view then viewGuard base count nz active else [.test count active]) ++
      [.test (lt (.num 0) count) active],
    if active then .next (a.ports p (.num 0) (.num a.seed) (.num 1) base)
    else .ret (.num a.seed) 0⟩

def laws (a : Rotation) : Laws :=
  [.test (lt index count) true,.test (eq value (.num a.stop)) false,
   .arith u32 .add index (.num 1) j,
   .same (add j (.num (2^32-1))) index] ++
  (if a.view then [.size count,.read .slice index item,.load 0 4 ptr item] else [])

def turn (a : Rotation) (p : Image) (more keep : Bool) : Case :=
  ⟨a.laws ++ commute a.update ++
    [.test (eqz (lt j count)) (!more),.test (lt j count) more,
     .test (eqz (eq a.update (.num a.stop))) keep,.test (eq a.update (.num a.stop)) (!keep)],
    if more && keep then .next (a.ports p j a.update (inc j) (add ptr (.num 4)))
    else .ret a.update 0⟩

def book (a : Rotation) (p : Image) : Book :=
  ⟨a.inputs p,[a.beginAt p true true,a.beginAt p true false,a.beginAt p false false],
   a.ports p index value j ptr,
   [a.turn p true true,a.turn p true false,a.turn p false true,a.turn p false false]⟩

structure Args (a : Rotation) where
  mem : Memory
  xs : List Nat
  addr : Nat
  n : Nat
  len : n < 2^32
  raw : addr < 2^32
  mapped : a.view → Slice mem addr xs ∧ xs.length = n

variable {a : Rotation}

def Args.input (v : Args a) (p : Image) : Data :=
  ⟨[(a.arg,if a.view then .slice 32 v.xs else .word v.n)],
    if a.view then [(0,v.addr),(1,v.n)] else [(0,v.n)],p.inst.globals,v.mem⟩

def Args.row (v : Args a) (p : Image) (i x : Nat) : Data :=
  ⟨(a.iv,.word i)::(a.acc,.word x)::(v.input p).slots,
    (a.targetIV,i+1)::(a.targetAcc,x)::
      (if a.view then [(0,v.addr+i*4),(1,v.n)] else [(0,v.n)]),p.inst.globals,v.mem⟩

def Args.r (v : Args a) (i x : Nat) := model v.mem v.xs fun
  | 0 => v.addr | 1 => v.n | 2 => i | 3 => x | _ => sliceWord v.xs i

def Args.inv (v : Args a) (p : Image) (d : Data) :=
  ∃ i x, i < v.n ∧ x < 2^32 ∧ x ≠ a.stop ∧ d = v.row p i x

theorem args (v : Args a) (i x : Nat) (rest : Nat → Nat) :
    base.eval (v.r i x rest).env = v.addr ∧ count.eval (v.r i x rest).env = v.n :=
  ⟨Nat.mod_eq_of_lt v.raw,Nat.mod_eq_of_lt v.len⟩

theorem input_eq (v : Args a) (p : Image) (i x : Nat) (rest : Nat → Nat) :
    (a.inputs p).eval (v.r i x rest) = v.input p := by
  obtain ⟨b,n⟩ := args v i x rest
  cases h : a.view <;>
    simp only [inputs,Ports.eval,Args.input,h,Bool.false_eq_true,ite_true,ite_false,List.map_cons,
      Prod.map_apply,id_eq,Cell.value,b,n,List.map_nil] <;> rfl

theorem row_eq (v : Args a) (p : Image) (r : Model) {i x : Nat} {u z l address : E}
    (common : (a.inputs p).eval r = v.input p) (indexEq : u.eval r.env = i)
    (accEq : z.eval r.env = x) (nextEq : l.eval r.env = i+1)
    (pointer : a.view → address.eval r.env = v.addr+i*4) (n : count.eval r.env = v.n) :
    (a.ports p u z l address).eval r = v.row p i x := by
  have slots := congrArg Data.slots common
  have mem := congrArg Data.mem common
  change (a.inputs p).slots.map (Prod.map id (Cell.value r)) = (v.input p).slots at slots
  change r.mem 0 = v.mem at mem
  cases h : a.view
  · simp only [ports,Ports.eval,Args.row,List.map_cons,Prod.map_apply,id_eq,Cell.value,
      indexEq,accEq,nextEq,h,Bool.false_eq_true,ite_false,List.map_nil,n]
    rw [slots,mem]
  · simp only [ports,Ports.eval,Args.row,List.map_cons,Prod.map_apply,id_eq,Cell.value,
      indexEq,accEq,nextEq,h,ite_true,List.map_nil,n,pointer h]
    rw [slots,mem]

theorem entryLaws (v : Args a) (p : Image) (rest : Nat → Nat) :
    Valid (a.beginAt p (taken v.addr) (taken v.n)).laws (v.r 0 a.seed rest) := by
  let r := v.r 0 a.seed rest
  obtain ⟨b,n⟩ := args v 0 a.seed rest
  apply append.mpr
  constructor
  · by_cases slice : a.view = true
    · rw [ite_eq_left slice]
      obtain ⟨h,len⟩ := v.mapped slice
      have live : Slice (r.mem 0) (base.eval r.env) r.slice := b.symm ▸ h
      have eq := viewGuard_valid live (n := count) (n.trans len.symm)
      change Valid (viewGuard _ _ (taken (base.eval r.env)) (taken v.xs.length)) r at eq
      rw [len] at eq
      simp only [r,b] at eq; exact eq
    · rw [ite_eq_right slice]; exact cons.mpr ⟨congrArg taken n,empty _⟩
  · refine cons.mpr ⟨?_,empty _⟩
    rw [Law.holds,lt,E.make_eval,Op.eval,n,E.eval,test_lt]
    cases v.n <;> rfl

theorem stepLaws (v : Args a) {i x : Nat} (live : i < v.n) (raw : x < 2^32)
    (keep : x ≠ a.stop) (rest : Nat → Nat) : Valid a.laws (v.r i x rest) := by
  let r := v.r i x rest
  obtain ⟨b,n⟩ := args v i x rest
  have ie : index.eval r.env = i := Nat.mod_eq_of_lt (Nat.lt_trans live v.len)
  have xe : value.eval r.env = x := Nat.mod_eq_of_lt raw
  have plus : i+1 < 2^32 := Nat.lt_of_le_of_lt live v.len
  have je : j.eval r.env = i+1 := addOne plus index r ie
  change Valid a.laws r
  change count.eval r.env = v.n at n
  change base.eval r.env = v.addr at b
  rw [laws,append]
  constructor
  · refine cons.mpr ⟨testYes (by rw [ie,n]; exact live),cons.mpr ⟨?_,cons.mpr ⟨?_,
      cons.mpr ⟨?_,empty _⟩⟩⟩⟩
    · rw [Law.holds,eq,E.make_eval,Op.eval,xe,E.eval,test_eq,decide_eq_false keep]
    · rw [Law.holds,ie,E.eval,je,checkedAdd plus]
    · rw [Law.holds,add,E.make_eval,Op.eval,je,E.eval,ie,Nat.add_assoc,
        show 1+(2^32-1) = 2^32 from rfl,Nat.add_mod_right,Nat.mod_eq_of_lt (Nat.lt_trans live v.len)]
  · by_cases view : a.view = true
    · rw [ite_eq_left view]
      obtain ⟨h,len⟩ := v.mapped view
      have lt : i < v.xs.length := len.symm ▸ live
      obtain ⟨addr,load,bound⟩ := h.access lt
      have xeq : item.eval r.env = sliceWord v.xs i := Nat.mod_eq_of_lt bound
      have le : r.slice.length < 2^64 := Nat.lt_trans h.length (by decide)
      refine cons.mpr ⟨⟨len.trans n.symm,le⟩,cons.mpr ⟨?_,cons.mpr ⟨?_,empty _⟩⟩⟩
      · rw [Law.holds,ie,xeq]; exact ⟨lt,le,rfl⟩
      · rw [Law.holds,ptr,indexAddress b ie addr,xeq]; exact load
    · rw [ite_eq_right view]; exact empty _

theorem sound {k : Graph} {q : Point} (shape : a.soundShape)
    (checked : (a.book k.p).Checked k q) (v : Args a) (fits : Fits k.p v.mem) (m : BIR.Mode) :
    Setup.Certified k q (v.input k.p) m clean := by
  let u : Setup := ⟨k,q,v.input k.p,m,clean,v.inv k.p⟩
  apply Setup.certify u
  · let c := a.beginAt k.p (taken v.addr) (taken v.n)
    have mem : c ∈ (a.book k.p).entries := by
      cases ea : taken v.addr <;> cases en : taken v.n <;> simp [c,book,ea,en]
      by_cases view : a.view = true
      · obtain ⟨h,len⟩ := v.mapped view
        have z : v.addr = 0 := Decidable.of_not_not (of_decide_eq_false ea)
        have zero := h.null.resolve_right (fun ne => ne z)
        rw [len] at zero
        rw [zero] at en; contradiction
      · exact .inl (by simp [beginAt,view])
    apply executeCase checked.start (v.r 0 a.seed) c mem
      (fun r => ⟨rfl,input_eq ..,fun _ => fits,entryLaws v k.p r⟩)
    intro r s i post
    by_cases active : taken v.n = true
    · simp only [c,beginAt,active,ite_true] at post
      apply Setup.next _ post
      refine ⟨0,a.seed,Nat.pos_of_ne_zero (of_decide_eq_true active),shape.1,shape.2.1,?_⟩
      exact row_eq v k.p _ (input_eq ..) rfl rfl rfl
        (fun _ => by rw [(args ..).1,Nat.zero_mul,Nat.add_zero]) (args ..).2
    · simp only [c,beginAt,ite_eq_right active] at post
      exact Setup.ret (.refl ..) post
  · rintro h mem _ ⟨i,x,live,raw,keep,rfl⟩
    let f := v.r i x
    let y := a.update.eval (f blank.answer).env
    let more := decide (i+1 < v.n)
    let cont := decide (y ≠ a.stop)
    have val (r) : a.update.eval (f r).env = y := independent_eval shape.2.2.2 _ _ rfl
    have ie (r) : index.eval (f r).env = i := Nat.mod_eq_of_lt (Nat.lt_trans live v.len)
    have je (r) : j.eval (f r).env = i+1 := addOne (Nat.lt_of_le_of_lt live v.len) _ _ (ie r)
    have address (r) (g : a.view) : ptr.eval (f r).env = v.addr+i*4 :=
      indexAddress (args v i x r).1 (ie r)
        (((v.mapped g).1.access (i := i) (by rw [(v.mapped g).2]; exact live)).1)
    have present : a.turn k.p more cont ∈ (a.book k.p).iterations := by
      cases more <;> cases cont <;> simp [book]
    apply executeCase (checked.cycle h mem) f _ present
    · intro r
      have n : count.eval (f r).env = v.n := (args v i x r).2
      refine ⟨rfl,row_eq v k.p _ (input_eq ..) (ie r) (Nat.mod_eq_of_lt raw) (je r)
        (address r) n,fun _ => fits,append.mpr ⟨append.mpr ⟨stepLaws v live raw keep r,
          commute_valid _ _⟩,?_⟩⟩
      have l : (Law.test (lt j count) more).holds (f r) := by
        rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,je,n]
      have e : (Law.test (eq a.update (.num a.stop)) (!cont)).holds (f r) := by
        rw [Law.holds,eq,E.make_eval,Op.eval,test_eq,val,E.eval]
        unfold cont
        by_cases z : y = a.stop
        · rw [z]; simp
        · rw [decide_eq_false z,decide_eq_true z]; rfl
      have ne := testInv e
      rw [Bool.not_not] at ne
      exact cons.mpr ⟨testInv l,cons.mpr ⟨l,cons.mpr ⟨ne,cons.mpr ⟨e,empty _⟩⟩⟩⟩
    · intro r s b post
      by_cases run : (more && cont) = true
      · obtain ⟨lt,ne⟩ := Bool.and_eq_true_iff.mp run
        have next : i+1 < v.n := of_decide_eq_true lt
        simp only [turn,run,ite_true] at post
        apply Setup.next _ post
        refine ⟨i+1,y,next,E.small _ shape.2.2.1,of_decide_eq_true ne,
          row_eq v k.p _ (input_eq ..) (je r) (val r)
            (addOne (Nat.lt_of_le_of_lt next v.len) _ _ (je r)) ?_ (args v i x r).2⟩
        intro g
        have small := ((v.mapped g).1.access (i := i+1) (by rw [(v.mapped g).2]; exact next)).1
        rw [add,E.make_eval,Op.eval,address r g,E.eval,Nat.add_assoc,← Nat.succ_mul,Nat.mod_eq_of_lt small]
      · simp only [turn,ite_eq_right run] at post
        exact Setup.ret (.refl ..) post

end Rotation
end Oath.Wasm.LLVM.Loops
