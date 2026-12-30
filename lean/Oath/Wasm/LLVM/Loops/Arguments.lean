import Oath.Wasm.LLVM.Loops.Reservation

/- A view comes from the decoded release signature. The host supplies
   memory at the allocated geometry and the scalar elements witnessed by
   its four-byte little-endian loads. All other bytes are arbitrary. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Opt.Release (Arg Param accepts web_extent)
open Structural.Linear (Cells)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

abbrev Params := List (Nat × Param)

def words : List Arg → List Nat
  | [] => []
  | .word x::tail => x::words tail
  | .view base xs::tail => base::xs.length::words tail

def Mapped (mem : Memory) (args : List Arg) :=
  ∀ b xs, Arg.view b xs ∈ args → Cells mem b .full xs.length (BIR.Generic.sliceWord xs)

theorem slice {mem : Memory} {args : List Arg} {base : Nat} {xs : List Nat}
    (mapped : Mapped mem args) (memArg : Arg.view base xs ∈ args)
    (valid : accepts .web (.view none) (.view base xs)) :
    Slice mem base xs ∧ BIR.Opt.Release.lowWord xs.length = xs.length := by
  obtain ⟨null,cap,stop,faithful⟩ := web_extent (base := base) (n := xs.length)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  exact ⟨⟨null,cap,stop,mapped _ _ memArg⟩,faithful⟩

def root (f : Definition) : Point :=
  ⟨0,f,f.body.ops,[],List.range f.sig.params.length⟩

def data (p : Image) (ps : Params) (args : List Arg) (mem : Memory) : Data :=
  ⟨((ps.map Prod.fst).zip args).map (Prod.map id Arg.datum),
    (words args).zipIdx.map Prod.swap,p.inst.globals,mem⟩

def actual (args : List Arg) := (words args).map (word .i32)

def initial (p : Image) (f : Definition) (mem : Memory) (args : List Arg) : State :=
  ⟨{p.inst with stores := [],memory := some mem},[.i32],
    .run ⟨f,f.body.ops,(actual args).zipIdx.map Prod.swap,[],[]⟩ []⟩

def Launched (p : Image) (spec : Spec) (f : Definition) (ps : Params)
    (area : Area) (args : List Arg) (mem : Memory) (mode : BIR.Mode) :=
  types (actual args) = f.sig.params ∧
  ∃ link : Simulation spec.code (Goal spec mode mem p.inst.globals area),
    link.cut (initial p f mem args) ((BIR.Opt.Release.Export.mk spec.id [] ps).start args mode)

def Universal (p : Image) (spec : Spec) (f : Definition) (ps : Params) (area : Area) :=
  ∀ args, (BIR.Opt.Release.Export.mk spec.id [] ps).valid .web args → ∀ mem, Fits p mem → Mapped mem args →
    ∀ mode, Launched p spec f ps area args mem mode

theorem launch {k : Graph} {f ps args mem mode area}
    (cert : Setup.Certified k (root f) (data k.p ps args mem) mode area)
    (ty : types (actual args) = f.sig.params)
    (regs : (actual args).zipIdx.map Prod.swap =
      (data k.p ps args mem).locals (root f) (fun _ => 0)) :
    Launched k.p k.spec f ps area args mem mode := by
  obtain ⟨link,ok⟩ := cert
  refine ⟨ty,link,ok ⟨_,fun _ => 0,?_,rfl,?_⟩⟩
  · intro i x h
    rw [data,lookup_map] at h
    exact h
  · rw [initial,regs]; rfl

theorem arg_one {e : BIR.Opt.Release.Export} {args : List Arg} {i p}
    (sig : e.params = [(i,p)]) (ok : e.valid .web args) :
    ∃ x, args = [x] ∧ accepts .web p x := by
  obtain ⟨len,typed⟩ := Bool.and_eq_true_iff.mp ok
  rw [sig] at len typed
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (of_decide_eq_true len)
  exact ⟨a,rfl,(Bool.and_eq_true_iff.mp typed).1⟩

theorem arg_two {e : BIR.Opt.Release.Export} {args : List Arg} {i j p u}
    (sig : e.params = [(i,p),(j,u)]) (ok : e.valid .web args) :
    ∃ x y, args = [x,y] ∧ accepts .web p x ∧ accepts .web u y := by
  obtain ⟨len,typed⟩ := Bool.and_eq_true_iff.mp ok
  rw [sig] at len typed
  cases args with
  | nil => contradiction
  | cons x tail =>
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj (of_decide_eq_true len))
    exact ⟨x,y,rfl,(Bool.and_eq_true_iff.mp typed).1,
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp typed).2).1⟩

theorem rotate {a : Rotation} {k : Graph} {f : Definition}
    (checked : (a.book k.p).Checked k (root f)) (shape : a.soundShape)
    (sig : f.sig.params = if a.view then [.i32,.i32] else [.i32]) :
    Universal k.p k.spec f [(a.arg,if a.view then .view none else .word 32)] clean := by
  intro args valid mem fits mapped mode
  by_cases view : a.view = true
  · rw [ite_eq_left view] at sig valid ⊢
    obtain ⟨x,rfl,h⟩ := arg_one rfl valid
    cases x with
    | word => contradiction
    | view b xs =>
      have s := (slice mapped (.head _) h).1
      let v : Rotation.Args a := ⟨mem,xs,b,xs.length,s.length,s.address,fun _ => ⟨s,rfl⟩⟩
      have eq : data k.p [(a.arg,.view none)] [.view b xs] mem = v.input k.p := by
        rw [Rotation.Args.input,ite_eq_left view,ite_eq_left view]; rfl
      apply launch (k := k)
      · rw [eq]; exact Rotation.sound shape checked v fits mode
      · rw [sig]; rfl
      · rw [Data.locals,root,sig]; rfl
  · rw [ite_eq_right view] at sig valid ⊢
    obtain ⟨x,rfl,h⟩ := arg_one rfl valid
    cases x with
    | view => contradiction
    | word n =>
      let v : Rotation.Args a := ⟨mem,[],0,n,of_decide_eq_true h,by decide,fun t => False.elim (view t)⟩
      have eq : data k.p [(a.arg,.word 32)] [.word n] mem = v.input k.p := by
        rw [Rotation.Args.input,ite_eq_right view,ite_eq_right view]; rfl
      apply launch (k := k)
      · rw [eq]; exact Rotation.sound shape checked v fits mode
      · rw [sig]; rfl
      · rw [Data.locals,root,sig]; rfl

theorem search {a : Search} {k : Graph} {f : Definition}
    (checked : (a.book k.p).Checked k (root f)) (sig : f.sig.params = [.i32,.i32,.i32]) :
    Universal k.p k.spec f [(a.view,.view none),(a.needle,.word 32)] clean := by
  intro args valid mem fits mapped mode
  obtain ⟨x,y,rfl,h,g⟩ := arg_two rfl valid
  cases x with
  | word => contradiction
  | view b xs =>
    cases y with
    | view => contradiction
    | word n =>
      let v : Search.Args := ⟨mem,xs,b,n,of_decide_eq_true g,(slice mapped (.head _) h).1⟩
      apply launch (k := k)
      · exact Search.sound checked v fits mode
      · rw [sig]; rfl
      · rw [Data.locals,root,sig]; rfl

theorem owned {a : Owned} {k : Graph} {f : Definition}
    (checked : (a.book k.p k.spec).Checked k (root f)) (shape : a.soundShape k)
    (sig : f.sig.params = [.i32,.i32]) :
    Universal k.p k.spec f [(a.len,.word 32),(a.probe,.word 32)] a.area := by
  intro args valid mem fits _ mode
  obtain ⟨x,y,rfl,h,g⟩ := arg_two rfl valid
  cases x with
  | view => contradiction
  | word n =>
    cases y with
    | view => contradiction
    | word i =>
      let v : Owned.Args := ⟨mem,n,i,of_decide_eq_true h,of_decide_eq_true g⟩
      apply launch (k := k)
      · exact Owned.sound shape checked v fits mode
      · rw [sig]; rfl
      · rw [Data.locals,root,sig]; rfl

-- Only data computed from the actual subject reaches the book checker.
-- The area is fixed independently, so changing a stack allocation cannot
-- grant the checker permission to overwrite additional caller bytes.
def review (p : Image) (spec : Spec) (f : Definition) (ps : Params) (area : Area) :
    Check (Universal p spec f ps area) := do
  let head ← Plan.header spec
  let a := Plan.mk p spec (root f) head
  let graph := fun points => Graph.mk p spec head points
  match ps with
  | [(i,param)] =>
    let r ← a.rotate i (decide (param = .view none))
    let b := r.book p
    let k := graph (← a.cuts b)
    if h : [(i,param)] = [(r.arg,if r.view then .view none else .word 32)] ∧ area = clean ∧
        f.sig.params = (if r.view then [.i32,.i32] else [.i32]) ∧ r.soundShape ∧
        b.accept k a.entry then
      return ⟨by
        rw [h.1,h.2.1]
        exact rotate (k := k) (a := r) (Book.validated h.2.2.2.2) h.2.2.2.1 h.2.2.1⟩
    else none
  | [(i,.view none),(j,.word 32)] =>
    let r ← a.search i j
    let b := r.book p
    let k := graph (← a.cuts b)
    if h : ([(i,.view none),(j,.word 32)] : Params) = [(r.view,.view none),(r.needle,.word 32)] ∧ area = clean ∧
        f.sig.params = [.i32,.i32,.i32] ∧ b.accept k a.entry then
      return ⟨by
        rw [h.1,h.2.1]; exact search (k := k) (a := r) (Book.validated h.2.2.2) h.2.2.1⟩
    else none
  | [(i,.word 32),(j,.word 32)] =>
    let r ← a.owned i j
    let b := r.book p spec
    let k := graph (← a.cuts b)
    if h : ([(i,.word 32),(j,.word 32)] : Params) = [(r.len,.word 32),(r.probe,.word 32)] ∧ area = r.area ∧
        f.sig.params = [.i32,.i32] ∧ r.soundShape k ∧ b.accept k a.entry then
      return ⟨by
        rw [h.1,h.2.1]
        exact owned (k := k) (a := r) (Book.validated h.2.2.2.2) h.2.2.2.1 h.2.2.1⟩
    else none
  | _ => none

end Oath.Wasm.LLVM.Loops
