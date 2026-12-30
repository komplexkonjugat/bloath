import Oath.X64.LLVM.Loops.Bridge

/- The slice descriptor occupies two integer channels. Neither word
   is narrowed at entry. Other parameters retain the scalar ABI's
   unspecified high bits. All result widths come from the linked type. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.BIR (Loc)
open Oath.BIR.Generic (sliceWord)
open Oath.BIR.Generic.V31 (nth)
open Oath.BIR.Opt.Release (Arg Export Param Platform exportAt)
open Oath.X64.LLVM.Target (Image)
open Replay (Host)
set_option backward.match.sparseCases false

structure Interface where
  view : Option Nat
  words : List (Nat × Nat)
  width : Nat
  deriving DecidableEq

def pointer := Expr.arg 0 64
def length := Expr.arg 1 64
def scalar (p : Nat × Nat) := Expr.arg (p.1+2) p.2
def params (ps : List (Nat × Nat)) := ps.map fun (i,w) => (i,Param.word w)
def scalars (ps : List (Nat × Nat)) (ρ : Inputs) := ps.map fun p => Arg.word ((scalar p).eval ρ)
def bindings (ps : List (Nat × Nat)) := ps.map fun p => (Loc.slot p.1,scalar p)

def Interface.exported (g : Interface) (id : Nat) (name : Octets) : Export :=
  ⟨id,name.map UInt8.toNat,match g.view with
    | none => params g.words
    | some i => (i,.view none) :: params g.words⟩

def Interface.args (g : Interface) (ρ : Inputs) (xs : List Nat) : List Arg :=
  match g.view with
  | none => scalars g.words ρ
  | some _ => .view (pointer.eval ρ) xs :: scalars g.words ρ

def Interface.channels (g : Interface) :=
  let ps := g.words.map fun (i,w) => (i+2,w)
  if g.view.isSome then (0,64)::(1,64)::ps else ps

def Interface.abi (g : Interface) : ABI :=
  ⟨(g.channels.zip SysV.integers).map (fun ((i,w),reg) => ⟨i,w,.integer reg⟩),g.width,false⟩

def Interface.fresh (g : Interface) := g.words.foldl (fun k p => max k (p.1+3)) 2
def Interface.seed (g : Interface) (e : Image) (stale : Bool) : Point :=
  let file := Target.initial g.abi e.elf.entry.value stale
  match g.view with
  | none => ⟨⟨0,0,bindings g.words,.empty,.reg 0⟩,[],g.fresh,file,none,0⟩
  | some i => ⟨⟨0,0,bindings g.words,.slice pointer length,.slot i⟩,
      [.extent pointer length],g.fresh,file,none,0⟩

def Interface.unique (g : Interface) :=
  (g.words.map Prod.fst).Nodup ∧ ∀ i, g.view = some i → i ∉ g.words.map Prod.fst

local instance : LawfulBEq Nat where
  rfl := Nat.beq_refl _
  eq_of_beq := Nat.eq_of_beq_eq_true

def Interface.valid (g : Interface) :=
  g.abi.valid && decide (g.channels.length ≤ SysV.integers.length ∧ (g.words.map Prod.fst).Nodup) &&
    g.view.all fun i => decide (i ∉ g.words.map Prod.fst)

theorem Interface.distinct (g : Interface) (h : g.valid) : g.abi.valid ∧ g.unique := by
  obtain ⟨a,other⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨valid,nd⟩ := Bool.and_eq_true_iff.mp a
  refine ⟨valid,(of_decide_eq_true nd).2,?_⟩
  intro i hi
  rw [hi] at other
  exact of_decide_eq_true other

def signature (m : BIR.Generic.V31.Module) (name : Octets) : Option Interface := do
  let frame ← m.frames.find? (·.fn.id == m.entry)
  let fn := frame.fn
  let .number result ← nth m.types fn.result | none
  guard (fn.params.all fun p => match nth m.types p.ty with
    | some (.number _) | some (.slice _) => true
    | _ => false)
  let key := name.map UInt8.toNat
  let ex ← exportAt m (m.entry,key)
  let (view,ps) := match ex.params with
    | (i,.view none)::ps => (some i,ps)
    | ps => (none,ps)
  let words ← ps.mapM fun (i,t) => match t with | .word w => some (i,w) | _ => none
  let g : Interface := ⟨view,words,result.bits⟩
  Option.guard (fun _ => g.valid && decide (m.abi = .library ∧ m.target = Platform.linux.name ∧
      fn.tail.exportName = some key ∧ ex = g.exported m.entry name) && !m.usesProcess &&
    !m.usesArena && m.consts.isEmpty && m.services.isEmpty && m.runtime.isEmpty) g

theorem signature_ok (ok : signature m name = some g) :
    g.abi.valid = true ∧ g.unique ∧ m.abi = .library ∧ m.target = Platform.linux.name ∧
    ∃ frame ∈ m.frames, frame.fn.id = m.entry ∧ frame.fn.tail.exportName = some (name.map UInt8.toNat) ∧
      exportAt m (m.entry,name.map UInt8.toNat) = some (g.exported m.entry name) ∧
      ∃ t, nth m.types frame.fn.result = some (.number t) ∧ t.bits = g.width := by
  obtain ⟨f,mem,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨kind,ty,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases kind <;> try contradiction
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ex,exp,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl,test⟩ := Option.guard_eq_some_iff.mp rest
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨h,abi,target,field,eq⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := test
  obtain ⟨valid,unique⟩ := Interface.distinct _ h
  have hit := List.find?_some mem
  exact ⟨valid,unique,abi,target,f,List.mem_of_find?_eq_some mem,Nat.eq_of_beq_eq_true hit,
    field,exp.trans (congrArg some eq),_,ty,rfl⟩

def Domain (g : Interface) (b : World) (lo : Int) (xs : List Nat) :=
  g.view.isSome = true → Platform.linux.extent (pointer.eval b.arg) xs.length = true ∧
    length.eval b.arg = xs.length ∧ (xs.all fun x => x < 2^32) = true ∧
    Borrowed b lo (pointer.eval b.arg) xs

variable {g : Interface} {b : World} {h : Host} {xs : List Nat} {lo : Int}

theorem valid_words (ps : List (Nat × Nat)) (ρ : Inputs) :
    ((params ps).zip (scalars ps ρ)).all (fun (p,a) => BIR.Opt.Release.accepts .linux p.2 a) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos p.2)),ih⟩

theorem Domain.valid (v : Domain g b lo xs) (id name) :
    (g.exported id name).valid .linux (g.args b.arg xs) := by
  unfold Export.valid Interface.exported Interface.args
  cases eq : g.view with
  | none =>
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simp [params,scalars]),valid_words ..⟩
  | some i =>
    obtain ⟨extent,_,words,_⟩ := v (by rw [eq]; rfl)
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simp [params,scalars]),?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨extent,rfl⟩,words⟩,valid_words ..⟩

def arguments (ps : List (Nat × Nat)) (ρ : Inputs) :=
  ((params ps).map Prod.fst).zip (scalars ps ρ)

theorem arg_get (nd : (ps.map Prod.fst).Nodup) (ρ : Inputs) (mem : p ∈ ps) :
    (arguments ps ρ).lookup p.1 = some (.word ((scalar p).eval ρ)) := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|old
    · change ((p.1,Arg.word _) :: arguments qs ρ).lookup p.1 = _
      rw [List.lookup_cons,show (p.1 == p.1) = true from Nat.beq_refl _]
    have diff : p.1 ≠ q.1 := fun eq => ne (eq ▸ List.mem_map_of_mem old)
    change ((q.1,Arg.word _) :: arguments qs ρ).lookup p.1 = _
    rw [List.lookup_cons,show (p.1 == q.1) = false from Bool.eq_false_iff.mpr
      (fun test => diff (Nat.eq_of_beq_eq_true test))]
    exact ih tail old

theorem slice_small (ok : (xs.all fun x => x < 2^32) = true) (lt : i < xs.length) :
    sliceWord xs i < 2^32 := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨sm,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i
    · exact of_decide_eq_true sm
    · exact ih tail (Nat.lt_of_succ_lt_succ lt)

theorem entry_rel (init : Installed b h g.abi) (stale : b.stale = flag) :
    Rel b none 0 (blank (g.seed b.image flag).file) b.start := by
  subst flag
  have rel := init.initial.2
  have result : Rel b none 0 (blank (Target.initial g.abi b.image.elf.entry.value b.stale)) b.start :=
    {rel with flags := unknown _ _,vec := fun _ => trivial,jump := fun _ e => nomatch e}
  unfold Interface.seed
  cases g.view <;> exact result

theorem entry_ok (nd : g.unique) (init : Installed b h g.abi) (v : Domain g b lo xs)
    (safe : Safe b lo b.start.core.mem) (id name mode) :
    Aligned b id mode lo (g.seed b.image b.stale) {cpu := b.start}
      ((g.exported id name).start (g.args b.arg xs) mode) := by
  have rel := entry_rel init rfl
  refine ⟨rfl,safe,b.arg,?_⟩
  unfold Interface.seed Interface.exported Interface.args at *
  cases eq : g.view <;> rw [eq] at rel
  case none =>
    refine ⟨_,.empty,rfl,⟨.empty,fun ne => False.elim (ne rfl),?_⟩,(fun _ e => nomatch e),.empty,rel⟩
    intro p mem
    obtain ⟨q,old,rfl⟩ := List.mem_map.mp mem
    exact congrArg (Option.map Arg.datum) (arg_get nd.1 b.arg old)
  case some i =>
    obtain ⟨extent,len,words,data⟩ := v (by rw [eq]; rfl)
    have small : xs.length < 2^64 := len ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    refine ⟨_,.slice (pointer.eval b.arg) xs,rfl,⟨.slice rfl len small (fun _ => slice_small words),?_,?_⟩,
      ?_,.slice data,rel⟩
    · intro _
      change (List.lookup i ((i,Arg.view _ xs) :: arguments g.words b.arg)).map Arg.datum = _
      rw [List.lookup_cons,show (i == i) = true from Nat.beq_refl _]; rfl
    · intro p mem
      obtain ⟨q,old,rfl⟩ := List.mem_map.mp mem
      have diff : q.1 ≠ i := fun same => nd.2 _ eq (same ▸ List.mem_map_of_mem old)
      change (List.lookup q.1 ((i,Arg.view _ xs) :: arguments g.words b.arg)).map Arg.datum = _
      rw [List.lookup_cons,show (q.1 == i) = false from Bool.eq_false_iff.mpr
        (fun test => diff (Nat.eq_of_beq_eq_true test)),arg_get nd.1 _ old]
      rfl
    · intro f mem
      cases List.mem_singleton.mp mem
      change Platform.linux.extent _ (length.eval b.arg) = true
      rw [len]; exact extent

end Oath.X64.LLVM.Loops
