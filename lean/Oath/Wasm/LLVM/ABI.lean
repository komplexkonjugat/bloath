import Oath.Wasm.LLVM.Issue
import Oath.BIR.Generic.ReleaseLink

/- Bind the exported function and its scalar ABI to the decoded release
   link. A wire word is checked at its source width before passing it in
   a Wasm register. The web extent guard below applies to descriptors;
   this scalar fragment declines all non-word parameters. -/
namespace Oath.Wasm.LLVM
open BIR.Generic
open BIR.Opt.Release (Arg Param Platform)
set_option backward.match.sparseCases false

structure Lane where
  slot : Nat
  width : Nat
  ty : Val
  deriving DecidableEq

def shape : BIR.Generic.Entry.Atom → Option (Nat × Val)
  | .boolean => some (1,.i32)
  | .number t =>
    if 0 < t.bits ∧ t.bits ≤ 64 then some (t.bits,if t.bits ≤ 32 then .i32 else .i64) else none
  | .float 32 => some (32,.f32)
  | .float 64 => some (64,.f64)
  | _ => none

def lane (m : V31.Module) (f : V31.Function) (p : V31.Parameter) : Option Lane := do
  let t ← BIR.Generic.Entry.parameter m f p
  guard (t.shape = .value ∨ t.shape = .moved)
  let (w,ty) ← shape t.atom
  return ⟨p.slot,w,ty⟩

def params (xs : List Lane) := xs.map fun x => (x.slot,Param.word x.width)

def vars : List Lane → Nat → List V
  | [],_ => []
  | a::xs,i => ⟨a.ty,.param a.width i⟩::vars xs (i+1)

def actual (ρ : Env) (xs : List Lane) (i : Nat) :=
  (vars xs i).map fun v => Arg.word (v.e.eval ρ)

def valid (xs : List Lane) (args : List Arg) :=
  (⟨0,[],params xs⟩ : BIR.Opt.Release.Export).valid .web args

theorem valid_cons (x : Lane) (xs : List Lane) (a : Arg) (args : List Arg) :
    valid (x::xs) (a::args) ↔ BIR.Opt.Release.accepts .web (.word x.width) a ∧ valid xs args := by
  simp only [valid,BIR.Opt.Release.Export.valid,params,List.map_cons,List.zip_cons_cons,
    List.length_cons,List.all_cons,Nat.succ.injEq,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1,decide_eq_true h.1,h.2.2⟩,
    fun h => ⟨of_decide_eq_true h.2.1,h.1,h.2.2⟩⟩

theorem fits (xs : List Lane) (ρ : Env) (i : Nat) : valid xs (actual ρ xs i) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [actual,vars,List.map_cons,valid_cons]
    exact ⟨decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos _)),ih (i+1)⟩

theorem actual_eq (xs : List Lane) (ρ σ : Env) (i : Nat) (eq : ∀ j, i ≤ j → ρ.arg j = σ.arg j) :
    actual ρ xs i = actual σ xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    change Arg.word (ρ.arg i % _)::actual ρ xs (i+1) = Arg.word (σ.arg i % _)::actual σ xs (i+1)
    rw [eq i (Nat.le_refl _),ih (i+1) fun _ h => eq _ (Nat.le_of_succ_le h)]

theorem represent {xs : List Lane} {args : List Arg} (h : valid xs args) (i : Nat) :
    ∃ ρ, actual ρ xs i = args := by
  induction xs generalizing args i with
  | nil =>
    cases args with
    | nil => exact ⟨blank,rfl⟩
    | cons => contradiction
  | cons a xs ih =>
    cases args with
    | nil => contradiction
    | cons b args =>
      obtain ⟨word,tail⟩ := (valid_cons ..).mp h
      cases b with
      | view => contradiction
      | word n =>
        obtain ⟨ρ,rfl⟩ := ih tail (i+1)
        let σ : Env := {ρ with arg := fun j => if i = j then n else ρ.arg j}
        refine ⟨σ,?_⟩
        change Arg.word (σ.arg i % 2^a.width)::actual σ xs (i+1) = _
        rw [actual_eq xs σ ρ (i+1) fun j lt => ite_eq_right (Nat.ne_of_lt lt)]
        simp only [σ,ite_true,Nat.mod_eq_of_lt (show n < 2^a.width from of_decide_eq_true word)]

theorem view_limit {base : Nat} {xs : List Nat} {size : Option Nat}
    (h : BIR.Opt.Release.accepts .web (.view size) (.view base xs)) :
    xs.length ≤ 536870911 ∧ base+4*xs.length < 2^32 ∧ BIR.Opt.Release.lowWord xs.length = xs.length :=
  (BIR.Opt.Release.web_extent (base := base) (n := xs.length)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

structure ABI where
  id : Nat
  symbol : Bytes
  inputs : List Lane
  result : Val
  deriving DecidableEq

def ABI.entry (a : ABI) : BIR.Opt.Release.Export := ⟨a.id,a.symbol,params a.inputs⟩

def ABI.bind (m : V31.Module) (key : Bytes) : Option ABI := do
  guard (m.abi = .library ∧ m.target = Platform.web.name)
  let [f] := m.frames.filter (fun f => f.fn.id == m.entry) | none
  guard (f.fn.tail.exportName = some key)
  let args ← f.fn.params.mapM (lane m f.fn)
  let t ← V31.nth m.types f.fn.result
  let (_,r) ← shape (← BIR.Generic.Entry.atom t)
  let a := ABI.mk m.entry key args r
  guard (BIR.Opt.Release.exportAt m (m.entry,key) = some a.entry)
  return a

theorem ABI.bound {a : ABI} {m : V31.Module} {key : Bytes} (h : ABI.bind m key = some a) :
    m.abi = .library ∧ m.target = Platform.web.name ∧ a.id = m.entry ∧ a.symbol = key ∧
    BIR.Opt.Release.exportAt m (m.entry,key) = some a.entry ∧
    ∃ f ∈ m.frames, f.fn.id = m.entry ∧ f.fn.tail.exportName = some key := by
  obtain ⟨_,pre,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i f eq
  obtain ⟨_,exportName,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨args,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simp only [guard] at pre exportName ok
  split at pre <;> try contradiction
  split at exportName <;> try contradiction
  split at ok <;> try contradiction
  have mem := List.mem_filter.mp (show f ∈ m.frames.filter (fun f => f.fn.id == m.entry) by
    rw [eq]; exact .head _)
  exact ⟨(by assumption : m.abi = .library ∧ m.target = Platform.web.name).1,
    (by assumption : m.abi = .library ∧ m.target = Platform.web.name).2,rfl,rfl,by assumption,
    f,mem.1,Nat.eq_of_beq_eq_true mem.2,by assumption⟩

def ABI.args (a : ABI) := vars a.inputs 0

def ABI.src (a : ABI) : B :=
  let slots := ((params a.inputs).map Prod.fst).zip a.args
  ⟨a.id,0,0,fun
    | .reg _ => none
    | .slot i => (slots.lookup i).map V.e⟩

theorem ABI.start (a : ABI) (ρ : Env) (mode : BIR.Mode) :
    a.src.start ρ mode = a.entry.start (actual ρ a.inputs 0) mode := by
  unfold src B.start B.eval BIR.Opt.Release.Export.start entry
  simp only
  congr 4
  funext loc
  cases loc with
  | reg => rfl
  | slot i =>
    simp only [actual,args,List.zip_map_right]
    generalize (List.zip _ _) = pairs
    induction pairs with
    | nil => rfl
    | cons p _ ih =>
      obtain ⟨j,v⟩ := p
      simp only [List.map_cons,Prod.map_apply,id_eq,List.lookup_cons]
      cases i == j <;> first | exact ih | rfl

def ABI.root (a : ABI) (code : BIR.Generic.Code) (physical base : Nat) : Root where
  spec := ⟨code,a.id,physical,base,a.result⟩
  src := a.src
  owner := rfl
  inputs := by
    intro ρ i b
    have same : a.src.start (E.extend ρ i b) .frozen = a.src.start ρ .frozen := by
      rw [a.start]
      rw [actual_eq a.inputs (E.extend ρ i b) ρ 0 fun _ _ => rfl]
      exact (a.start ρ .frozen).symm
    exact BIR.Generic.Control.run.inj (congrArg Prod.fst same)

end Oath.Wasm.LLVM
