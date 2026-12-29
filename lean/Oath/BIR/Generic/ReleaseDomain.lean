import Oath.BIR.Generic.Entry
import Oath.BIR.Generic.Project

/- Entry representations for the four-byte view ABI and scalar words.
   Descriptor arithmetic is over mathematical naturals, before any narrowing.
   Mapping the represented data into live target memory is a separate step. -/
namespace Oath.BIR.Opt.Release
open Generic
set_option backward.match.sparseCases false

inductive Platform where
  | web | linux
  deriving DecidableEq

-- wasm32-unknown-unknown and x86_64-unknown-linux-gnu, respectively.
def Platform.name : Platform → List Nat
  | .web => [119,97,115,109,51,50,45,117,110,107,110,111,119,110,45,117,110,107,110,111,119,110]
  | .linux => [120,56,54,95,54,52,45,117,110,107,110,111,119,110,45,108,105,110,117,120,45,103,110,117]

def Platform.extent (arch : Platform) (base n : Nat) : Bool :=
  decide (n = 0 ∨ base ≠ 0) && match arch with
  | .web => decide (n ≤ 536870911 ∧ base + 4*n < 2^32)
  | .linux => decide (n < 2^48 ∧ base + 4*n < 2^64)

-- The source's to_u32() search bound. Do not truncate the descriptor
-- before validating it, even when the search performs no iterations.
def lowWord (n : Nat) := n % 2^32

theorem web_extent (ok : Platform.web.extent base n) :
    (n = 0 ∨ base ≠ 0) ∧ n ≤ 536870911 ∧ base + 4*n < 2^32 ∧ lowWord n = n := by
  obtain ⟨nz,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cap,stop⟩ := of_decide_eq_true h
  exact ⟨of_decide_eq_true nz,cap,stop,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))⟩

theorem linux_extent (ok : Platform.linux.extent base n) :
    (n = 0 ∨ base ≠ 0) ∧ n < 2^48 ∧ base + 4*n < 2^64 := by
  obtain ⟨nz,h⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true nz,of_decide_eq_true h⟩

inductive Param where
  | word (width : Nat)
  | view (size : Option Nat)
  deriving DecidableEq

def parameter (m : V31.Module) (f : V31.Function) (p : V31.Parameter) : Option (Nat × Param) := do
  let t ← Entry.parameter m f p
  match t.shape,t.atom with
  | .value,.number ty | .moved,.number ty => return (p.slot,.word ty.bits)
  | .value,.boolean | .moved,.boolean => return (p.slot,.word 1)
  | .value,.float width => return (p.slot,.word width)
  | .slice,.number ⟨32,_⟩ => return (p.slot,.view none)
  | .array n,.number ⟨32,_⟩ => return (p.slot,.view (some n))
  | _,_ => none

structure Export where
  id : Nat
  symbol : List Nat
  params : List (Nat × Param)
  deriving DecidableEq

inductive Arg where
  | word (value : Nat)
  | view (base : Nat) (data : List Nat)

def Arg.datum : Arg → Datum
  | .word x => .word x
  | .view _ xs => .slice 32 xs

def accepts (arch : Platform) : Param → Arg → Bool
  | .word w,.word x => decide (x < 2^w)
  | .view size,.view base xs =>
    arch.extent base xs.length && size.all (· == xs.length) && xs.all (· < 2^32)
  | _,_ => false

def Export.valid (e : Export) (arch : Platform) (args : List Arg) :=
  decide (args.length = e.params.length) &&
    (e.params.zip args).all fun (p,a) => accepts arch p.2 a

theorem Export.single {e : Export} (sig : e.params = [(slot,Param.word width)]) (ok : e.valid arch args) :
    ∃ x, args = [.word x] ∧ x < 2^width := by
  obtain ⟨len,typed⟩ := Bool.and_eq_true_iff.mp ok
  rw [sig] at len typed
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (of_decide_eq_true len)
  cases a with
  | word x => exact ⟨x,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp typed).1⟩
  | view => contradiction

def Export.start (e : Export) (args : List Arg) (mode : Mode) : Config :=
  let slots := (e.params.map Prod.fst).zip args
  let get : Generic.Values := fun
    | .reg _ => none
    | .slot i => (slots.lookup i).map Arg.datum
  (.run ⟨e.id,⟨0,0,get⟩,[]⟩,{memory := .empty,mode})

-- Selection partitions the ABI domain. Exclusion never removes a call
-- from the set of starts whose entire prefixes must be covered.
structure Domain where
  arch : Platform
  inside : Export → List Arg → Bool

def Domain.starts (d : Domain) (entries : List Export) (i : Config) :=
  ∃ e ∈ entries, ∃ args, e.valid d.arch args ∧ ∃ mode, i = e.start args mode

-- A contract denial is a requires trap in frozen execution. Demand the
-- actual executions, and rule out different exits and divergence even
-- after alternative writes. The edit proof must still cover every prefix.
def rejection (mode : Mode) (o : Origin) : Generic.Exit :=
  if mode = .contract then .denied else .trap 4 o

structure Rejects (code : Code) (entry : Config) (result : Generic.Exit) (allow : Policy) : Prop where
  run : Execution code entry result
  exits : ∀ s w v, Visits (Policy.moves (some allow) code) entry (.stop s v,w) → v = result
  finite : ∀ path, ¬ Forever (Policy.moves (some allow) code) entry path

def Domain.denies (d : Domain) (entries : List Export) (code : Code) (allow : Policy) :=
  ∀ e ∈ entries, ∀ args, e.valid d.arch args → d.inside e args = false →
    ∃ o, ∀ mode, Rejects code (e.start args mode) (rejection mode o) allow

-- Only restrictions on the arithmetic choices are target-specific.
-- All external replies remain possible, including on the denial path.
inductive Uses : Platform → Policy → Prop
  | web (only) : Uses .web (Policy.web only)
  | linux (args) : Uses .linux (Policy.linux args)

end Oath.BIR.Opt.Release
