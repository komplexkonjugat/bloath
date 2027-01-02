import OathKernel.Adequacy.Refusal
import Checks.Scalars

/- Only the clauses, types and witness come from the consumer. Use the
   decoded parameter slots both for certificate reconstruction and for
   observations of the machine running with no certificate. -/
namespace Checks.Certificates
open Oath.BIR.Generic Oath.BIR.Generic.Scalar
set_option backward.match.sparseCases false

def nameBytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat

def midpoint : Contract :=
  {name := nameBytes "example:example.midpoint_u32"
   params := [.u32,.u32], result := .u32, witness := [0,1]
   pre := {value := .lt (.input 0) (.input 1)}, post := .mean}

def remaining : Contract :=
  let sum := Num.add (.input 0) (.input 1)
  let part := Num.add (.input 0) (.input 1) -- result and x, under the binder
  let total := Num.add part (.input 2)
  {name := nameBytes "oath_input:demo.remaining"
   params := [.u8,.u8], result := .u8, witness := [0,0]
   pre := ⟨.le sum (.lit 60),.fits .u16 sum⟩
   post := .predicate ⟨.eq total (.lit 60),.both (.fits .u16 part) (.fits .u16 total)⟩}

def positive : Clause := {value := .lt (.lit 0) (.input 0)}
def zero : Clause := {value := .eq (.input 0) (.lit 0)}
def divide : Clause := ⟨.le (.div (.lit 1) (.input 0)) (.lit 1),positive.value⟩

def scalarMove : Contract :=
  {name := nameBytes "oath_input:demo.scalar_move", params := [.u8], result := .u8
   pre := positive, post := .predicate {value := .eq (.input 0) (.input 1)}, witness := [1]}

-- Check the decoded tags on every edit. A malformed frame would otherwise
-- mask a missing convention or slot check in the entry layout.
def moveCases (bytes : List Nat) (conv kind : Nat) (accept : List Nat → V31.Module → Bool) : Bool :=
  let check := fun wire c k expected => (V31.decodeModule wire).any fun m => Id.run do
    let [f] := m.frames | return false
    let [p] := f.fn.params | return false
    let some slot := V31.nth f.fn.slots p.slot | return false
    return p.convention == c && slot.kind == k && accept wire m == expected
  check bytes 2 3 true && check (bytes.set conv 1) 1 3 false &&
    check (bytes.set kind 5) 2 5 false && check ((bytes.set conv 1).set kind 5) 1 5 false

def scalarMoveCases (bytes : List Nat) (accept : List Nat → V31.Module → Bool) :=
  moveCases bytes 260 272 accept && [bytes.set 260 0, bytes.set 272 2].all fun wire =>
    (V31.decodeModule wire).any fun m => !accept wire m

def guarded : Contract :=
  {name := nameBytes "oath_input:demo.guarded"
   params := [.u8], result := .u8, witness := [1]
   pre := Clause.join false positive divide
   post := .predicate (Clause.join true zero divide)}

def reordered := {guarded with pre := Clause.join false divide positive}
def impossible := {guarded with post := .predicate {value := .lit false}}

theorem order :
    guarded.pre.eval (values [0]) = some false ∧
    (Clause.join true zero divide).eval (values [0]) = some true ∧
    reordered.pre.eval (values [0]) = none ∧
    (Clause.join true divide zero).eval (values [0]) = none := by decide +kernel

open OathKernel.Adequacy

theorem reordered_refused : checkContract reordered p source r = false :=
  native_refuse_undefined (x := values [0]) (witness_represents rfl) order.2.2.1

theorem altered_refused : checkContract impossible p source r = false :=
  native_refuse_promise (by intro n; change ¬ (some false : Option Bool) = some true; nofun)

def observed (bytes name xs : List Nat) (n : Nat) (mode : Oath.BIR.Mode) : Option Scalars.Answer := do
  let p ← V31.decodeModule bytes
  let l ← layout p name
  Scalars.run p.image.code (start l (values xs) mode) n

theorem observed_stop (ok : observed bytes name xs n mode = some a) :
    ∃ p l, V31.decodeModule bytes = some p ∧ layout p name = some l ∧
      ∃ s w, Reachable p.image.code (start l (values xs) mode) (.stop s a.exit,w) := by
  obtain ⟨p,dec,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨l,sig,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,l,dec,sig,Scalars.reached ok⟩

theorem wrong_branch {p : Program} (ok : observed (octets p.wire) midpoint.name [0,1] n .contract = some .denied) :
    checkContract midpoint p source r = false := by
  obtain ⟨_,_,dec,sig,_,_,stop⟩ := observed_stop ok
  exact native_refuse_denied dec sig stop

def result (bytes name xs : List Nat) (fuel : Nat) (mode : Oath.BIR.Mode) : Option Answer := do
  let a ← recover bytes name fuel
  guard (witnessOk (a.signature.params.map Prod.snd) xs)
  return observe mode (values xs) a.path

theorem runs (ok : result bytes name xs fuel mode = some (.returned n)) :
    ∃ p l, V31.decodeModule bytes = some p ∧ layout p name = some l ∧
      Execution p.image.code (start l (values xs) mode) (.returned (.word n)) := by
  obtain ⟨a,link,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,l,t,dec,sig,run,_⟩ := linked (test := fun _ => true) (by rw [link]; rfl)
  have same : recover bytes name fuel = some ⟨p,l,t⟩ := by simp [recover,dec,sig,run]
  rw [link] at same
  cases same
  simp only [guard,Option.pure_def] at ok
  split at ok
  · next valid =>
    refine ⟨p,l,dec,sig,reconstruct_sound run (witness_represents valid).1 ?_⟩
    have got : observe mode (values xs) t = .returned n := Option.some.inj ok
    rw [got]; rfl
  · contradiction

end Checks.Certificates
