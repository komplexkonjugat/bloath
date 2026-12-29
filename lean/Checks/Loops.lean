import Checks.Scalar
import Oath.BIR.Pin

/- Exercise cut selection separately from the counted ownership walk,
   then check both together on packed v32 frames. -/
namespace Checks
open Oath Oath.BIR

def substitution : Generic.Recursion.Comparison :=
  ⟨LoopCertificates.repeated,Certificates.double.name,5⟩

def graph (dir : System.FilePath) (name : String) : IO Graph := do
  let (s,p) ← Oath.Frame.graphFiles (dir / s!"{name}.ogs") (dir / s!"{name}.ogp")
  let .ok g := Oath.Frame.decodeGraph s p | throw (IO.userError name)
  return g

private def comparisonTests (r : Runner) (a b : List Nat) (g : Graph) : IO Unit := do
  let claim := Generic.Specification.equiv substitution
  let use : Generic.Selection := ⟨.equiv,.signed 5,some (.signed 3),none⟩
  let some pin := Pin.scalarHash (Graph.statements g) | throw (IO.userError "missing public definitions")
  let valid := fun a b g => Pin.verify claim use pin {wire := b,other := a,budget := 128} g
  require "loop and scalar ordered comparison"
    (valid a b g && !valid b a g &&
     !Pin.verify claim {use with other := some (.signed 5)} pin {wire := b,other := a,budget := 128} g)
  let check := fun a b g => validateRecursivePair substitution a b 128 g
  require "ordered substitution" (check a b g && !check b a g && !check a a g && !check b b g)
  let l := substitution.left
  for c in [{substitution with left := {l with witness := 5}}, {substitution with rightWitness := 3},
            {substitution with left := {l with name := substitution.rightName}}, {substitution with rightName := []},
            {substitution with left := {l with domain := .lam N Y}},
            {substitution with left := {l with function := .lam N Z}}] do
    require "wrong substitution consumer" (!validateRecursivePair c a b 128 g)
  let root := g[7]!
  for deps in [[1,2,6,5],[1,2,5],[1,2,5,5],[1,2,4,6],[1,5,6]] do
    require "misdirected equality dependencies"
      (!check a b (g.set 7 {root with deps}))
  let invalid := g.set 7 {root with proofs := [[.con .zero]]}
  require "equality proof independently required"
    (check a b invalid && !checkGraph 2000000 invalid)
  -- Keep the exact labels and dependencies; offer a checked but
  -- unrelated result at each role, including each admission.
  for (i,j) in [(5,1),(6,1),(7,0)] do
    let seg := g[i]!
    let some d := seg.spec[j]? | throw (IO.userError "missing substitution role")
    let spec := seg.spec.set j {d with statement := [.con .nat]}
    let other := g.set i {seg with spec, proofs := seg.proofs.set j [.con .zero]}
    raw r s!"unrelated substitution role {i}.{j}" other true
    require "unrelated theorem" (!check a b other && !valid a b other)
  -- Beta-expand a closed definition. Raw conversion still succeeds,
  -- so a refusal specifically exercises the relocated body pins.
  for (i,j) in [(0,127),(0,78),(2,1),(2,14),(1,0),(1,1)] do
    let seg := g[i]!
    let some d := seg.spec[j]? | throw (IO.userError "missing pinned declaration")
    let some body := d.definition | throw (IO.userError d.name)
    let n := body.length
    let expanded := body ++ [.con .nat,.lam n (n-1),.con .zero,.app (n+1) (n+2)]
    let other := g.set i {seg with spec := seg.spec.set j {d with definition := some expanded}}
    raw r s!"beta-expanded {d.name}" other true
    require s!"pin {d.name}" (!check a b other && !valid a b other)

def loopTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let a ← envelope dir "repeated" 6
  let b := (← Oath.Frame.readFile (dir / "double.bir") 65536).data.toList.map UInt8.toNat
  let g ← graph dir "repeated"
  comparisonTests r a b (← graph dir "equiv")
  require "repeated: kernel fixture matches release" (a == (← faultBytes "repeated"))
  for (label,bytes,c,n,steps,actual) in
      [("mul",squareBytes b,squareClaim,2^32,3,Outcome.trap .overflow (some 0)),
       ("back",a,zeroClaim,1,31,.normal 2)] do
    let altered ← faultGraph g label
    raw r s!"translator: {label}" altered true
    frozenDisagreement label bytes c altered n steps actual
  IO.println "Checked ordered substitution, multiplication and back-edge faults"

end Checks
