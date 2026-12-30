import Checks.Loops
import Checks.Counter
import Oath.BIR.Counting

namespace Checks.BoundedCases
open Oath Oath.BIR

private def claim (target : String) (limit : Nat) :=
  Counting.bounded (("oath_input:" ++ target).toList.map Char.toNat) limit 6

private def million := "78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b"
private def full := "50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430"

private inductive Solver where
  | trial | sieve | packed
  deriving DecidableEq

private def positive (dir : System.FilePath) (name target : String) (solver : Solver) :
    IO (List Nat × Graph) := do
  let g ← graph dir name
  let bytes ← envelope dir name (match solver with | .trial => 17 | .sieve => 26 | .packed => 21)
  let (limit,wrong) := if solver == .sieve then (1000000,10000000) else (10000000,1000000)
  let c := claim target limit
  require s!"{name}: checked graph, totality and admission"
    (checkGraph Graph.maxFuel g && c.verify bytes g && !(claim target wrong).verify bytes g &&
     !({c with witness := 5} : Generic.Scalar.Bounded).verify bytes g &&
     !({c with function := .lam N Z} : Generic.Scalar.Bounded).verify bytes g)
  let some a := Generic.Loops.recover bytes c.name 256 | throw (IO.userError s!"{name}: v33 cuts")
  let m := Graph.statements g
  let cuts := a.plan.cuts
  let headers := cuts.map (·.header)
  require s!"{name}: cut layout and domain"
    (Generic.Loops.Bounded.validate c bytes 256 m && cuts.all fun cut => cut.captures == [(0,0,.i64)])
  match solver with
  | .trial => require name (headers == [1,5])
  | .sieve => require name (headers == [15,1,8] &&
      cuts.all fun cut => (Generic.Loops.fields cut.cells).head? == some (1,.bytes 1000001))
  | .packed =>
    let fields : Fields := [(1,.bytes 625000),(2,.num),(3,.num)]
    require s!"{name}: nested loop state" (headers == [5,12] &&
      cuts.map (fun k => Generic.Loops.fields k.cells) == [fields,fields ++ [(4,.num)]])
    let code := a.image.image.code
    require s!"{name}: separate read and write indices"
      ((Generic.fetch code ⟨0,14,17⟩).any (·.action == .guard (.load 58 1 48 ⟨8,.owned 625000⟩) .checked) &&
       (Generic.fetch code ⟨0,14,19⟩).any (·.action == .guard (.store 1 44 59 ⟨8,.owned 625000⟩) .proved))
  for (n,value) in [(0,0),(1,0),(2,1),(3,2),(4,2),(6,3),(9,4),(15,6),(16,6),(17,7),
                    (25,9),(31,11),(32,11),(33,11),(49,15),(100,25)] do
    let xs := Generic.Scalar.Bounded.inputs n
    require s!"{name}: count at {n}" (Counting.count Counting.primeSucc n == value &&
      Generic.Counter.observe a.image a.plan.signature xs .frozen 10000 == some (.normal value))
    if solver != .packed || n ≤ 49 then
      let visit := Generic.Loops.run .frozen xs a.path
      require s!"{name}: visits at {n}" (visit (n+2) == .returned value &&
        visit 0 == (if solver == .packed && n < 2 then .returned 0 else .fault))
  return (bytes,g)

private def point (r : Runner) (dir : System.FilePath) (name pin : String) (spec : Generic.Scalar.Bounded)
    (x expected observed cost : Nat) : IO (List Nat × Graph) := do
  let (bytes,g) ← Counter.checkScalar r dir name pin spec x (.mismatch expected observed) 512
  let frames := encodeGraph g
  let s := r.dir / s!"{name}.ogs"
  let p := r.dir / s!"{name}.ogp"
  IO.FS.writeBinFile s frames.1
  IO.FS.writeBinFile p frames.2
  graphFuel r name g cost s p
  return (bytes,g)

def check (r : Runner) (dir : System.FilePath) (trial sieve stride packed mask : String × String)
    (pairName : String) : IO Unit := do
  let (a,ga) ← positive dir trial.1 trial.2 .trial
  let (b,gb) ← positive dir sieve.1 sieve.2 .sieve
  let (u,gu) ← positive dir packed.1 packed.2 .packed
  let c := claim stride.2 1000000
  let bad := Failure.mismatch 3 4
  let (d,gd) ← point r dir stride.1 million c 6 3 4 417306
  -- Match the name and domain of the substituted subject, so the
  -- changed computation itself must account for the refusal.
  require "prime-count: changed program, stride, observation or domain"
    (!(claim trial.2 1000000).verify a gb && !(claim sieve.2 10000000).verify b ga &&
     !c.verify d gb && !(claim sieve.2 1000000).counter 6 bad b gd 512 &&
     !(claim stride.2 10000000).counter 6 bad d gd 512 &&
     !c.counter 6 (.mismatch 2 4) d gd 512)
  let m := claim mask.2 10000000
  let wrong := Failure.mismatch 4 5
  let (v,gv) ← point r dir mask.1 full m 9 4 5 537609
  require "mask, expected result and domain"
    (LoopCertificates.result v m.name 9 256 11 .frozen == some (.returned 5) &&
    !m.verify v gu && !(claim packed.2 10000000).counter 9 wrong u gv 512 &&
    !(claim mask.2 1000000).counter 9 wrong v gv 512 &&
    !m.counter 9 (.mismatch 3 5) v gv 512)
  let g ← graph dir pairName
  let pair := fun a b => Generic.Recursion.Comparison.mk (claim a 10000000) (claim b 10000000).name 6
  let p := pair trial.2 packed.2
  let use := fun c a b => validateRecursivePair c a b 256
  require "ordered substitution and both admissions" (checkGraph Graph.maxFuel g &&
    use p a u g && !use (pair packed.2 trial.2) u a g && !use (pair trial.2 sieve.2) a b g &&
    !use (pair trial.2 mask.2) a v g && !use p a u ga && !use p a u gu &&
    !use {p with left := {p.left with domain := c.domain}} a u g &&
    !use {p with left := {p.left with witness := 5}} a u g && !use {p with rightWitness := 5} a u g)
  IO.println "Checked bounded claims, ordered substitution and OCV2 mismatches at 6 and 9"

def tests (r : Runner) (dir : System.FilePath) : IO Unit :=
  check r dir ("trial","demo.trial") ("sieve","demo.sieve") ("stride","demo.stride")
    ("packed","demo.packed") ("mask","demo.mask") "trial-packed"

end Checks.BoundedCases
