import LoopSemantics

/- The test graphs include a specification chosen before the fault is
   injected. Both have real proofs, both witnesses are in domain, and
   the bad computations differ from the actual machines in that domain. -/
open Oath Oath.Segments Oath.BIR Checks Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

elab "faultGraph% " name:str : term => do
  return Lean.toExpr (← faultGraph frozenRepeated name.getString)

def squareBIR := squareBytes doubleBIR
def missingMul : Graph := faultGraph% "mul"
def staleBack : Graph := faultGraph% "back"

private def mulTables : Tables := (Graph.statements missingMul,Graph.proofs missingMul)
private def mulBlocks := Graph.layout missingMul
private theorem mul202 : Through mulTables 202 1719877 := samePrefix machine202
private theorem mul204 : Through mulTables 204 1719826 := afterSlot mul202
private theorem mul205 : Through mulTables 205 1717439 := afterSlot mul204
private theorem mul206 : Through mulTables 206 1703944 := afterSlot mul205
private theorem mul0 : ThroughBlocks mulBlocks 0 2000000 := rfl
private theorem mul1 : ThroughBlocks mulBlocks 1 1719877 := mul202
private theorem mul2 : ThroughBlocks mulBlocks 2 1719826 := mul204
private theorem mul3 : ThroughBlocks mulBlocks 3 1703944 := mul206

theorem mul_fault_checked : checkGraph 2000000 missingMul = true := by
  have ok : Graph.admissible missingMul = true := by decide +kernel
  have run : remainingGraph .start mulBlocks 2000000 = some 1703944 :=
    (advance mul0 to mul1) <| (advance mul1 to mul2) <| (advance mul2 to mul3) rfl
  unfold mulBlocks at run
  rw [checkGraph,ok,run]
  rfl

private def backTables : Tables := (Graph.statements staleBack,Graph.proofs staleBack)
private def backBlocks := Graph.layout staleBack
private theorem back202 : Through backTables 202 1719877 := samePrefix machine202
private theorem back204 : Through backTables 204 1719828 := afterSlot back202
private theorem back214 : Through backTables 214 1714024 := afterSlot back204
private theorem back220 : Through backTables 220 1707475 := afterSlot back214
private theorem back221 : Through backTables 221 1697752 := afterSlot back220
elab "faultSplit% " slot:num " after " prior:ident : term => do
  splitTheorem backTables slot.getNat (← Lean.Elab.Term.elabTerm prior none)
private def backEntry := faultSplit% 221 after back221
private theorem back222 : Through backTables 222 1668621 :=
  chunkedStep back221 using backEntry at 1697751
private def backLive := faultSplit% 222 after back222
private theorem back223 : Through backTables 223 1641188 :=
  chunkedStep back222 using backLive at 1668620
private theorem back0 : ThroughBlocks backBlocks 0 2000000 := rfl
private theorem back1 : ThroughBlocks backBlocks 1 1719877 := back202
private theorem back2 : ThroughBlocks backBlocks 2 1719828 := back204
private theorem back3 : ThroughBlocks backBlocks 3 1697752 := back221
private theorem back4 : ThroughBlocks backBlocks 4 1641188 := back223

theorem back_fault_checked : checkGraph 2000000 staleBack = true := by
  have ok : Graph.admissible staleBack = true := by decide +kernel
  have run : remainingGraph .start backBlocks 2000000 = some 1641188 :=
    (advance back0 to back1) <| (advance back1 to back2) <|
    (advance back2 to back3) <| (advance back3 to back4) rfl
  unfold backBlocks at run
  rw [checkGraph,ok,run]
  rfl

open Generic

-- Reuse the reconstructed cut, guards and continuation. Change only the
-- accumulator sent to the next iteration.
private def stale : Loops.Path → Loops.Path
  | .resume k e => .resume k {e with state := e.state.map fun (i,v) =>
      (i,if i == 2 then .num .i64 (.field 2) else v)}
  | .enter k e t => .enter k e (stale t)
  | .guard k c t => .guard k c (stale t)
  | .branch k c t f => .branch k c (stale t) (stale f)
  | t => t

private def staleAccumulator : Recursion.Side → Option Recursion.Side
  | .loop l t => some (.loop l (stale t))
  | _ => none

theorem mul_fault_refused :
    checkGraph 2000000 missingMul = true ∧
    alteredRoots squareClaim squareBIR missingMul omitGuard (2^32) 0 (2^64) = true ∧
    squareClaim.verify squareBIR missingMul = false ∧
    Refusal.Disagrees squareClaim squareBIR (2^32) (.trap .overflow (some 0)) :=
  ⟨mul_fault_checked,by decide +kernel,by decide +kernel,Refusal.mul_refused⟩

theorem back_fault_refused :
    checkGraph 2000000 staleBack = true ∧
    alteredRoots zeroClaim repeatedBIR staleBack staleAccumulator 1 2 0 = true ∧
    zeroClaim.verify repeatedBIR staleBack = false ∧
    Refusal.Disagrees zeroClaim repeatedBIR 1 (.normal 2) :=
  ⟨back_fault_checked,by decide +kernel,by decide +kernel,Refusal.back_refused⟩

#print axioms mul_fault_checked
#print axioms mul_fault_refused
#print axioms back_fault_checked
#print axioms back_fault_refused

open Lean in
run_cmd
  for thm in [``mul_fault_checked, ``mul_fault_refused, ``back_fault_checked, ``back_fault_refused] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
