import OathKernel.WitnessRank

namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def constantProposal (b : Bool) : List Row := [{op := if b then 7 else 8}]
def stateEquality : Operator := fun _ z => z.left = z.right.left

theorem constant_witness (b : Bool) :
    WitnessProof (fun _ _ => b = true) (constantProposal b) 298 := by
  cases b
  · have rd : readNodes genericBase (constantProposal false) = some (add genericBase .bot,[]) :=
      rfl
    have head : hd (add genericBase .bot) 298 = .bot := by
      rw [← generic_size,hd,new_peek]
    refine service_build rd (fun _ => Small.single (by simp [Row.small]))
      (by rw [formula,head]) ?_ ?_
    · rw [← generic_size,absent,fr,new_peek]; rfl
    intro ω d m ρ
    rw [m.atHead head]; exact ⟨False.elim,fun h => by contradiction⟩
  have rd : readNodes genericBase (constantProposal true) = some (add genericBase .top,[]) := rfl
  have head : hd (add genericBase .top) 298 = .top := by rw [← generic_size,hd,new_peek]
  refine service_build rd (fun _ => Small.single (by simp [Row.small]))
    (by rw [formula,head]) ?_ ?_
  · rw [← generic_size,absent,fr,new_peek]; rfl
  intro ω d m ρ
  rw [m.atHead head]; exact ⟨fun _ => rfl,fun _ => True.intro⟩

theorem constant_relation (b : Bool) :
    (fun p => restrictCode p (fun _ => b = true)) = stateEquality := by
  funext p z
  exact propext ⟨And.left,fun e => ⟨e,fun valid => valid.1 .nil⟩⟩

theorem proposal_control (b : Bool) :
    tracks stateEquality (constantProposal b) 298 ∧
    couplingPin.length+(serviceRows (constantProposal b) 298).length = 822 ∧
    check 822 (statement couplingPin)
      (certificate couplingPin (serviceRows (constantProposal b) 298)) = .closed ∧
    (statement couplingPin).length = 756 ∧
    (certificate couplingPin (serviceRows (constantProposal b) 298)).length = 10692 := by
  have w := constant_witness b
  have p := w.proposal
  rw [constant_relation] at p
  have size : (constantProposal b).length + 821 = 822 := rfl
  have h := w.wire (by rw [size]; decide)
  rw [size,show 6+13*822 = 10692 from rfl] at h
  exact ⟨p,(service_count (constantProposal b) 298).trans size,h⟩

theorem first_private_opcode {ps prefixRows u v : List Row} {p q : Row}
    (same : certificate ps ((prefixRows ++ (p::u)) ++ v) =
      certificate ps ((prefixRows ++ (q::u)) ++ v)) : UInt8.ofNat p.op = UInt8.ofNat q.op := by
  have suffix := List.append_cancel_left
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).2).2
  have join (xs ys) : body (xs++ys) = body xs ++ body ys := by
    simp only [body,List.map_append,List.flatten_append]
  rw [join,join,join (prefixRows ++ _),join prefixRows,
      List.append_assoc,List.append_assoc] at suffix
  exact (List.cons.inj (List.append_cancel_left suffix)).1

theorem different_proposals :
    certificate couplingPin (serviceRows (constantProposal true) 298) ≠
    certificate couplingPin (serviceRows (constantProposal false) 298) := by
  intro e
  have bad : (7 : UInt8) = 8 := first_private_opcode (ps := couplingPin)
    (prefixRows := genericHeads.drop 57) (u := defineAt 299 298)
    (v := (genericSteps ++ useParameter 299) ++ [closeRow 218])
    (p := {op := 7}) (q := {op := 8}) e
  exact (by decide : (7 : UInt8) ≠ 8) bad

end OathKernel
