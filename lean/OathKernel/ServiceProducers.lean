import OathKernel.ConstantProposals
import OathKernel.PrivateLogEnds
import OathKernel.MarkedHistory
import OathKernel.Fanout

namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def zeroMarker := Tree.fork .nil (.fork .nil (.fork .nil (.fork .nil
  (.fork .nil (.fork .nil (.fork .nil highBit))))))

def wholeBase := ((readNodes genericBase wholeHeads).getD (#[],[])).1

theorem whole_read : readNodes genericBase wholeHeads = some (wholeBase,[]) := by rfl

theorem whole_witness : WitnessProof (fun _ => wholeHistory zeroMarker) wholeHeads 325 := by
  have small := (framing.mp (show decode (statement wholeHeads) = some wholeHeads from
    by decide +kernel)).1
  refine service_build whole_read (fun _ => small) rfl rfl ?_
  intro ω d m ρ
  have a := (interpret_model (empty_model ω) (append_read generic_read whole_read)).1
  rw [model_unique m a]
  exact Iff.rfl

theorem whole_relation : tracks (fun _ => wholeHistory zeroMarker) wholeHeads 325 :=
  whole_witness.valid (fun ω => whole_coupling ω _)

def serviceRequest := goal serviceBase #[] 0 56 1
def privateRows := privateHeads ++ (privateSteps ++ [closeRow 147])
def privateCert := certificate couplingPin privateRows
def wholeCert := certificate couplingPin (serviceRows wholeHeads 325)
def servicePin := statement couplingPin

theorem service_subject : request servicePin = some serviceRequest :=
  Option.bind_eq_some_iff.mpr ⟨_,by decide +kernel,service_read⟩

theorem private_accepted : Accepted servicePin privateCert serviceRequest 0 562 := by
  have pass : verify serviceRequest privateRows = some 0 :=
    log_verify privateHeads_all (fromEmpty privateSteps_all) privateStepsFact147 1
  have small := (framing.mp (show decode (statement privateRows) = some privateRows from
    by decide +kernel)).1
  have header := (framing.mp (show decode servicePin = some couplingPin from by decide +kernel)).1
  refine ⟨service_subject,?_,exact_check.mpr ⟨couplingPin,privateRows,serviceRequest,header,small,
    rfl,rfl,?_,?_,service_read,pass⟩⟩
  · rw [privateCert,certificate_length]; rfl
  · exact Nat.le_refl 621
  exact (by decide : 621 ≤ cap)

theorem whole_accepted : Accepted servicePin wholeCert serviceRequest 0 790 := by
  have w := whole_witness.wire (by decide)
  rw [show wholeHeads.length+821 = 849 from rfl] at w
  have pass := closed_iff.mp w.1
  change run (serviceRequest.rows+(790+1)) servicePin wholeCert = some 0 at pass
  exact ⟨service_subject,w.2.2,pass⟩

theorem producer_bytes : servicePin.length = 756 ∧ privateCert.length = 8079 ∧
    wholeCert.length = 11043 := by
  rw [private_accepted.bytes,whole_accepted.bytes,request_bytes service_subject]
  exact ⟨rfl,rfl,rfl⟩

theorem service_passes (ω : Relations) (x : Tree) :
    Pass (immediateDevice ω).immediate (historyDevice ω).suspended Eq 2 x (false, history x) ∧
    Pass (historyDevice ω).suspended (immediateDevice ω).immediate Eq 1 (false, history x) x := by
  have decoded : decode servicePin = some couplingPin := by decide +kernel
  have reads := read_closed decoded (closed_iff.mpr private_accepted.pass) ω
  obtain ⟨P,h⟩ := (show ∃ P, ServiceCoupling ω P from reads (plain fun _ => .nil) True.intro)
  exact local_equivalence .nil h x

theorem fanout_controls :
    Fan.Measurement serviceBase privateCert wholeCert 1 8131 11095 ∧
    Fan.Measurement serviceBase privateCert wholeCert 8 8677 11641 ∧
    Fan.Measurement serviceBase privateCert wholeCert 64 13045 16009 := by
  have small := (framing.mp (show decode (statement publicHeads) = some publicHeads from
    by decide +kernel)).1
  have ctx : Fan.Context serviceBase :=
    ⟨⟨_,small,publicHeads_all⟩,rfl,rfl,rfl,by rw [read_size publicHeads_all]; decide⟩
  have h (n : Nat) (l : n < 64) := Fan.swap ctx rfl l private_accepted whole_accepted
  exact ⟨h 0 (by decide),h 7 (by decide),h 63 (by decide)⟩

end OathKernel
