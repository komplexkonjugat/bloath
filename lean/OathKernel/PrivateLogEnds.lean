import OathKernel.PrivateLog
import OathKernel.LogEnds

/- Only the final observation positions are needed. Do not normalize
   hundreds of vector appends to read the last few entries. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

theorem privateSteps0Size : privateSteps0End.facts.size = 3 :=
  (growFacts ⟨0,86,0⟩ (growFacts ⟨0,85,0⟩ (growFacts ⟨66,66,0⟩ emptyFacts)))

theorem privateSteps24Size : privateSteps24End.facts.size = 18 :=
  (growFacts ⟨0,90,0⟩ (growFacts ⟨97,96,0⟩ (growFacts ⟨97,102,0⟩ (growFacts ⟨97,101,0⟩ (growFacts ⟨97,100,0⟩ (growFacts ⟨97,96,0⟩ (growFacts ⟨0,92,0⟩ (growFacts ⟨0,99,0⟩ (growFacts ⟨0,86,0⟩ (growFacts ⟨0,98,0⟩ (growFacts ⟨0,70,0⟩ (growFacts ⟨84,83,0⟩ (growFacts ⟨84,88,0⟩ (growFacts ⟨84,87,0⟩ (growFacts ⟨0,74,0⟩ privateSteps0Size)))))))))))))))

theorem privateSteps48Size : privateSteps48End.facts.size = 27 :=
  (growFacts ⟨112,108,0⟩ (growFacts ⟨112,90,0⟩ (growFacts ⟨112,0,0⟩ (growFacts ⟨112,70,0⟩ (growFacts ⟨112,0,0⟩ (growFacts ⟨0,105,0⟩ (growFacts ⟨0,115,0⟩ (growFacts ⟨0,114,0⟩ (growFacts ⟨0,113,0⟩ privateSteps24Size)))))))))

theorem privateSteps72Size : privateSteps72End.facts.size = 32 :=
  (growFacts ⟨112,140,0⟩ (growFacts ⟨112,139,0⟩ (growFacts ⟨112,138,0⟩ (growFacts ⟨112,134,0⟩ (growFacts ⟨112,133,0⟩ privateSteps48Size)))))

theorem privateSteps96Size : privateSteps96End.facts.size = 34 :=
  (growFacts ⟨112,145,0⟩ (growFacts ⟨112,143,0⟩ privateSteps72Size))

theorem privateSteps120Size : privateSteps120End.facts.size = 40 :=
  (growFacts ⟨112,155,0⟩ (growFacts ⟨112,154,0⟩ (growFacts ⟨112,153,0⟩ (growFacts ⟨112,151,0⟩ (growFacts ⟨112,149,0⟩ (growFacts ⟨112,148,0⟩ privateSteps96Size))))))

theorem privateSteps144Size : privateSteps144End.facts.size = 51 :=
  (growFacts ⟨112,173,0⟩ (growFacts ⟨112,172,0⟩ (growFacts ⟨112,171,0⟩ (growFacts ⟨112,168,0⟩ (growFacts ⟨112,167,0⟩ (growFacts ⟨112,166,0⟩ (growFacts ⟨112,165,0⟩ (growFacts ⟨112,164,0⟩ (growFacts ⟨112,162,0⟩ (growFacts ⟨112,159,0⟩ (growFacts ⟨112,158,0⟩ privateSteps120Size)))))))))))

theorem privateSteps168Size : privateSteps168End.facts.size = 62 :=
  (growFacts ⟨112,190,0⟩ (growFacts ⟨112,189,0⟩ (growFacts ⟨112,187,0⟩ (growFacts ⟨112,185,0⟩ (growFacts ⟨112,183,0⟩ (growFacts ⟨112,182,0⟩ (growFacts ⟨112,181,0⟩ (growFacts ⟨112,179,0⟩ (growFacts ⟨112,178,0⟩ (growFacts ⟨112,177,0⟩ (growFacts ⟨112,176,0⟩ privateSteps144Size)))))))))))

theorem privateSteps192Size : privateSteps192End.facts.size = 70 :=
  (growFacts ⟨112,209,0⟩ (growFacts ⟨112,207,0⟩ (growFacts ⟨112,206,0⟩ (growFacts ⟨112,205,0⟩ (growFacts ⟨112,139,0⟩ (growFacts ⟨112,204,0⟩ (growFacts ⟨112,203,0⟩ (growFacts ⟨112,202,0⟩ privateSteps168Size))))))))

theorem privateSteps216Size : privateSteps216End.facts.size = 82 :=
  (growFacts ⟨66,24,0⟩ (growFacts ⟨66,0,0⟩ (growFacts ⟨0,24,0⟩ (growFacts ⟨112,111,0⟩ (growFacts ⟨112,217,0⟩ (growFacts ⟨112,216,0⟩ (growFacts ⟨112,215,0⟩ (growFacts ⟨112,214,0⟩ (growFacts ⟨112,213,0⟩ (growFacts ⟨112,212,0⟩ (growFacts ⟨112,211,0⟩ (growFacts ⟨112,210,0⟩ privateSteps192Size))))))))))))

theorem privateSteps240Size : privateSteps240End.facts.size = 95 :=
  (growFacts ⟨233,66,0⟩ (growFacts ⟨66,37,0⟩ (growFacts ⟨66,221,0⟩ (growFacts ⟨66,232,0⟩ (growFacts ⟨66,231,0⟩ (growFacts ⟨66,230,0⟩ (growFacts ⟨66,229,0⟩ (growFacts ⟨66,227,0⟩ (growFacts ⟨66,226,0⟩ (growFacts ⟨66,225,0⟩ (growFacts ⟨66,223,0⟩ (growFacts ⟨224,223,0⟩ (growFacts ⟨66,224,0⟩ privateSteps216Size)))))))))))))

theorem privateSteps264Size : privateSteps264End.facts.size = 110 :=
  (growFacts ⟨247,34,0⟩ (growFacts ⟨247,248,0⟩ (growFacts ⟨247,246,0⟩ (growFacts ⟨247,233,0⟩ (growFacts ⟨233,246,0⟩ (growFacts ⟨233,245,0⟩ (growFacts ⟨233,244,0⟩ (growFacts ⟨233,243,0⟩ (growFacts ⟨233,242,0⟩ (growFacts ⟨233,241,0⟩ (growFacts ⟨233,237,0⟩ (growFacts ⟨233,43,0⟩ (growFacts ⟨233,238,0⟩ (growFacts ⟨240,238,0⟩ (growFacts ⟨233,240,0⟩ privateSteps240Size)))))))))))))))

theorem privateSteps288Size : privateSteps288End.facts.size = 126 :=
  (growFacts ⟨233,49,0⟩ (growFacts ⟨233,41,0⟩ (growFacts ⟨251,40,0⟩ (growFacts ⟨251,37,0⟩ (growFacts ⟨251,66,0⟩ (growFacts ⟨233,66,0⟩ (growFacts ⟨251,34,0⟩ (growFacts ⟨251,36,0⟩ (growFacts ⟨251,246,0⟩ (growFacts ⟨251,233,0⟩ (growFacts ⟨233,39,0⟩ (growFacts ⟨247,38,0⟩ (growFacts ⟨247,37,0⟩ (growFacts ⟨247,66,0⟩ (growFacts ⟨233,66,0⟩ (growFacts ⟨247,36,0⟩ privateSteps264Size))))))))))))))))

theorem privateSteps312Size : privateSteps312End.facts.size = 137 :=
  (growFacts ⟨66,42,0⟩ (growFacts ⟨66,255,0⟩ (growFacts ⟨66,265,0⟩ (growFacts ⟨66,264,0⟩ (growFacts ⟨66,263,0⟩ (growFacts ⟨66,262,0⟩ (growFacts ⟨66,260,0⟩ (growFacts ⟨66,259,0⟩ (growFacts ⟨66,257,0⟩ (growFacts ⟨258,257,0⟩ (growFacts ⟨66,258,0⟩ privateSteps288Size)))))))))))

theorem privateStepsFact147 : privateSteps336End.facts[147]? = some ⟨0,56,0⟩ :=
  (newFact ⟨0,56,0⟩ (growFacts ⟨0,268,0⟩ (growFacts ⟨268,56,0⟩ (growFacts ⟨66,56,0⟩ (growFacts ⟨66,55,0⟩ (growFacts ⟨66,54,0⟩ (growFacts ⟨66,53,0⟩ (growFacts ⟨66,52,0⟩ (growFacts ⟨66,51,0⟩ (growFacts ⟨233,50,0⟩ (growFacts ⟨233,48,0⟩ privateSteps312Size)))))))))))

theorem privateSteps336Size : privateSteps336End.facts.size = 148 :=
  (growFacts ⟨0,56,0⟩ (growFacts ⟨0,268,0⟩ (growFacts ⟨268,56,0⟩ (growFacts ⟨66,56,0⟩ (growFacts ⟨66,55,0⟩ (growFacts ⟨66,54,0⟩ (growFacts ⟨66,53,0⟩ (growFacts ⟨66,52,0⟩ (growFacts ⟨66,51,0⟩ (growFacts ⟨233,50,0⟩ (growFacts ⟨233,48,0⟩ privateSteps312Size)))))))))))

end OathKernel
