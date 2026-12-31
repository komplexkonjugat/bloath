import OathKernel.TemplateLog
import OathKernel.LogEnds

/- Only the final observation positions are needed. Do not normalize
   hundreds of vector appends to read the last few entries. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

theorem genericSteps0Size : genericSteps0End.facts.size = 3 :=
  (growFacts ⟨0,104,0⟩ (growFacts ⟨0,103,0⟩ (growFacts ⟨84,84,0⟩ emptyFacts)))

theorem genericSteps24Size : genericSteps24End.facts.size = 18 :=
  (growFacts ⟨0,108,0⟩ (growFacts ⟨115,114,0⟩ (growFacts ⟨115,120,0⟩ (growFacts ⟨115,119,0⟩ (growFacts ⟨115,118,0⟩ (growFacts ⟨115,114,0⟩ (growFacts ⟨0,110,0⟩ (growFacts ⟨0,117,0⟩ (growFacts ⟨0,104,0⟩ (growFacts ⟨0,116,0⟩ (growFacts ⟨0,88,0⟩ (growFacts ⟨102,101,0⟩ (growFacts ⟨102,106,0⟩ (growFacts ⟨102,105,0⟩ (growFacts ⟨0,92,0⟩ genericSteps0Size)))))))))))))))

theorem genericSteps48Size : genericSteps48End.facts.size = 27 :=
  (growFacts ⟨130,126,0⟩ (growFacts ⟨130,108,0⟩ (growFacts ⟨130,0,0⟩ (growFacts ⟨130,88,0⟩ (growFacts ⟨130,0,0⟩ (growFacts ⟨0,123,0⟩ (growFacts ⟨0,133,0⟩ (growFacts ⟨0,132,0⟩ (growFacts ⟨0,131,0⟩ genericSteps24Size)))))))))

theorem genericSteps72Size : genericSteps72End.facts.size = 32 :=
  (growFacts ⟨130,158,0⟩ (growFacts ⟨130,157,0⟩ (growFacts ⟨130,156,0⟩ (growFacts ⟨130,152,0⟩ (growFacts ⟨130,151,0⟩ genericSteps48Size)))))

theorem genericSteps96Size : genericSteps96End.facts.size = 34 :=
  (growFacts ⟨130,163,0⟩ (growFacts ⟨130,161,0⟩ genericSteps72Size))

theorem genericSteps120Size : genericSteps120End.facts.size = 40 :=
  (growFacts ⟨130,173,0⟩ (growFacts ⟨130,172,0⟩ (growFacts ⟨130,171,0⟩ (growFacts ⟨130,169,0⟩ (growFacts ⟨130,167,0⟩ (growFacts ⟨130,166,0⟩ genericSteps96Size))))))

theorem genericSteps144Size : genericSteps144End.facts.size = 51 :=
  (growFacts ⟨130,191,0⟩ (growFacts ⟨130,190,0⟩ (growFacts ⟨130,189,0⟩ (growFacts ⟨130,186,0⟩ (growFacts ⟨130,185,0⟩ (growFacts ⟨130,184,0⟩ (growFacts ⟨130,183,0⟩ (growFacts ⟨130,182,0⟩ (growFacts ⟨130,180,0⟩ (growFacts ⟨130,177,0⟩ (growFacts ⟨130,176,0⟩ genericSteps120Size)))))))))))

theorem genericSteps168Size : genericSteps168End.facts.size = 62 :=
  (growFacts ⟨130,208,0⟩ (growFacts ⟨130,207,0⟩ (growFacts ⟨130,205,0⟩ (growFacts ⟨130,203,0⟩ (growFacts ⟨130,201,0⟩ (growFacts ⟨130,200,0⟩ (growFacts ⟨130,199,0⟩ (growFacts ⟨130,197,0⟩ (growFacts ⟨130,196,0⟩ (growFacts ⟨130,195,0⟩ (growFacts ⟨130,194,0⟩ genericSteps144Size)))))))))))

theorem genericSteps192Size : genericSteps192End.facts.size = 70 :=
  (growFacts ⟨130,227,0⟩ (growFacts ⟨130,225,0⟩ (growFacts ⟨130,224,0⟩ (growFacts ⟨130,223,0⟩ (growFacts ⟨130,157,0⟩ (growFacts ⟨130,222,0⟩ (growFacts ⟨130,221,0⟩ (growFacts ⟨130,220,0⟩ genericSteps168Size))))))))

theorem genericSteps216Size : genericSteps216End.facts.size = 82 :=
  (growFacts ⟨84,24,0⟩ (growFacts ⟨84,0,0⟩ (growFacts ⟨0,24,0⟩ (growFacts ⟨130,129,0⟩ (growFacts ⟨130,235,0⟩ (growFacts ⟨130,234,0⟩ (growFacts ⟨130,233,0⟩ (growFacts ⟨130,232,0⟩ (growFacts ⟨130,231,0⟩ (growFacts ⟨130,230,0⟩ (growFacts ⟨130,229,0⟩ (growFacts ⟨130,228,0⟩ genericSteps192Size))))))))))))

theorem genericSteps240Size : genericSteps240End.facts.size = 93 :=
  (growFacts ⟨252,72,0⟩ (growFacts ⟨84,239,0⟩ (growFacts ⟨84,251,0⟩ (growFacts ⟨84,250,0⟩ (growFacts ⟨84,249,0⟩ (growFacts ⟨84,248,0⟩ (growFacts ⟨84,246,0⟩ (growFacts ⟨84,245,0⟩ (growFacts ⟨84,243,0⟩ (growFacts ⟨244,243,0⟩ (growFacts ⟨84,244,0⟩ genericSteps216Size)))))))))))

theorem genericSteps264Size : genericSteps264End.facts.size = 93 :=
  genericSteps240Size

theorem genericSteps288Size : genericSteps288End.facts.size = 94 :=
  (growFacts ⟨252,71,0⟩ genericSteps264Size)

theorem genericSteps312Size : genericSteps312End.facts.size = 95 :=
  (growFacts ⟨252,70,0⟩ genericSteps288Size)

theorem genericSteps336Size : genericSteps336End.facts.size = 101 :=
  (growFacts ⟨84,42,0⟩ (growFacts ⟨84,241,0⟩ (growFacts ⟨84,240,0⟩ (growFacts ⟨252,59,0⟩ (growFacts ⟨69,59,0⟩ (growFacts ⟨252,69,0⟩ genericSteps312Size))))))

theorem genericSteps360Size : genericSteps360End.facts.size = 113 :=
  (growFacts ⟨270,84,0⟩ (growFacts ⟨84,256,0⟩ (growFacts ⟨84,269,0⟩ (growFacts ⟨84,268,0⟩ (growFacts ⟨84,267,0⟩ (growFacts ⟨84,266,0⟩ (growFacts ⟨84,264,0⟩ (growFacts ⟨84,263,0⟩ (growFacts ⟨84,262,0⟩ (growFacts ⟨84,260,0⟩ (growFacts ⟨261,260,0⟩ (growFacts ⟨84,261,0⟩ genericSteps336Size))))))))))))

theorem genericSteps384Size : genericSteps384End.facts.size = 125 :=
  (growFacts ⟨270,282,0⟩ (growFacts ⟨270,281,0⟩ (growFacts ⟨270,280,0⟩ (growFacts ⟨270,275,0⟩ (growFacts ⟨276,275,0⟩ (growFacts ⟨270,274,0⟩ (growFacts ⟨276,274,0⟩ (growFacts ⟨270,276,0⟩ (growFacts ⟨270,43,0⟩ (growFacts ⟨270,277,0⟩ (growFacts ⟨279,277,0⟩ (growFacts ⟨270,279,0⟩ genericSteps360Size))))))))))))

theorem genericSteps408Size : genericSteps408End.facts.size = 141 :=
  (growFacts ⟨290,70,0⟩ (growFacts ⟨290,71,0⟩ (growFacts ⟨290,72,0⟩ (growFacts ⟨290,60,0⟩ (growFacts ⟨290,72,0⟩ (growFacts ⟨290,275,0⟩ (growFacts ⟨290,270,0⟩ (growFacts ⟨290,286,0⟩ (growFacts ⟨286,36,0⟩ (growFacts ⟨286,34,0⟩ (growFacts ⟨286,287,0⟩ (growFacts ⟨286,285,0⟩ (growFacts ⟨286,270,0⟩ (growFacts ⟨270,285,0⟩ (growFacts ⟨270,284,0⟩ (growFacts ⟨270,283,0⟩ genericSteps384Size))))))))))))))))

theorem genericSteps432Size : genericSteps432End.facts.size = 165 :=
  (growFacts ⟨291,285,0⟩ (growFacts ⟨291,270,0⟩ (growFacts ⟨270,39,0⟩ (growFacts ⟨286,38,0⟩ (growFacts ⟨286,37,0⟩ (growFacts ⟨286,258,0⟩ (growFacts ⟨286,257,0⟩ (growFacts ⟨286,256,0⟩ (growFacts ⟨286,260,0⟩ (growFacts ⟨286,84,0⟩ (growFacts ⟨270,84,0⟩ (growFacts ⟨290,61,0⟩ (growFacts ⟨62,61,0⟩ (growFacts ⟨290,62,0⟩ (growFacts ⟨290,34,0⟩ (growFacts ⟨286,34,0⟩ (growFacts ⟨290,63,0⟩ (growFacts ⟨66,63,0⟩ (growFacts ⟨290,66,0⟩ (growFacts ⟨67,66,0⟩ (growFacts ⟨290,67,0⟩ (growFacts ⟨290,68,0⟩ (growFacts ⟨69,68,0⟩ (growFacts ⟨290,69,0⟩ genericSteps408Size))))))))))))))))))))))))

theorem genericSteps456Size : genericSteps456End.facts.size = 189 :=
  (growFacts ⟨270,84,0⟩ (growFacts ⟨292,61,0⟩ (growFacts ⟨64,61,0⟩ (growFacts ⟨292,64,0⟩ (growFacts ⟨292,36,0⟩ (growFacts ⟨291,36,0⟩ (growFacts ⟨292,65,0⟩ (growFacts ⟨66,65,0⟩ (growFacts ⟨292,66,0⟩ (growFacts ⟨67,66,0⟩ (growFacts ⟨292,67,0⟩ (growFacts ⟨292,68,0⟩ (growFacts ⟨69,68,0⟩ (growFacts ⟨292,69,0⟩ (growFacts ⟨292,70,0⟩ (growFacts ⟨292,71,0⟩ (growFacts ⟨292,72,0⟩ (growFacts ⟨292,60,0⟩ (growFacts ⟨292,72,0⟩ (growFacts ⟨292,275,0⟩ (growFacts ⟨292,270,0⟩ (growFacts ⟨292,291,0⟩ (growFacts ⟨291,34,0⟩ (growFacts ⟨291,36,0⟩ genericSteps432Size))))))))))))))))))))))))

theorem genericSteps480Size : genericSteps480End.facts.size = 207 :=
  (growFacts ⟨84,296,0⟩ (growFacts ⟨84,295,0⟩ (growFacts ⟨84,55,0⟩ (growFacts ⟨84,54,0⟩ (growFacts ⟨84,53,0⟩ (growFacts ⟨84,52,0⟩ (growFacts ⟨84,51,0⟩ (growFacts ⟨270,50,0⟩ (growFacts ⟨270,48,0⟩ (growFacts ⟨270,49,0⟩ (growFacts ⟨270,41,0⟩ (growFacts ⟨291,40,0⟩ (growFacts ⟨291,37,0⟩ (growFacts ⟨291,258,0⟩ (growFacts ⟨291,257,0⟩ (growFacts ⟨291,256,0⟩ (growFacts ⟨291,260,0⟩ (growFacts ⟨291,84,0⟩ genericSteps456Size))))))))))))))))))

theorem genericStepsFact209 : genericSteps504End.facts[209]? = some ⟨0,296,0⟩ :=
  (keepFact ⟨296,56,0⟩ (keepFact ⟨295,56,0⟩ (keepFact ⟨295,55,0⟩ (newFact ⟨0,296,0⟩ (growFacts ⟨0,297,0⟩ (growFacts ⟨297,296,0⟩ genericSteps480Size))))))

theorem genericStepsFact212 : genericSteps504End.facts[212]? = some ⟨296,56,0⟩ :=
  (newFact ⟨296,56,0⟩ (growFacts ⟨295,56,0⟩ (growFacts ⟨295,55,0⟩ (growFacts ⟨0,296,0⟩ (growFacts ⟨0,297,0⟩ (growFacts ⟨297,296,0⟩ genericSteps480Size))))))

theorem genericSteps504Size : genericSteps504End.facts.size = 213 :=
  (growFacts ⟨296,56,0⟩ (growFacts ⟨295,56,0⟩ (growFacts ⟨295,55,0⟩ (growFacts ⟨0,296,0⟩ (growFacts ⟨0,297,0⟩ (growFacts ⟨297,296,0⟩ genericSteps480Size))))))

end OathKernel
