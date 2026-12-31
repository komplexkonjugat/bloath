import OathKernel.Checkpoints

namespace OathKernel

set_option backward.match.sparseCases false

theorem emptyFacts : emptyBook.facts.size = 0 := rfl

variable {fs : Facts} {k : Nat} {p : Fact}

theorem growFacts (f : Fact) (len : fs.size = k) : (fs.push f).size = k+1 := by
  rw [Array.size_push,len]

theorem newFact (f : Fact) (len : fs.size = k) : (fs.push f)[k]? = some f := by
  rw [← len,Array.getElem?_push_size]

theorem keepFact (f : Fact) (e : fs[k]? = some p) : (fs.push f)[k]? = some p := by
  have lt := (Array.getElem?_eq_some_iff.mp e).1
  rw [Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt,e]

end OathKernel
