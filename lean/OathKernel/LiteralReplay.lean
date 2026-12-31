import OathKernel.Frames

/- Split conversion at concrete tables and proof logs. Every block still
   runs readNodes or submit. The final theorem accounts for the complete
   statement, the complete certificate, the exact budget and the close row. -/
namespace OathKernel

set_option backward.match.sparseCases false

variable {t v : Table} {ps qs ds xs ys : List Row} {a b s j n : Nat} {u w z : Book}

def Replay (t : Table) (u : Book) (xs : List Row) (w : Book) :=
  xs.foldlM (submit t #[]) u = some w

theorem Replay.append (first : Replay t u xs w) (last : Replay t w ys z) :
    Replay t u (xs ++ ys) z := by
  unfold Replay at *
  rw [checked_prefix,first]
  exact last

theorem literal_load (heads : readNodes #[] xs = some (t,[]))
    (split : ps = xs ++ [{op:=17,a:=a,b:=b,c:=s}])
    (ok : authorize t #[] [{op:=17,a:=a,b:=b,c:=s}] = some (goal t #[] a b s)) :
    load ps = some (goal t #[] a b s) := by
  rw [split,load,append_read heads
    (show readNodes t [{op:=17,a:=a,b:=b,c:=s}] =
      some (t,[{op:=17,a:=a,b:=b,c:=s}]) from rfl)]
  exact ok

theorem literal_closed (header : load ps = some (goal t #[] a b s))
    (heads : readNodes t ds = some (v,[])) (log : Replay v {} xs w)
    (last : w.facts[j]? = some ⟨a,b,0⟩) (split : qs = ds ++ (xs ++ [closeRow j]))
    (subject : decode (statement ps) = some ps) (payload : decode (statement qs) = some qs)
    (size : ps.length + qs.length = n) (fit : n ≤ cap) :
    check n (statement ps) (certificate ps qs) = .closed := by
  refine closed_iff.mpr (exact_check.mpr ⟨ps,qs,_,(framing.mp subject).1,(framing.mp payload).1,
    rfl,rfl,Nat.le_of_eq size,Nat.le_trans (Nat.le_of_eq size) fit,header,?_⟩)
  rw [split]
  exact log_verify heads log last s

end OathKernel
