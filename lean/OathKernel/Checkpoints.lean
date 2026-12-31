import OathKernel.Generic
import OathKernel.Relocate

namespace OathKernel

set_option backward.match.sparseCases false

def publicHeads := genericHeads.take 57
def templateHeads := genericHeads.drop 57
def emptyTable : Table := #[]
def emptyBook : Book := {}

theorem joinLogs {xs ys : List Row} {t : Table} {g : Grants} {b c d : Book}
    (p : xs.foldlM (submit t g) b = some c)
    (q : ys.foldlM (submit t g) c = some d) :
    (xs ++ ys).foldlM (submit t g) b = some d := by
  rw [checked_prefix,p]; exact q

end OathKernel
