import OathKernel.DrainData
import OathKernel.Shared

/- The fixed induction proof uses 19 substitutions and 11 facts. After
   replay, four substitutions and one specialization suffice for every
   argument. The step binder shadows the variable being specialized. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def drain (x : Tree) := Tree.fold .nil (fun p => p.right.right) x
def drainBase : Table := ((readNodes #[] drainHeads).getD (#[],[])).1
def drainBook := (drainSteps.foldlM (submit drainBase #[]) {}).getD {}

theorem drain_base : readNodes #[] drainHeads = some (drainBase,[]) := by rfl

theorem drain_replay : drainSteps.foldlM (submit drainBase #[]) {} = some drainBook ∧
    drainBook.plugs.size = 19 ∧ drainBook.facts[10]? = some ⟨0,29,0⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem drain_short : Small drainHeads ∧ Small drainSteps :=
  ⟨(framing.mp (show decode (statement drainHeads) = some drainHeads from rfl)).1,
   (framing.mp (show decode (statement drainSteps) = some drainSteps from rfl)).1⟩

def instances (a b x y z : Nat) : List Row :=
  [⟨20,2,x,0,x,0,0⟩, ⟨20,1,1,0,x,0,0⟩, ⟨21,a,y,19,20,0,0⟩,
   ⟨21,b,z,21,20,0,0⟩, ⟨49,0,z,10,0,22,0⟩]

variable {s t v : Table} {rs ss : List Row} {o : Book} {u : Plugs}
  {p q : Plug} {a b c i j k x y z : Nat} {ω : Relations} {d : Den}

theorem later_plug (e : u[i]? = some p) (q : Plug) : (u.push q)[i]? = some p := by
  have lt := (Array.getElem?_eq_some_iff.mp e).1
  rw [Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt]
  exact e

theorem next_plug (e : u.size = i) (q : Plug) : (u.push q)[i]? = some q :=
  e ▸ Array.getElem?_push_size

theorem instances_small (ha : a < 65536) (hb : b < 65536) (hx : x < 65536)
    (hy : y < 65536) (hz : z < 65536) : Small (instances a b x y z) := by
  intro r e
  simp only [instances,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [Row.small,ha,hb,hx,hy,hz]

structure DrainLaw (v : Table) (a b c : Nat) : Prop where
  top : hd v 0 = .top
  zero : hd v 1 = .nil
  closed : fresh v 1 0
  var : hd v 2 = .var 0
  body : hd v a = .fold 2 1 4 0
  motive : hd v b = .eq a 1
  universal : hd v c = .all b 0

theorem DrainLaw.renamed {g : IndexMap} (m : Renames g drainBase v)
    (fixed : ∀ i, i < 5 → g.atIndex i = i) : DrainLaw v (g.atIndex 5) (g.atIndex 6) (g.atIndex 29) := by
  have f0 := fixed 0 (by decide)
  have f1 := fixed 1 (by decide)
  have f2 := fixed 2 (by decide)
  have f4 := fixed 4 (by decide)
  constructor
  · rw [← f0]; exact m.atHead (h := .top) rfl
  · rw [← f1]; exact m.atHead (h := .nil) rfl
  · rw [← f1]; exact m.fresh (of_decide_eq_true rfl) rfl
  · rw [← f2]; exact m.atHead (h := .var 0) rfl
  · have h := m.atHead (i := 5) (h := .fold 2 1 4 0) rfl
    simp only [Head.rename,f2,f1,f4] at h
    exact h
  · have h := m.atHead (i := 6) (h := .eq 5 1) rfl
    simp only [Head.rename,f1] at h
    exact h
  exact m.atHead (h := .all 6 0) rfl

theorem DrainLaw.apply (law : DrainLaw v a b c) (arg : value v x = true)
    (call : hd v y = .fold x 1 4 0) (out : hd v z = .eq y 1)
    (size : o.plugs.size = 19) (has : o.facts[10]? = some ⟨0,c,0⟩) :
    ∃ w, (instances a b x y z).foldlM (submit v #[]) o = some w ∧
      w.facts[o.facts.size]? = some ⟨0,z,0⟩ := by
  let vx : Plug := ⟨2,x,0,x⟩
  let vz : Plug := ⟨1,1,0,x⟩
  let vy : Plug := ⟨a,y,0,x⟩
  let ve : Plug := ⟨b,z,0,x⟩
  let u := o.plugs.push vx
  let w := u.push vz
  let q := w.push vy
  let m := q.push ve
  have ux : u[19]? = some vx := next_plug size vx
  have wx := later_plug ux vz
  have wz : w[20]? = some vz := next_plug (by rw [Array.size_push,size]) vz
  have qz := later_plug wz vy
  have qy : q[21]? = some vy := next_plug (by simp [w,u,size]) vy
  have me : m[22]? = some ve := next_plug (by simp [q,w,u,size]) ve
  have sx : submit v #[] o ⟨20,2,x,0,x,0,0⟩ = some {o with plugs := u} := by
    have var : value v 2 = true := by rw [value,law.var]
    simp [submit,plugStep,seed,arg,var,law.var,u,vx]
  have sz : submit v #[] {o with plugs := u} ⟨20,1,1,0,x,0,0⟩ =
      some {o with plugs := w} := by
    have zero : value v 1 = true := by rw [value,law.zero]
    simp [submit,plugStep,seed,arg,zero,law.closed,w,vz]
  have sy : submit v #[] {o with plugs := w} ⟨21,a,y,19,20,0,0⟩ =
      some {o with plugs := q} := by
    change w[19]? = some vx at wx
    simp [submit,plugStep,wx,liftCheck,law.body,call,subAt,under,wz,vx,vz]
    rfl
  have se : submit v #[] {o with plugs := q} ⟨21,b,z,21,20,0,0⟩ =
      some {o with plugs := m} := by
    change q[20]? = some vz at qz
    simp [submit,plugStep,qy,liftCheck,law.motive,out,subAt,qz,vy,vz]
    rfl
  have last : submit v #[] {o with plugs := m} ⟨49,0,z,10,0,22,0⟩ =
      some ⟨m,o.facts.push ⟨0,z,0⟩⟩ := by
    simp [submit,infer,unary,has,me,law.universal,formula,law.top,out,ve]
  refine ⟨⟨m,o.facts.push ⟨0,z,0⟩⟩,?_,Array.getElem?_push_size⟩
  simp [instances,sx,sz,sy,se,last]

end OathKernel
