import Oath.Wasm.Float.Trace

/- The same index relates the full set of possible successor states at
   each row. Compose it with the suffix on the actual emitted stack. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (Code Config World Wide point fetch)
open Heap (successor)
open Ground (Eventually must Path)
open Linear (Seq ops ready ready_append)
set_option backward.match.sparseCases false

def trace (p : Code) : Nat → BIR.Generic.Site → Map → Option Body
  | 0,_,_ => none
  | fuel+1,k,d => do
    let row ← fetch p k
    match row.action with
    | .ret r => return ⟨0,(← d.arg 64 r).read⟩
    | .branch cond y n =>
      let m ← d.arg 1 cond
      let x ← arm p fuel (successor k (some y)) d
      let z ← arm p fuel (successor k (some n)) d
      return ⟨0,select m x z⟩
    | a =>
      let l ← lower d a
      let tail ← trace p fuel (successor k l.next.jump) l.next.map
      return ⟨l.count+tail.count,l.code ++ tail.code⟩

def exitOps : List Instr := [.ret,.finish]

def Body.ops (b : Body) := Linear.ops b.code ++ exitOps

def answer (m : Module) (a : Nat) : State :=
  ⟨store m,result,.returned [raw a]⟩

def Simulation (p : Code) (i : Config) (c : Site) (ls : Locals) (b : Body) :=
  c.ready b.ops [] ∧ Terminates p i ∧
    Covers (c.atOps ls [] b.ops []) (Returns p i) (answer c.m)

variable {p : Code} {s : BIR.Generic.State} {w : World} {d : Map} {c : Site} {ls : Locals}
  {a n m k fuel : Nat} {b : Body} {code : Seq} {i : Config}

theorem slots_split (h : slots c n (m+k)) : slots c n m ∧ slots c (n+m) k := by
  induction m generalizing n with
  | zero => rw [Nat.zero_add] at h; exact ⟨rfl,h⟩
  | succ m ih =>
    rw [Nat.succ_add,slots,Bool.and_eq_true_iff] at h
    rw [slots,Bool.and_eq_true_iff,← Nat.add_assoc,Nat.add_right_comm]
    exact ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩

theorem return_tick (env : Env c ls []) (sig : c.fn.sig = signatureOf n)
    (ok : c.ready exitOps [.i64]) :
    Fixed (c.atOps ls [] exitOps [raw a]) (answer c.m a) := by
  have ty : (answer c.m a).typed := Bool.and_eq_true_iff.mpr ⟨env.healthy,rfl⟩
  refine Fixed.tick (issuing (env.typed (xs := [raw a]) ok) ty rfl ?_)
  change Cursor.leave (cursor c ls [.finish] [raw a]) true = _
  simp only [Cursor.leave,cursor,Site.frame,sig]; rfl

theorem finish (env : Env c ls []) (sig : c.fn.sig = signatureOf n)
    (exitOK : c.ready exitOps [.i64]) (check : ready c exitOps code)
    (unique : Unique p i a) (run : Exact c ls [] code ls [raw a]) :
    Simulation p i c ls ⟨0,code⟩ := by
  obtain ⟨first,go⟩ := run.run env check (fun _ _ => exitOK)
  have ret := return_tick (a := a) env sig exitOK
  have stop : Fixed (c.atOps ls [] (ops code ++ exitOps) []) (answer c.m a) := Fixed.before go ret
  refine ⟨first,unique.1,fun goal h => stop.all goal (fun _ _ => h a ((unique.2 a).mpr rfl)),?_⟩
  intro z hz
  rw [(unique.2 z).mp hz]
  exact stop.each () trivial

theorem simulate (env : Env c ls []) (sig : c.fn.sig = signatureOf n)
    (exitOK : c.ready exitOps [.i64]) (h : Live d c ls s.frame.get) (root : s.saved = [])
    (built : trace p fuel (point s) d = some b)
    (types : slots c d.top b.count) (check : ready c exitOps b.code) (w : World) :
    Simulation p (.run s,w) c ls b := by
  induction fuel generalizing s d ls b with
  | zero => contradiction
  | succ fuel ih =>
    rw [trace] at built
    obtain ⟨row,hit,rest⟩ := Option.bind_eq_some_iff.mp built
    split at rest
    · next r act =>
      obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨a,read,rep⟩ := h.scalar get
      exact finish env sig exitOK check (returning hit act read rep.2 root w) (load rep.1)
    · next r y n act =>
      obtain ⟨_,mask,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,yes,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,no,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨_,unique,run⟩ := branch_ok hit act h root mask yes no w
      exact finish env sig exitOK check unique run
    · obtain ⟨l,low,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨localOK,after⟩ := slots_split (m := l.count) (k := tail.count) types
      obtain ⟨left,right⟩ := ready_append (s := l.code) (t := tail.code) check
      obtain ⟨top,α,r,dst,out,live,run,cont,step⟩ := row_step hit h low localOK w
      rw [← top] at after
      have later (a) (ha : r a) : Simulation p (.run (out a),w) c (dst a) tail := by
        obtain ⟨pc,saved,values⟩ := cont a ha
        exact ih (run.env env a ha) values (saved.trans root) (by rw [pc]; exact more) after right
      obtain ⟨first,go⟩ := run.run env left (fun a ha => (later a ha).1)
      simp only [Simulation,Body.ops,ops,List.map_append,List.append_assoc]
      exact ⟨first,terminates_step step live (fun a ha => (later a ha).2.1),
        go.bind (r := fun a => Returns p (.run (out a),w))
          (fun a ha => (later a ha).2.2) (fun _ => first_return step)⟩

end Oath.Wasm.Structural.Float
