import Oath.Wasm.Float.Vector
import Oath.BIR.Generic.Constants

/- Trace only fetched instructions, using the original definition, block
   and PC. A source transfer that changes only the descriptor map may
   take zero target steps. Every source instruction consumes trace fuel. -/
namespace Oath.Wasm.Structural.Float
open BIR (Loc)
open BIR.Generic (Action Code Config Datum World Instruction Wide point execute)
open Linear (Seq)
open Heap (Atom successor)
set_option backward.match.sparseCases false

structure Next where
  map : Map
  jump : Option Nat := none

def pass (d : Map) : Action → Option Next
  | .literal r a => do
    guard (a < 2^64)
    return ⟨d.assign (.reg r) none 0 (.num 64 (.lit a)),none⟩
  | .copy i j take => do
    return ⟨d.assign i (if take then some j else none) 0 (← d.get j),none⟩
  | .array r (some w) args => do
    return ⟨d.assign (.reg r) none 0 (.array w (← args.mapM (d.arg w))),none⟩
  | .drop r => some ⟨d.erase r,none⟩
  | .jump j => some ⟨d,some j⟩
  | .fp i (.move f j take) => do
    let a ← d.scalar f.width j
    return ⟨d.assign i (if take then some j else none) 0 (.num f.width a),none⟩
  | .fp i (.bitcast f r) => do
    return ⟨d.assign i none 0 (.num f.width (← d.arg f.width r)),none⟩
  | _ => none

structure Line where
  next : Next
  count : Nat
  code : Seq

def storeAt (d : Map) (i : Loc) (kill : Option Loc) (q : Chunk) : Line :=
  ⟨⟨d.assign i kill q.count q.value,none⟩,q.count,q.code⟩

def lower (d : Map) : Action → Option Line
  | .fp i op => do return storeAt d i op.kill (← fp d op)
  | .simd i t op _ => do return storeAt d i op.kill (← simd d t op)
  | a => do return ⟨← pass d a,0,[]⟩

variable {p : Code} {s : BIR.Generic.State} {w : World} {row : Instruction}
  {d : Map} {c : Site} {ls : Locals} {l : Line} {next : Next} {i : Loc} {kill : Option Loc}
  {q : Chunk} {pred : Datum → Prop}

def Continues (c : Site) (ls : Locals) (s : BIR.Generic.State) (next : Next)
    (u : BIR.Generic.State) :=
  point u = successor (point s) next.jump ∧ u.saved = s.saved ∧ Live next.map c ls u.frame.get

theorem ordinary (hit : BIR.Generic.fetch p (point s) = some row)
    (other : row.action.floating = false) {u : BIR.Generic.State}
    (run : execute p w.mode s w.memory row = .tick (.run u) w.memory) :
    ∀ j, Wide p (.run s,w) j ↔ j = (.run u,w) :=
  fun _ => Iff.trans ⟨Wide.ordinary hit other,Wide.canonical⟩ (BIR.Generic.tick_iff hit w run)

theorem pass_ok (hit : BIR.Generic.fetch p (point s) = some row) (h : Live d c ls s.frame.get)
    (ok : pass d row.action = some next) (w : World) :
    next.map.top = d.top ∧ ∃ u, (∀ j, Wide p (.run s,w) j ↔ j = (.run u,w)) ∧
      Continues c ls s next u := by
  cases act : row.action <;> rw [act] at ok <;> try contradiction
  case literal r a =>
    obtain ⟨small,eq⟩ := guarded ok
    cases eq
    refine ⟨rfl,s.write (.reg r) (.word a),ordinary hit (by rw [act]; rfl) ?_,rfl,rfl,
      h.assign _ _ (fun h => h) ⟨a,rfl,⟨small,rfl⟩,small⟩⟩
    simp only [execute,act]; rfl
  case copy i j take =>
    obtain ⟨t,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨a,read,rep⟩ := h _ _ get
    refine ⟨rfl,s.write i a (if take then some j else none),ordinary hit (by rw [act]; rfl) ?_,
      rfl,rfl,h.assign _ _ (fun h => h) rep⟩
    simp only [execute,act,read]
  case array r width args =>
    cases width with
    | none => contradiction
    | some width =>
      obtain ⟨xs,get,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨as,read,rep⟩ := h.gather get
      refine ⟨rfl,s.write (.reg r) (array width as),ordinary hit (by rw [act]; rfl) ?_,
        rfl,rfl,h.assign _ _ (fun h => h) ⟨_,rfl,rep⟩⟩
      have small := List.all_eq_true.mpr (fun z hz => decide_eq_true (data_small rep z hz))
      have run := (BIR.Generic.array_words read small r p w.mode w.memory).1
      simp only [execute,act] at run ⊢
      exact run
  case drop r =>
    cases ok
    refine ⟨rfl,BIR.Generic.release s r,ordinary hit (by rw [act]; rfl) ?_,rfl,rfl,?_⟩
    · simp only [execute,act]
    · intro i t get
      simp only [Map.erase,BIR.Generic.release] at get ⊢
      split at get
      · contradiction
      · next ne => rw [ite_eq_right ne]; exact h i t get
  case jump j =>
    cases ok
    exact ⟨rfl,s.goto j,ordinary hit (by rw [act]; rfl) (by simp only [execute,act]),rfl,rfl,h⟩
  case fp i op =>
    cases op <;> try contradiction
    case move f j take =>
      obtain ⟨x,get,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨a,read,rep⟩ := h.scalar get
      exact ⟨rfl,_,fun _ => Wide.copy hit act read rep.2,rfl,rfl,
        h.assign _ _ (fun h => h) ⟨a,rfl,rep⟩⟩
    case bitcast f r =>
      obtain ⟨x,get,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨a,read,rep⟩ := h.arg get
      refine ⟨rfl,s.write i (.word a),?_,rfl,rfl,h.assign _ _ (fun h => h) ⟨a,rfl,rep⟩⟩
      intro j
      rw [Wide.float_iff hit act read w]
      exact ⟨fun ⟨b,e,h⟩ => by change a = b at e; cases e; exact h,fun h => ⟨a,rfl,h⟩⟩

def Advances (p : Code) (c : Site) (ls : Locals) (s : BIR.Generic.State) (w : World) (l : Line) :=
  ∃ (α : Type) (r : α → Prop) (dst : α → Locals) (out : α → BIR.Generic.State),
    (∃ i, r i) ∧ Runs c ls [] l.code r dst (fun _ => []) ∧
    (∀ i, r i → Continues c (dst i) s l.next (out i)) ∧
    ∀ j, Wide p (.run s,w) j ↔ ∃ i, r i ∧ j = (.run (out i),w)

theorem store_ok (h : Live d c ls s.frame.get) (run : Computes c ls d.top q pred)
    (existsVal : ∃ v, pred v)
    (step : ∀ j, Wide p (.run s,w) j ↔ ∃ v, pred v ∧ j = (.run (s.write i v kill),w)) :
    Advances p c ls s w (storeAt d i kill q) := by
  obtain ⟨α,r,dst,out,go,rep,eq⟩ := run
  obtain ⟨v,hv⟩ := existsVal
  obtain ⟨index,choice,_⟩ := (eq v).mp hv
  refine ⟨α,r,dst,fun a => s.write i (out a) kill,⟨index,choice⟩,go,?_,?_⟩
  · intro j hj
    exact ⟨rfl,rfl,h.assign _ _ (rep _ hj).1 (rep _ hj).2⟩
  · intro j
    rw [step]
    constructor
    · rintro ⟨v,pv,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (eq v).mp pv
      exact ⟨_,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨_,(eq _).mpr ⟨_,ha,rfl⟩,rfl⟩

-- A common index witnesses both machines' successors. This includes
-- every legal payload, and the instruction sequence is independent of it.
theorem row_step (hit : BIR.Generic.fetch p (point s) = some row) (h : Live d c ls s.frame.get)
    (low : lower d row.action = some l) (types : slots c d.top l.count) (w : World) :
    l.next.map.top = d.top+l.count ∧ Advances p c ls s w l := by
  unfold lower at low
  split at low
  · next i op act =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨a,ok,go⟩ := fp_ok h get types
    refine ⟨rfl,store_ok h go ⟨_,a,op.same a,rfl⟩ ?_⟩
    intro j
    rw [Wide.float_iff hit act ok w]
    exact ⟨fun ⟨b,h,e⟩ => ⟨_,⟨b,h,rfl⟩,e⟩,fun ⟨_,⟨b,h,e⟩,u⟩ => ⟨b,h,by rw [e] at u; exact u⟩⟩
  · next i t op bytes act =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨v,ok,go⟩ := simd_ok h get types
    exact ⟨rfl,store_ok h go ⟨v,.same⟩ (fun _ => Wide.simd_iff hit act ok w)⟩
  · obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨top,u,step,live⟩ := pass_ok hit h get w
    refine ⟨top,Unit,fun _ => True,fun _ => ls,fun _ => u,⟨(),trivial⟩,Exact.nil,fun _ _ => live,?_⟩
    exact fun j => (step j).trans ⟨fun e => ⟨(),trivial,e⟩,fun ⟨_,_,e⟩ => e⟩

end Oath.Wasm.Structural.Float
