import Oath.Wasm.Float.Lanes

/- Operand checks are static. Every accepted row has live operands of
   the required extents, for all width-correct input bits and all choices
   made by earlier arithmetic. Descriptors may share immutable locals. -/
namespace Oath.Wasm.Structural.Float
open BIR (Loc)
open BIR.Generic (FP Simd Datum Values sliceWord Paired)
open Linear (Seq)
open Heap (Atom Known)
set_option backward.match.sparseCases false

inductive Item where
  | num (w : Nat) (x : Atom)
  | array (w : Nat) (xs : List Atom)
  | vec (f : FP) (xs : List Atom)

structure Map where
  top : Nat
  get : Loc → Option Item

def array (w : Nat) (xs : List Nat) := Datum.owned w xs.length (sliceWord xs)

def Represents (c : Site) (ls : Locals) (n : Nat) : Item → Datum → Prop
  | .num w x,v => ∃ a, v = .word a ∧ Holds c ls n w x a
  | .array w xs,v => ∃ as, v = array w as ∧ Data c ls n w xs as
  | .vec f xs,v => ∃ as, v = .lanes f as ∧ Data c ls n f.width xs as

def Live (d : Map) (c : Site) (ls : Locals) (values : Values) :=
  ∀ i t, d.get i = some t → ∃ v, values i = some v ∧ Represents c ls d.top t v

def arguments (ws : List Nat) : Map :=
  ⟨ws.length,fun
    | .slot i => (lookup ws i).map (fun w => .num w (.localAt i))
    | _ => none⟩

def Map.erase (d : Map) (slot : Nat) : Map :=
  ⟨d.top,fun i => if i = .slot slot then none else d.get i⟩

def Map.assign (d : Map) (i : Loc) (kill : Option Loc) (len : Nat) (v : Item) : Map :=
  ⟨d.top+len,fun j => if j = i then some v else if some j = kill then none else d.get j⟩

def Map.scalar (d : Map) (w : Nat) (i : Loc) : Option Atom := do
  let .num k x ← d.get i | none
  guard (k ≤ w ∨ (match x with | .lit a => decide (a < 2^w) | _ => false) = true)
  return x

def Map.arg (d : Map) (w r : Nat) := d.scalar w (.reg r)

def Map.vector (d : Map) (t : Simd) (i : Loc) : Option (List Atom) := do
  let .vec f xs ← d.get i | none
  guard (f = t.format ∧ xs.length = t.count)
  return xs

def Map.cells (d : Map) (width count r : Nat) : Option (List Atom) := do
  let .array w xs ← d.get (.reg r) | none
  guard (w = width ∧ xs.length = count)
  return xs

variable {d : Map} {c : Site} {ls ls' : Locals} {s : BIR.Generic.State}
  {i : Loc} {t : Simd} {x : Atom} {xs : List Atom} {as args : List Nat}
  {n w r a : Nat} {item : Item} {v : Datum}

theorem Represents.keep (h : Represents c ls n item v) (kept : Kept c ls n ls' w) :
    Represents c ls' w item v := by
  cases item with
  | num => obtain ⟨_,rfl,h⟩ := h; exact ⟨_,rfl,kept h.1,h.2⟩
  | array | vec => obtain ⟨_,rfl,h⟩ := h; exact ⟨_,rfl,keep_data h kept⟩

theorem Live.assign (h : Live d c ls s.frame.get) (i : Loc) (kill : Option Loc)
    (kept : Kept c ls d.top ls' (d.top+n)) (ok : Represents c ls' (d.top+n) item v) :
    Live (d.assign i kill n item) c ls' (s.write i v kill).frame.get := by
  intro j u get
  simp only [Map.assign,BIR.Stack.write,BIR.Frame.write] at get ⊢
  split at get
  · next eq => cases get; rw [ite_eq_left eq]; exact ⟨_,rfl,ok⟩
  · next ne =>
    split at get
    · contradiction
    · next alive =>
      rw [ite_eq_right ne,ite_eq_right alive]
      obtain ⟨_,hit,rep⟩ := h j u get
      exact ⟨_,hit,rep.keep kept⟩

theorem Live.scalar (h : Live d c ls s.frame.get) (ok : d.scalar w i = some x) :
    ∃ a, s.frame.get i = some (.word a) ∧ Holds c ls d.top w x a := by
  obtain ⟨it,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases it <;> try contradiction
  obtain ⟨size,eq⟩ := guarded rest
  cases eq
  obtain ⟨_,get,a,rfl,hx,lt⟩ := h _ _ hit
  refine ⟨a,get,hx,?_⟩
  rcases size with le|lit
  · exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le)
  · cases x with
    | lit => cases hx.2; exact of_decide_eq_true lit
    | localAt => contradiction

theorem Live.arg (h : Live d c ls s.frame.get) (ok : d.arg w r = some x) :
    ∃ a, BIR.Generic.operand s w r = some a ∧ Holds c ls d.top w x a := by
  obtain ⟨a,get,rep⟩ := h.scalar ok
  exact ⟨a,BIR.Generic.operand_iff.mpr ⟨by rw [BIR.Generic.word,get]; rfl,rep.2⟩,rep⟩

theorem Live.vector (h : Live d c ls s.frame.get) (ok : d.vector t i = some xs) :
    ∃ as, t.read s i = some as ∧ Data c ls d.top t.format.width xs as := by
  obtain ⟨it,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases it <;> try contradiction
  obtain ⟨⟨rfl,len⟩,eq⟩ := guarded rest
  cases eq
  obtain ⟨_,get,as,rfl,rep⟩ := h _ _ hit
  exact ⟨as,Simd.read_iff.mpr ⟨get,rep.length_eq.symm.trans len,data_small rep⟩,rep⟩

theorem Live.cells (h : Live d c ls s.frame.get) (ok : d.cells w n r = some xs) :
    ∃ as, s.frame.get (.reg r) = some (array w as) ∧ Simd.Words w n as ∧ Data c ls d.top w xs as := by
  obtain ⟨it,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases it <;> try contradiction
  obtain ⟨⟨rfl,len⟩,eq⟩ := guarded rest
  cases eq
  obtain ⟨_,get,as,rfl,rep⟩ := h _ _ hit
  exact ⟨as,get,⟨rep.length_eq.symm.trans len,data_small rep⟩,rep⟩

theorem Live.gather (h : Live d c ls s.frame.get) (ok : args.mapM (d.arg w) = some xs) :
    ∃ as, BIR.Generic.gather s args = some (as.map Datum.word) ∧ Data c ls d.top w xs as := by
  induction args generalizing xs with
  | nil => cases ok; exact ⟨[],rfl,.nil⟩
  | cons r rs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,hit,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨a,get,rep⟩ := h.scalar hit
    obtain ⟨as,tail,good⟩ := ih rest
    refine ⟨a::as,?_,.cons rep good⟩
    unfold BIR.Generic.gather at *
    rw [List.mapM_cons,get,tail]; rfl

structure Chunk where
  code : Seq
  count : Nat
  value : Item

def alias (t : Item) : Chunk := ⟨[],0,t⟩
def scalar (n w : Nat) (code : Seq) (fmt : Option FP) : Chunk :=
  ⟨commit code n fmt,1,.num w (.localAt n)⟩
def lanes (n : Nat) (ty : List Atom → Item) (ss : List Seq) (fmt : Option FP) : Chunk :=
  ⟨scatter fmt n ss,ss.length,ty (indices n ss.length)⟩

-- A chunk produces exactly the specified set of source values. Keep
-- both directions so continuation proofs need no selection principle.
def Computes (c : Site) (ls : Locals) (n : Nat) (q : Chunk) (p : Datum → Prop) :=
  ∃ (α : Type) (r : α → Prop) (dst : α → Locals) (out : α → Datum),
    Runs c ls [] q.code r dst (fun _ => []) ∧
    (∀ i, r i → Kept c ls n (dst i) (n+q.count) ∧ Represents c (dst i) (n+q.count) q.value (out i)) ∧
    ∀ v, p v ↔ ∃ i, r i ∧ v = out i

theorem alias_ok {p : Datum → Prop} (h : Represents c ls n item v) (eq : ∀ u, p u ↔ u = v) :
    Computes c ls n (alias item) p :=
  ⟨Unit,fun _ => True,fun _ => ls,fun _ => v,Exact.nil,fun _ _ => ⟨fun a => a,h⟩,
   fun u => (eq u).trans ⟨fun e => ⟨(),trivial,e⟩,fun ⟨_,_,e⟩ => e⟩⟩

theorem scalar_ok {p : Datum → Prop} {rel : Nat → Prop} {code : Seq} {fmt : Option FP}
    (types : slots c n 1) (run : Outputs c ls code fmt rel) (cap : w ≤ 64)
    (small : ∀ a, rel a → a < 2^w)
    (eq : ∀ v, p v ↔ ∃ a, rel a ∧ v = .word a) :
    Computes c ls n (scalar n w code fmt) p := by
  have ty := of_decide_eq_true (Bool.and_eq_true_iff.mp types).1
  refine ⟨Nat,rel,fun a => put ls n (raw a),Datum.word,run.store ty,?_,eq⟩
  intro a ha
  have lt := small a ha
  exact ⟨fun h => h.bump a,a,rfl,Heap.fresh ty (Nat.lt_of_lt_of_le lt
    (Nat.pow_le_pow_right (by decide) cap)),lt⟩

theorem lanes_ok {p : Datum → Prop} {rel : Nat → Nat → Prop} {ss : List Seq}
    {ty : List Atom → Item} {mk : List Nat → Datum} {fmt : Option FP}
    (types : slots c n ss.length) (run : Paired (Ready c ls n fmt rel) ss as)
    (cap : w ≤ 64) (small : ∀ zs, Paired rel as zs → ∀ a ∈ zs, a < 2^w)
    (rep : ∀ zs xs ls m, Data c ls m w xs zs → Represents c ls m (ty xs) (mk zs))
    (eq : ∀ v, p v ↔ ∃ zs, Paired rel as zs ∧ v = mk zs) :
    Computes c ls n (lanes n ty ss fmt) p := by
  refine ⟨List Nat,Paired rel as,place ls n,mk,batch run types,?_,eq⟩
  intro zs h
  have len := run.length_eq.trans h.length_eq
  simp only [lanes,len] at types ⊢
  exact ⟨keep_place ls n zs,rep _ _ _ _ (placed types cap (small _ h))⟩

end Oath.Wasm.Structural.Float
