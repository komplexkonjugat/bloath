import Oath.Wasm.Heap.Vec

/- The success path has the same load or store for either annotation.
   The failed comparison is observable only on the checked path. A
   failed proved check is a source proof gap, excluded by Defined. -/
namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR (Bounds)
open Oath.BIR.Generic (Values Datum World Instruction execute Check putWord)
set_option backward.match.sparseCases false

variable {p : Program} {d e : Map} {c : Site} {ls locals : Locals} {r : Ram} {s : BIR.Generic.State}
  {w : World} {row : Instruction} {x y z : Atom} {v : Vec} {values : Values}
  {src ix i n slot dst b ptr a : Nat} {q : Line} {mode : Bounds} {check : Check}
  {mem : Memory} {body : Seq} {xs : Bytes}

theorem passed (act : row.action = .guard check mode)
    (low : guardedLine mode (binary x y 0x5a) body e = some q)
    (left : Known c ls d.top x i) (right : Known c ls d.top y n) (lt : i < n)
    (ok : check.eval s w.memory = some (.ok (resumeAt s none values,w.memory)))
    (flow : Flow c r ls [] body {r with mem} locals []) (patch : Patch r.mem mem literals arena)
    (post : Live e c locals mem values) : Effect p c r ls s w row q := by
  have test := left.ge (r := r) right
  rw [decide_eq_false (Nat.not_le.mpr lt)] at test
  cases mode <;> cases low
  · refine .pass test (.next ?_ flow patch post)
    simp only [execute,act,BIR.Generic.checked,BIR.Generic.checked.resolve,ok]
  · refine .next ?_ flow patch post
    simp only [execute,act,BIR.Generic.checked,BIR.Generic.checked.resolve,ok]

theorem failed (h : Row p c r ls s w row d) (act : row.action = .guard check mode)
    (low : guardedLine mode (binary x y 0x5a) body e = some q)
    (left : Known c ls d.top x i) (right : Known c ls d.top y n) (le : n ≤ i)
    (bad : check.eval s w.memory = some (.error 3)) : Effect p c r ls s w row q := by
  have test := left.ge (r := r) right
  rw [decide_eq_true le] at test
  cases mode <;> cases low
  · refine .trap ?_ test
    simp [execute,act,BIR.Generic.checked,BIR.Generic.checked.resolve,bad]
  · exact False.elim (h.ok.proved (by
      simp [execute,act,BIR.Generic.checked,BIR.Generic.checked.resolve,bad]))

theorem read_byte (h : Row p c r ls s w row d) (act : row.action = .guard check mode)
    (low : loadLine d mode dst x y z = some q)
    (addr : Known c ls d.top x ptr) (idx : Known c ls d.top z i)
    (len : Known c ls d.top y n) (lt : i < n)
    (hit : r.mem.load (ptr+i) 1 = some a) (small : a < 256)
    (ok : check.eval s w.memory = some (.ok (BIR.Generic.write s dst a,w.memory))) :
    Effect p c r ls s w row q :=
  passed (d := d) (values := assign s.frame.get (.reg dst) (.word a)) act low idx len lt ok
    ((addr.load idx hit).seq (.set h.ty)) (.refl ..)
    ((h.live.bump a).write (fresh h.ty (smallByte small)) (.reg dst))

theorem get_effect (h : Row p c r ls s w row d)
    (act : row.action = .guard (.bufGet dst slot ix 8 false) mode)
    (get : d.vec slot = some v) (index : d.num ix = some x)
    (low : loadLine d mode dst v.ptr v.len x = some q) : Effect p c r ls s w row q := by
  obtain ⟨_,_,b,n,k,a,hit,buf⟩ := h.live.vec (Map.vector get)
  obtain ⟨i,read,idx⟩ := h.index index
  by_cases lt : i < n
  · obtain ⟨z,eq,sz,load⟩ := buf.cells _ lt
    refine read_byte h act low buf.ptr idx buf.len lt load sz ?_
    simp [Check.eval,buf.view hit,read,lt,eq,guard,show z < 2^8 from sz]
  · refine failed h act low idx buf.len (Nat.le_of_not_lt lt) ?_
    simp [Check.eval,buf.view hit,read,lt]

theorem string_effect (h : Row p c r ls s w row d)
    (act : row.action = .guard (.strByte dst src ix) mode)
    (get : d.str src = some (b,xs)) (index : d.num ix = some x)
    (low : loadLine d mode dst (.lit b) (.lit xs.length) x = some q) :
    Effect p c r ls s w row q := by
  obtain ⟨text,hi,cells⟩ := h.live.str (Map.string get)
  obtain ⟨i,read,idx⟩ := h.index index
  have bound : b+xs.length < 2^64 := Nat.lt_of_le_of_lt hi (by decide)
  have len : Known c ls d.top (.lit xs.length) xs.length :=
    ⟨Nat.lt_of_le_of_lt (Nat.le_add_left ..) bound,rfl⟩
  by_cases lt : i < xs.length
  · obtain ⟨load,sz⟩ := cells i lt
    rw [Lane.bytes,Nat.one_mul] at load
    refine read_byte h act low ⟨Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound,rfl⟩ idx len lt load sz ?_
    simp [Check.eval,text,read,lt]
  · refine failed h act low idx len (Nat.le_of_not_lt lt) ?_
    simp [Check.eval,text,read,lt]

theorem set_effect (h : Row p c r ls s w row d)
    (act : row.action = .guard (.bufSet slot ix src 8 false) mode)
    (get : d.vec slot = some v) (index : d.num ix = some x) (val : d.num src = some y)
    (low : guardedLine mode (binary x v.len 0x5a) (saveByte v.ptr x y) (d.replace slot v) = some q) :
    Effect p c r ls s w row q := by
  obtain ⟨_,free,b,n,k,a,hit,buf⟩ := h.live.vec (Map.vector get)
  obtain ⟨i,read,idx⟩ := h.index index
  obtain ⟨z,value,kz,sz⟩ := h.byte val (fun bad => by
    cases mode <;> simp [execute,act,BIR.Generic.checked,BIR.Generic.checked.resolve,
      Check.rejectsMax,Check.eval,buf.view hit,read,bad])
  by_cases lt : i < n
  · have hi : b+i+1 ≤ heapStop := by
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans lt buf.size) _) buf.room.2.2
    obtain ⟨u,save⟩ := can_store (Nat.le_trans hi h.room) z
    have patch : Patch r.mem u heapStart heapBytes :=
      (replaced save).extend (Nat.le_trans buf.room.1 (Nat.le_add_right ..)) hi
    have cells := buf.cells.store (l := n) (fun _ h _ => h) sz save
    refine passed (d := d) (values := assign s.frame.get (.slot slot)
      (.buffer (.word 8) n (putWord a i z))) act low idx buf.len lt ?_
      (buf.ptr.store idx kz save) (patch.extend (by decide) (by decide)) ?_
    · simp [Check.eval,buf.view hit,read,value,lt]; rfl
    · rw [← reset]
      exact ((h.live.erase (.slot slot)).heap free patch).buffer (b := v) free
        ⟨buf.ptr,buf.len,buf.cap,buf.room,buf.size,cells⟩ _
  · refine failed h act low idx buf.len (Nat.le_of_not_lt lt) ?_
    simp [Check.eval,buf.view hit,read,value,lt]

theorem pop_effect (h : Row p c r ls s w row d)
    (act : row.action = .guard (.bufPop dst slot 8) mode)
    (get : d.vec slot = some v) (low : popLine d mode dst slot v = some q) :
    Effect p c r ls s w row q := by
  obtain ⟨_,free,b,n,k,a,hit,buf⟩ := h.live.vec (Map.vector get)
  have zero : Known c ls d.top (.lit 0) 0 := ⟨by decide,rfl⟩
  by_cases eq : n = 0
  · refine failed h act low zero buf.len (Nat.le_of_eq eq) ?_
    simp [Check.eval,buf.owner hit,eq]
  · have pos := Nat.pos_of_ne_zero eq
    have lt := Nat.sub_lt pos (by decide : 0 < 1)
    obtain ⟨z,elem,sz,load⟩ := buf.cells _ lt
    have idx := fresh (ls := ls) h.ty (Nat.lt_trans lt buf.len.1)
    have flow := ((buf.len.sub (r := r) pos).seq (.set h.ty)).seq
      ((buf.ptr.bump (n-1)).load idx load)
    have post := (shorten_live h buf free (Nat.sub_le n 1)).bump z
    refine passed (d := d) (values := assign (assign s.frame.get (.slot slot)
      (.buffer (.word 8) (n-1) a)) (.reg dst) (.word z)) act low zero buf.len pos ?_
      (flow.seq (.set h.ty')) (.refl ..) (post.write (fresh h.ty' (smallByte sz)) _)
    simp [Check.eval,buf.owner hit,eq,elem,guard,show z < 2^8 from sz]; rfl

theorem guard_effect (h : Row p c r ls s w row d) (act : row.action = .guard check mode)
    (low : lowerGuard d mode check = some q) : Effect p c r ls s w row q := by
  cases check <;> try contradiction
  case bufGet =>
    obtain ⟨⟨rfl,rfl⟩,rest⟩ := guarded low
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,idx,low⟩ := Option.bind_eq_some_iff.mp rest
    exact get_effect h act get idx low
  case bufSet =>
    obtain ⟨⟨rfl,rfl⟩,rest⟩ := guarded low
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,idx,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,val,low⟩ := Option.bind_eq_some_iff.mp rest
    exact set_effect h act get idx val low
  case bufPop =>
    obtain ⟨rfl,rest⟩ := guarded low
    obtain ⟨_,get,low⟩ := Option.bind_eq_some_iff.mp rest
    exact pop_effect h act get low
  case strByte =>
    obtain ⟨_,rest⟩ := guarded low
    obtain ⟨⟨_,_⟩,get,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,idx,low⟩ := Option.bind_eq_some_iff.mp rest
    exact string_effect h act get idx low

end Oath.Wasm.Structural.Heap
