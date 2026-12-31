import Oath.BIR.Generic.Buffers

/- A mutable parameter carries a ticket, never a cached address. Both
   sequence and buffer guards resolve the binding at the current step.
   The stack saves rights, while all scopes use the same physical heap. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Memory.region_iff {m : Memory} :
    m.region t slot k = some r ↔ t < m.loans.next ∧ m.loans.rights.live t = some r ∧
      r.size < 2^64 ∧ r.slot = slot ∧ r.kind = k := by
  simp [region,guard,Option.bind_eq_some_iff,-not_and]

-- A repeated ticket in a different slot cannot witness two live views.
-- Distinct tickets cannot authorize the same physical cell either.
theorem Memory.exclusive {m : Memory} (a : m.region t s k = some x)
    (b : m.region u q h = some y) (left : x.owns addr) (right : y.owns addr) :
    t = u ∧ s = q ∧ k = h ∧ x = y := by
  obtain ⟨_,tx,_,xs,xk⟩ := region_iff.mp a
  obtain ⟨_,uy,_,yq,yh⟩ := region_iff.mp b
  have same := m.loans.rights.exclusive _ _ _ _ _ tx uy left right
  cases same
  cases Option.some.inj (tx.symm.trans uy)
  exact ⟨rfl,xs.symm.trans yq,xk.symm.trans yh,rfl⟩

theorem Memory.loan_frame {m : Memory} (a : m.region t s k = some x)
    (b : m.region u q h = some y) (apart : s ≠ q) (ix : i < x.size) (jy : j < y.size) (v : Nat) :
    let updated := m.write x i v
    updated.heap (x.base+i) = v ∧ updated.heap (y.base+j) = m.heap (y.base+j) ∧
      updated.region t s k = some x ∧ updated.region u q h = some y := by
  obtain ⟨_,tx,_,xs,_⟩ := region_iff.mp a
  obtain ⟨_,uy,_,yq,_⟩ := region_iff.mp b
  have ne : t ≠ u := by
    rintro rfl
    cases Option.some.inj (tx.symm.trans uy)
    exact apart (xs.symm.trans yq)
  have frame := m.frame t u x y tx uy ne i j v ix jy
  exact ⟨frame.1,frame.2,a,b⟩

theorem loan_view {s : State} {m : Memory} (ticket : s.frame.get (.slot slot) = some (.loan t))
    (live : m.region t slot .sequence = some r) (extent : e = none ∨ e = some r.size) :
    view s m slot (some ⟨r.width,.loan e⟩) = some
      ⟨r.size,fun i => m.heap (r.base+i),some fun i v => (advance s,m.write r i v)⟩ := by
  rcases extent with rfl | rfl <;> simp [view,ticket,live,guard]

theorem loan_buffer {s : State} {m : Memory} (ticket : s.frame.get (.slot slot) = some (.loan t))
    (live : m.region t slot .buffer = some r) :
    bufferView s m slot (.word r.width) true = some
      ⟨r.size,fun i => .word (m.heap (r.base+i)),fun i v => (advance s,m.write r i v)⟩ := by
  simp [bufferView,ticket,live,guard]

theorem loan_store {s : State} {m : Memory} (ticket : s.frame.get (.slot slot) = some (.loan t))
    (live : m.region t slot .sequence = some r) (extent : e = none ∨ e = some r.size)
    (idx : operand s 64 ix = some i) (value : operand s r.width src = some v)
    (hit : i < r.size) (o : Origin) (d : Nat) :
    let shape := Shape.mk r.width (.loan e)
    let u := m.write r i v
    checked s m o (.store slot ix src shape) .checked = .tick (.run (advance s)) u ∧
      checked (advance s) u o (.load d slot ix shape) .checked =
        .tick (.run (write (advance s) d v)) u ∧
      u.loans = m.loans ∧ u.callers = m.callers ∧ (advance s).saved = s.saved ∧
      (advance s).frame.get = s.frame.get := by
  intro shape u
  have next := loan_view (s := advance s) (m := u) ticket live extent
  have read : operand (advance s) 64 ix = some i := idx
  have cell : u.heap (r.base+i) = v := load_store_same ..
  refine ⟨?_,?_,rfl,rfl,rfl,rfl⟩
  · simp [shape,checked,checked.resolve,Check.eval,loan_view ticket live extent,idx,value,hit,u]
  · simp [shape,checked,checked.resolve,Check.eval,next,read,readAt,hit,cell,guard,(operand_iff.mp value).2]

theorem loan_bufSet {s : State} {m : Memory} (ticket : s.frame.get (.slot slot) = some (.loan t))
    (live : m.region t slot .buffer = some r) (idx : operand s 64 ix = some i)
    (value : operand s r.width src = some v) (hit : i < r.size) (o : Origin) (d : Nat) :
    let u := m.write r i v
    checked s m o (.bufSet slot ix src r.width true) .checked = .tick (.run (advance s)) u ∧
      checked (advance s) u o (.bufGet d slot ix r.width true) .checked =
        .tick (.run (write (advance s) d v)) u ∧
      u.region t slot .buffer = some r ∧ (advance s).frame.get = s.frame.get ∧
      (advance s).saved = s.saved := by
  intro u
  have next := loan_buffer (s := advance s) (m := u) ticket live
  refine ⟨?_,bufGet_step next idx hit ?_ (operand_iff.mp value).2 d o,live,rfl,rfl⟩
  · simp [checked,checked.resolve,Check.eval,loan_buffer ticket live,idx,value,hit,u]
  · exact congrArg Datum.word (load_store_same ..)

theorem inactive_ticket {s : State} {m : Memory} (ticket : s.frame.get (.slot slot) = some (.loan t))
    (dead : m.loans.rights.live t = none ∨ m.loans.next ≤ t) :
    (∀ shape, view s m slot shape = none) ∧
      ∀ ty shared, bufferView s m slot ty shared = none := by
  have invalid (k) : m.region t slot k = none := by
    rcases dead with gone | future
    · simp [Memory.region,gone]
    · simp only [Memory.region,guard,ite_eq_right (Nat.not_lt.mpr future)]; rfl
  simp [view,bufferView,ticket,invalid]

theorem loan_refused {s : State} {m : Memory} (ticket : s.frame.get (.slot slot) = some (.loan t))
    (dead : m.loans.rights.live t = none) (d ix src w : Nat) (shape : Shape) (o : Origin) :
    Refused s m (.load d slot ix shape) ∧ Refused s m (.store slot ix src shape) ∧
      ∀ b, checked s m o (.bufGet d slot ix w true) b = finish s m .unsupported ∧
        checked s m o (.bufSet slot ix src w true) b = finish s m .unsupported := by
  obtain ⟨seq,buf⟩ := inactive_ticket (m := m) ticket (.inl dead)
  have fail := shape_invalid (seq (some shape)) d ix src [] .contract
  refine ⟨fail.1,fail.2.1,fun b => ⟨?_,?_⟩⟩
  · exact (buffer_invalid (c := .bufGet d slot ix w true) (by rfl)
      (by simp [Check.eval,buf])).2 o b
  · exact (buffer_invalid (c := .bufSet slot ix src w true) (by rfl)
      (by simp [Check.eval,buf])).2 o b

-- Closing restores the exact former rights and leaves both the write
-- and the allocation of the now-inaccessible child ticket observable.
theorem Memory.close_child {m : Memory} (parent : m.region t src k = some x)
    (grant : m.loans.lend t off n slot = some b) (inside : i < n) (v : Nat) :
    let child := Region.mk (x.base+off) n x.width slot k
    let inner := {m with loans := b}
    let written := inner.write child i v
    let restored := {written with loans := {m.loans with next := b.next}}
    inner.loans.rights.live t = none ∧ inner.region m.loans.next slot k = some child ∧
      written.loans.close m.loans.next = some restored.loans ∧
      restored.region t src k = some x ∧ restored.loans.rights.live m.loans.next = none ∧
      restored.heap (x.base+(off+i)) = v ∧ off+i < x.size := by
  intro child inner written restored
  obtain ⟨_,owner,small,_,kind⟩ := region_iff.mp parent
  obtain ⟨next,suspended,⟨r,old,fits,live⟩,close,fresh,lt,_⟩ := Loans.bracket grant
  cases Option.some.inj (old.symm.trans owner)
  cases kind
  refine ⟨suspended,region_iff.mpr ⟨?_,live,?_,rfl,rfl⟩,?_,region_iff.mpr
    ⟨?_,owner,small,(region_iff.mp parent).2.2.2.1,rfl⟩,fresh,?_,?_⟩
  · exact next.symm ▸ Nat.lt_succ_self m.loans.next
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left n off) fits) small
  · change b.close _ = some {m.loans with next := b.next}
    rw [next,close]
  · exact Nat.lt_trans lt (next.symm ▸ Nat.lt_succ_self m.loans.next)
  · rw [← Nat.add_assoc]; exact load_store_same ..
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside off) fits

theorem Memory.unwind_enter (m : Memory) (heap : Heap) (l : Loans) :
    ({m.enter with heap,loans := l} : Memory).unwind =
      {m.unwind with heap,loans := {m.unwind.loans with next := l.next}} := by
  cases m with
  | mk _ _ callers => cases callers <;> rfl

theorem Memory.scope_write (m : Memory) (l : Loans) (r : Region) (i v : Nat) :
    let written := ({m.enter with loans := l} : Memory).write r i v
    written.leave.loans = {m.loans with next := l.next} ∧ written.leave.callers = m.callers ∧
      written.leave.heap (r.base+i) = v ∧ written.unwind.heap (r.base+i) = v ∧
      written.unwind.loans.rights = m.unwind.loans.rights ∧
      written.unwind.loans.next = l.next ∧ written.unwind.callers = [] ∧ written.unwind.loans.saved = [] := by
  intro written
  exact ⟨rfl,rfl,load_store_same ..,load_store_same ..,
    congrArg (fun w => w.loans.rights) (m.unwind_enter written.heap l),rfl,rfl,rfl⟩

theorem Reply.bad_permissions {r : Reply} {w : World}
    (invalid : r.permissions.foldlM Permission.apply (r.transfer.scope w.memory).loans = none)
    (s : State) (bytes : List Nat) :
    Packets.machine.next (i := (.run s,w)) (Packets.Op.request bytes) r =
      (.stop s .unsupported,⟨w.memory.unwind,.interaction (point s) bytes r.events::w.history,w.mode⟩) := by
  change ((r.resolve w.memory).1.next s,World.mk (r.resolve w.memory).2 _ _) = _
  simp only [resolve,invalid,Transfer.next]

theorem Reply.invoke_scope {m : Memory}
    (grant : m.enter.loans.lend t off n slot = some b)
    (id dst : Nat) (caller callee : Values) (events : List Nat) :
    let call := Transfer.invoke id dst caller callee
    let r := Reply.mk call m.heap events [.lend t off n slot]
    r.resolve m = (call,{m.enter with loans := b}) ∧
      (r.update m).loans.rights.live t = none ∧
      (r.update m).leave = {m with loans := {m.loans with next := m.loans.next+1}} := by
  intro call r
  have result : r.resolve m = (call,{m.enter with loans := b}) := by
    simp [r,call,resolve,Transfer.scope,Permission.apply,grant,Memory.enter] at *
  have next : b.next = m.loans.next+1 := (Loans.bracket grant).1
  refine ⟨result,?_,?_⟩
  · rw [update,result]; exact (Loans.bracket grant).2.1
  · rw [update,result]
    change {m with loans := {m.loans with next := b.next}} = _
    rw [next]

theorem return_scope {s : State} (saved : s.saved = caller::rest)
    (result : s.frame.get (.reg d) = some v) (m : Memory) (heap : Heap) (l : Loans)
    (p : Code) (mode : Mode) :
    let child := {m.enter with heap,loans := l}
    execute p mode s child {action := .ret d} =
      .tick (.run (caller.resume rest v)) {m with heap,loans := {m.loans with next := l.next}} ∧
    ∀ x, x ≠ .reg caller.dst → (caller.resume rest v).frame.get x = caller.frame.get x := by
  intro child
  refine ⟨by simp only [execute,result,saved]; rfl,?_⟩
  intro x ne
  simp [Saved.resume,Frame.write,ne]

end Oath.BIR.Generic
