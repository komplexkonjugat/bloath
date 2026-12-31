import Oath.X64.LLVM.Loops.Segments

/- Ordinary spills still live in the wrapper's top page. The caller
   additionally lends the complete downward reservation, including the
   near CALL slot. No object below RSP is inferred from a slice pointer. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File)
set_option backward.match.sparseCases false

def Within (lo i : Int) (n : Nat) := lo ≤ i ∧ i < 0 ∧ i+n ≤ 0
instance (lo i n) : Decidable (Within lo i n) := by unfold Within; infer_instance

-- Permissions alone say nothing about the order in which the stack was
-- touched. Bind each touch to the decoded operands and effective address
-- even if storing zero leaves the bytes unchanged. At a full page of
-- outstanding descent only the zero store is possible.
inductive ProbeAction (top : Nat) (before : State) (after : ByteMap) (p i : Int) :
    Mnemonic → List Operand → Int → Int → Prop
  | keep : p-i ≠ Probe.page → ProbeAction top before after p i op os p j
  | push {reg : GP} : p-i ≠ Probe.page → before.regs.read reg = some v →
      before.mem.store (ptr top (i-8)) 8 v = some after →
      ProbeAction top before after p i .push [.reg reg.val 64] (min p (i-8)) (i-8)
  | touch : before.address addr = .ok (ptr top i) → before.mem.store (ptr top i) 8 0 = some after →
      ProbeAction top before after p i .mov [.mem addr 64,.imm 0 w] (min p i) i

def Apart (x n y k : Nat) := x+n ≤ y ∨ y+k ≤ x

structure Geometry (b : World) (lo : Int) : Prop where
  deep : lo ≤ -4096
  stack : ∀ i n, Within lo i n → ptr b.sp lo ≤ ptr b.sp i ∧ ptr b.sp i+n ≤ b.sp
  linear : ∀ i n, Within lo i n → ptr b.sp (i+n) = ptr b.sp i+n
  separate : ∀ i w j n, File.allocated i w → Within lo j n →
    i + (w/8 : Nat) ≤ j ∨ j + n ≤ i → Apart (b.addr i) (w/8) (ptr b.sp j) n
  got : ∀ p, b.image.service p "_setjmp" = true → ∀ i n, Within lo i n →
    Apart p 8 (ptr b.sp i) n
  call : ∀ i : Int, Within lo (i-8) 8 → (i+8)%16 = 0 →
    SysV.beforeCall (ptr b.sp i) = true ∧ ptr b.sp (i-8)+8 = ptr b.sp i
  buffer : ∀ i j : Int, Within lo (i-8) 8 → i ≤ j → j+256 ≤ 0 → (j+8)%16 = 0 →
    ptr b.sp i ≤ ptr b.sp j ∧ ptr b.sp j % 16 = 0 ∧ ptr b.sp j + 256 < 2^64 ∧
    0 < ptr b.sp j ∧ b.parent ≠ ptr b.sp j
  distinct : ∀ i j, lo ≤ i → i ≤ 0 → lo ≤ j → j ≤ 0 → ptr b.sp i = ptr b.sp j → i = j

def Outside (b : World) (lo : Int) (q : Nat) :=
  (q < ptr b.sp lo ∨ b.sp ≤ q) ∧ (q < b.tls ∨ b.tls+0x5d8 ≤ q)

structure Safe (b : World) (lo : Int) (m : ByteMap) : Prop where
  geo : Geometry b lo
  stack : ∀ i n, Within lo i n → (n = 1 ∨ n = 8) → RW m (ptr b.sp i) n
  caller : ∀ q, Outside b lo q → m.cell q = b.start.core.mem.cell q

variable {b : World} {lo i : Int} {m u : ByteMap}

def Private (b : World) (lo : Int) (p n : Nat) :=
  ∀ q, Outside b lo q → ¬(p ≤ q ∧ q < p+n)

theorem Geometry.privateStack (g : Geometry b lo) (within : Within lo i n) :
    Private b lo (ptr b.sp i) n := by
  obtain ⟨le,hi⟩ := g.stack _ _ within
  rintro q ⟨a,_⟩ ⟨l,r⟩
  rcases a with x|x
  · exact Nat.not_lt_of_le (Nat.le_trans le l) x
  · exact Nat.not_lt_of_le (Nat.le_trans hi x) r

theorem privateTLS (p n : Nat) (ok : p+n ≤ 0x5d8) : Private b lo (b.tls+p) n := by
  rintro q ⟨_,tls⟩ ⟨l,r⟩
  rcases tls with x|x
  · exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right ..) l) x
  · rw [Nat.add_assoc] at r
    exact Nat.not_lt_of_le (Nat.le_trans (Nat.add_le_add_left ok _) x) r

theorem Geometry.privateCell (g : Geometry b lo) (layout : Arch.Layout b)
    (alloc : File.allocated i w) : Private b lo (b.addr i) (w/8) := by
  rcases alloc with ⟨le,lt,hi⟩|⟨lt,hi⟩
  · rw [World.addr,ite_eq_left lt]
    exact g.privateStack ⟨Int.le_trans g.deep le,lt,hi⟩
  · have limit := Int.le_trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hi
    rw [layout.placed _ lt limit]
    apply privateTLS
    apply Int.ofNat_le.mp
    rw [Int.natCast_add,Int.toNat_of_nonneg (Int.le_of_lt lt)]
    exact hi

theorem Safe.keep (r : Safe b lo m) (st : m.store p n x = some u) (ok : Private b lo p n) :
    Safe b lo u :=
  ⟨r.geo,fun _ _ h a => keep_rw st (r.stack _ _ h a),
    fun q h => (ByteMap.store_frame st (ok q h)).trans (r.caller _ h)⟩

def Clear (cs : List Target.Cell) (i : Int) (n : Nat) :=
  (cs.all fun c => c.endAt ≤ i || i+n ≤ c.addr) = true
instance (cs i n) : Decidable (Clear cs i n) := by unfold Clear; infer_instance

theorem preserve (r : Safe b lo m) (mem : Memory b cs m) (within : Within lo i n)
    (clear : Clear cs i n) (st : m.store (ptr b.sp i) n v = some u) :
    Safe b lo u ∧ Memory b cs u := by
  refine ⟨r.keep st (r.geo.privateStack within),ByteMap.store_exec st mem.text,
    (apart_load st (.inr (r.geo.stack _ _ within).2)).trans mem.ret,
    fun q hit => (apart_load st (r.geo.got _ hit _ _ within)).trans (mem.got _ hit),
    fun _ _ a w => keep_rw st (mem.writable _ _ a w),?_⟩
  intro c hc
  obtain ⟨alloc,x,hit,rest⟩ := mem.cells _ hc
  have apart := List.all_eq_true.mp clear _ hc
  simp only [Bool.or_eq_true,decide_eq_true_eq] at apart
  exact ⟨alloc,x,(apart_load st (r.geo.separate _ _ _ _ alloc within apart)).trans hit,rest⟩

theorem Within.byte (h : Within lo i n) (lt : j < n) : Within lo (i+j) 1 := by
  have endAt : i+j+((1:Nat) : Int) ≤ i+n := by
    rw [Int.add_assoc,← Int.natCast_add]
    exact Int.add_le_add_left (Int.ofNat_le.mpr lt) _
  have hi := Int.le_trans endAt h.2.2
  exact ⟨Int.le_trans h.1 (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)),
    Int.lt_of_add_one_le hi,hi⟩

theorem Clear.byte (h : Clear cs i n) (lt : j < n) : Clear cs (i+j) 1 := by
  apply List.all_eq_true.mpr
  intro c mem
  have ok := List.all_eq_true.mp h _ mem
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ok ⊢
  rcases ok with a|a
  · exact .inl (Int.le_trans a (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)))
  · right
    rw [Int.add_assoc,← Int.natCast_add]
    exact Int.le_trans (Int.add_le_add_left (Int.ofNat_le.mpr lt) _) a

def Borrowed (b : World) (lo : Int) (base : Nat) (xs : List Nat) :=
  ∀ j, j < xs.length → b.start.core.mem.load (base+j*4) 4 = some (BIR.Generic.sliceWord xs j) ∧
    (∀ k, k < 4 → Outside b lo (base+j*4+k))

inductive Resident (b : World) (lo : Int) (m : ByteMap) : Option Int → Heap → Prop
  | empty : Resident b lo m none .empty
  | slice : Borrowed b lo p xs → Resident b lo m none (.slice p xs)
  | array {i : Int} : Within lo i n → (∀ j, j < n → m.load (ptr b.sp i+j) 1 = some (data j)) →
      Resident b lo m (some i) (.array n data)

theorem Resident.other (r : Resident b lo m none h) (u : ByteMap) : Resident b lo u none h := by
  cases r with
  | empty => exact .empty
  | slice ok => exact .slice ok

theorem Safe.read (r : Safe b lo m) (resident : Resident b lo m none (.slice p xs))
    (lt : j < xs.length) : m.load (p+j*4) 4 = some (BIR.Generic.sliceWord xs j) := by
  cases resident with
  | slice ok =>
    obtain ⟨get,apart⟩ := ok j lt
    exact (same_load fun _ h => r.caller _ (apart _ h)).trans get

theorem Geometry.index (g : Geometry b lo) (h : Within lo i n) (lt : j < n) :
    ptr b.sp (i+j) = ptr b.sp i+j :=
  g.linear _ _ ⟨h.1,h.2.1,Int.le_trans (Int.add_le_add_left (Int.ofNat_le.mpr (Nat.le_of_lt lt)) _) h.2.2⟩

theorem Safe.write (r : Safe b lo m) (mem : Memory b cs m)
    (resident : Resident b lo m (some i) (.array n a)) (clear : Clear cs i n)
    (lt : j < n) (small : v < 256) :
    ∃ out, m.store (ptr b.sp i+j) 1 v = some out ∧ Safe b lo out ∧ Memory b cs out ∧
      Resident b lo out (some i) (.array n (BIR.storeByte a j v)) := by
  cases resident with
  | array span read =>
    have addr := r.geo.index span lt
    obtain ⟨out,st,get⟩ := write_bytes (r.stack _ _ (span.byte lt) (.inl rfl)) v
    obtain ⟨safe,bytes⟩ := preserve r mem (span.byte lt) (clear.byte lt) st
    rw [addr] at st get
    refine ⟨out,st,safe,bytes,.array span ?_⟩
    intro k hk
    by_cases eq : k = j
    · rw [eq,BIR.load_store_same,get,Nat.mod_eq_of_lt small]
    rw [BIR.load_store_other _ _ _ _ eq,← read k hk]
    apply apart_load st
    rcases Nat.lt_or_gt_of_ne eq with le|gt
    · exact .inl (Nat.add_le_add_left le _)
    · exact .inr (Nat.add_le_add_left gt _)

-- A libc call writes exactly the requested bytes. The ascending sequence
-- is a specification of its post-state; intermediate states are private.
def paint (m : ByteMap) (p v : Nat) : Nat → Option ByteMap
  | 0 => some m
  | k+1 => do (← paint m p v k).store (p+k) 1 v

-- Execute a large fill with one overlay. Check permissions against the
-- old mapping, then prove the result equal to successive byte stores.
def overlay (m : ByteMap) (p v n : Nat) : ByteMap :=
  ⟨fun q => if p ≤ q ∧ q < p+n then
    (m.cell q).map fun c => {c with byte := v.toUInt8} else m.cell q⟩

def fillBytes (m : ByteMap) (p v n : Nat) : Option ByteMap :=
  if (List.range n).all (fun i => m.covers ByteMap.writable (p+i) 1) then
    some (overlay m p v n)
  else none

theorem overlaid (run : paint m p v n = some u) : u = overlay m p v n := by
  induction n generalizing u with
  | zero =>
    cases run
    apply congrArg ByteMap.mk
    funext q
    exact (ite_eq_right (fun h => Nat.not_lt_of_le h.1 h.2)).symm
  | succ k ih =>
    obtain ⟨a,prior,st⟩ := Option.bind_eq_some_iff.mp run
    cases ih prior
    unfold ByteMap.store at st
    split at st <;> try contradiction
    cases st
    apply congrArg ByteMap.mk
    funext q
    by_cases same : q = p+k
    · subst q
      simp only [overlay,Nat.le_refl,Nat.lt_succ_self,and_self,ite_true,Nat.lt_irrefl,
          and_false,ite_false,Nat.sub_self,Nat.pow_zero,Nat.div_one,Nat.le_add_right,
          ← Nat.add_assoc]
    have ne : ¬(p+k ≤ q ∧ q < p+k+1) :=
      fun z => same (Nat.le_antisymm (Nat.le_of_lt_succ z.2) z.1)
    have eq : q < p+(k+1) ↔ q < p+k :=
      ⟨fun lt => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) same,Nat.lt_succ_of_lt⟩
    simp only [ite_eq_right ne,overlay,eq]

theorem paint_ok (r : Safe b lo m) (mem : Memory b cs m) (span : Within lo i n)
    (clear : Clear cs i n) (small : v < 256) :
    ∃ out, fillBytes m (ptr b.sp i) v n = some out ∧ Safe b lo out ∧ Memory b cs out ∧
      Resident b lo out (some i) (.array n fun _ => v) := by
  have aux (k : Nat) (le : k ≤ n) : ∃ out, paint m (ptr b.sp i) v k = some out ∧
      Safe b lo out ∧ Memory b cs out ∧ ∀ j, j < k → out.load (ptr b.sp i+j) 1 = some v := by
    induction k with
    | zero => exact ⟨_,rfl,r,mem,fun j lt => False.elim (Nat.not_lt_zero _ lt)⟩
    | succ k ih =>
      obtain ⟨u,painted,safe,bytes,read⟩ := ih (Nat.le_of_succ_le le)
      obtain ⟨out,st,get⟩ := write_bytes (safe.stack _ _ (span.byte le) (.inl rfl)) v
      obtain ⟨s,t⟩ := preserve safe bytes (span.byte le) (clear.byte le) st
      rw [safe.geo.index span le] at st get
      refine ⟨out,by rw [paint,painted]; exact st,s,t,?_⟩
      intro j lt
      by_cases eq : j = k
      · rw [eq,get,Nat.mod_eq_of_lt small]
      have prior := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) eq
      exact (apart_load (k := 1) (p := ptr b.sp i+j) st (.inl (Nat.add_le_add_left prior _))).trans
        (read _ prior)
  obtain ⟨out,done,safe,bytes,all⟩ := aux n (Nat.le_refl _)
  refine ⟨out,?_,safe,bytes,.array span all⟩
  have perms : (List.range n).all (fun j => m.covers ByteMap.writable (ptr b.sp i+j) 1) := by
    apply List.all_eq_true.mpr
    intro j mem
    have lt := List.mem_range.mp mem
    rw [← r.geo.index span lt]
    exact (r.stack _ _ (span.byte lt) (.inl rfl)).2
  rw [fillBytes,ite_eq_left perms,overlaid done]

end Oath.X64.LLVM.Loops
