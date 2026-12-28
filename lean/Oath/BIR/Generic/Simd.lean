import Oath.BIR.Generic.Scalar
import Oath.BIR.Generic.Batch

/- Register SIMD in v31. The scalar evaluator supplies every arithmetic
   result. These laws account for lane correspondence, exact extents,
   mask representation, operand checks and the complete machine step. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

namespace Simd
variable {t : Simd} {s : State} {xs ys bits : List Nat}

def Words (width n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < 2^width

private theorem guarded {p : Prop} [Decidable p] (ok : guard p = some u) : p := by
  unfold guard at ok
  split at ok
  · assumption
  · contradiction

theorem read_iff :
    t.read s src = some xs ↔ s.frame.get src = some (.lanes t.format xs) ∧
      Words t.format.width t.count xs := by
  constructor
  · intro ok
    obtain ⟨v,got,h⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> try contradiction
    next f vals =>
      obtain ⟨_,shape,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,small,eq⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,len⟩ := guarded shape
      cases eq
      exact ⟨got,len,fun x mem => of_decide_eq_true (List.all_eq_true.mp (guarded small) x mem)⟩
  · rintro ⟨got,len,small⟩
    have all : xs.all (· < 2^t.format.width) := List.all_eq_true.mpr fun x mem =>
      decide_eq_true (small x mem)
    refine Option.bind_eq_some_iff.mpr ⟨_,got,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),ite_eq_left ⟨rfl,len⟩,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(),ite_eq_left all,rfl⟩

theorem readMask_iff :
    readMask n s r = some bits ↔
      (∃ v, s.frame.get (.reg r) = some v ∧ maskWords n v = some bits) ∧ Words 1 n bits := by
  constructor
  · intro ok
    obtain ⟨v,got,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bits,words,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,small,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    refine ⟨⟨v,got,words⟩,?_,fun x mem => of_decide_eq_true (List.all_eq_true.mp (guarded small) x mem)⟩
    cases v <;> try contradiction
    case owned width size get =>
      cases width with
      | zero => contradiction
      | succ w =>
        cases w <;> try contradiction
        change (if size = n then some ((List.range n).map get) else none) = some bits at words
        split at words <;> try contradiction
        cases words
        rw [List.length_map,List.length_range]
    case slice width xs =>
      cases width with
      | zero => contradiction
      | succ w =>
        cases w <;> try contradiction
        change (if xs.length = n then some xs else none) = some bits at words
        split at words <;> try contradiction
        cases words
        assumption
  · rintro ⟨⟨v,got,words⟩,_,small⟩
    have all : bits.all (· < 2) := List.all_eq_true.mpr fun x mem => decide_eq_true (small x mem)
    refine Option.bind_eq_some_iff.mpr ⟨_,got,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_,words,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(),ite_eq_left all,rfl⟩

-- Reconstructing a Boolean array through its ordinary indexed reads
-- neither permutes the lanes nor consults the out-of-bounds default.
theorem mask_roundtrip (ok : Words 1 n bits) (got : s.frame.get (.reg r) = some (mask bits)) :
    readMask n s r = some bits ∧ ∀ b ∈ bits, b = 0 ∨ b = 1 := by
  have tabulate (xs : List Nat) : (List.range xs.length).map (sliceWord xs) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
      exact congrArg (List.cons x) ih
  refine ⟨readMask_iff.mpr ⟨⟨_,got,?_⟩,ok⟩,
    fun b mem => Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (ok.2 b mem))⟩
  rw [← ok.1]
  change (if bits.length = bits.length then some ((List.range bits.length).map (sliceWord bits))
          else none) = some bits
  rw [ite_eq_left rfl,tabulate]

private theorem zip_at {α β γ : Type} {as : List α} {bs : List β} {a : α} {b : β} (f : α → β → γ)
    (left : Wire.itemAt as i = some a) (right : Wire.itemAt bs i = some b) :
    Wire.itemAt (as.zipWith f bs) i = some (f a b) := by
  induction as generalizing bs i with
  | nil => cases i <;> contradiction
  | cons x xs ih =>
    cases bs with
    | nil => cases i <;> contradiction
    | cons y ys =>
      cases i with
      | zero => cases left; cases right; rfl
      | succ i => exact ih left right

theorem binary_at (f : FP) (tag : Nat) (left : Wire.itemAt xs i = some a)
    (right : Wire.itemAt ys i = some b) :
    Wire.itemAt (xs.zipWith (f.binary tag) ys) i = some (f.binary tag a b) ∧
    (21 ≤ tag → sliceWord (xs.zipWith (f.binary tag) ys) i = (f.predicate tag a b).toNat) := by
  have atLane := zip_at (f.binary tag) left right
  exact ⟨atLane,fun cmp => by simp [sliceWord,atLane,FP.binary,cmp]⟩

theorem select_at (bit : Wire.itemAt bits i = some b) (yes : Wire.itemAt xs i = some x)
    (no : Wire.itemAt ys i = some y) :
    Wire.itemAt (select bits xs ys) i = some (if b = 1 then x else y) :=
  zip_at (fun k (p : Nat × Nat) => if k = 1 then p.1 else p.2) bit (zip_at Prod.mk yes no)

theorem binary_words (f : FP) (tag : Nat) (left : xs.length = n) (right : ys.length = n) :
    Words (if 21 ≤ tag then 1 else f.width) n (xs.zipWith (f.binary tag) ys) := by
  refine ⟨by rw [List.length_zipWith,left,right,Nat.min_self],?_⟩
  rw [← List.map_uncurry_zip_eq_zipWith]
  intro z mem
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp mem
  split
  · next cmp => exact f.comparison_lt a b cmp
  · exact f.binary_lt ..

theorem select_words (maskOk : Words 1 n bits) (yes : Words w n xs) (no : Words w n ys) :
    Words w n (select bits xs ys) := by
  unfold select
  refine ⟨by rw [List.length_zipWith,List.length_zip,maskOk.1,yes.1,no.1,Nat.min_self,Nat.min_self],?_⟩
  rw [← List.map_uncurry_zip_eq_zipWith]
  intro z mem
  obtain ⟨⟨b,x,y⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨left,right⟩ := List.of_mem_zip (List.of_mem_zip hit).2
  change (if b = 1 then x else y) < _
  split
  · exact yes.2 _ left
  · exact no.2 _ right

theorem reduce_order (f : FP) (first : a < 2^f.width) (rest : List Nat) :
    let result := rest.foldl (f.binary 16) a
    reduceAdd f (a::rest) = some result ∧ result < 2^f.width := by
  refine ⟨rfl,?_⟩
  induction rest generalizing a with
  | nil => exact first
  | cons b bs ih => exact ih (f.binary_lt 16 a b)

-- The evaluator checks the same count and tag even for hand-written
-- code. A malformed operand cannot become a shorter zip or a zero fill.
theorem move_iff :
    t.eval s (.move src take) = some v ↔ t.valid (.move src take) ∧
      ∃ xs, s.frame.get src = some (.lanes t.format xs) ∧ Words t.format.width t.count xs ∧
        v = .lanes t.format xs := by
  simp [eval,guard,Option.bind_eq_some_iff,read_iff,and_assoc,eq_comm (a := v)]

theorem splat_iff :
    t.eval s (.splat x) = some v ↔ t.valid (.splat x) ∧
      ∃ a, operand s t.format.width x = some a ∧ v = .lanes t.format (List.replicate t.count a) := by
  simp [eval,guard,Option.bind_eq_some_iff,eq_comm (a := v)]

theorem binary_iff :
    t.eval s (.binary tag x y) = some v ↔ t.valid (.binary tag x y) ∧
      ∃ xs ys, t.read s (.reg x) = some xs ∧ t.read s (.reg y) = some ys ∧
        let zs := xs.zipWith (t.format.binary tag) ys
        v = if 21 ≤ tag then mask zs else .lanes t.format zs := by
  simp [eval,guard,Option.bind_eq_some_iff,eq_comm (a := v)]

theorem select_iff :
    t.eval s (.select m x y) = some v ↔ t.valid (.select m x y) ∧
      ∃ bits xs ys, readMask t.count s m = some bits ∧
        t.read s (.reg x) = some xs ∧ t.read s (.reg y) = some ys ∧
        v = .lanes t.format (select bits xs ys) := by
  simp [eval,guard,Option.bind_eq_some_iff,eq_comm (a := v)]

theorem reduce_iff :
    t.eval s (.reduceAdd x) = some v ↔ t.valid (.reduceAdd x) ∧
      ∃ a rest, t.read s (.reg x) = some (a::rest) ∧ v = .word (rest.foldl (t.format.binary 16) a) := by
  simp [eval,guard,Option.bind_eq_some_iff]
  intro _
  constructor
  · rintro ⟨_|⟨a,rest⟩,got,b,h,rfl⟩
    · contradiction
    · cases h; exact ⟨a,rest,got,rfl⟩
  · rintro ⟨a,rest,got,rfl⟩
    exact ⟨_,got,_,rfl,rfl⟩

def VectorOf (t : Simd) (v : Datum) :=
  ∃ xs, v = .lanes t.format xs ∧ Words t.format.width t.count xs

def Result (t : Simd) (v : Datum) : Op → Prop
  | .binary tag .. => if 21 ≤ tag then ∃ bits, v = mask bits ∧ Words 1 t.count bits else t.VectorOf v
  | .reduceAdd _ => ∃ a, v = .word a ∧ a < 2^t.format.width
  | _ => t.VectorOf v

theorem eval_typed (ok : t.eval s op = some v) :
    (0 < t.count ∧ t.count ≤ 64) ∧ t.Result v op := by
  have valid : t.valid op = true := by
    cases h : t.valid op
    · simp [eval,h,guard,Option.bind_eq_some_iff] at ok
    · rfl
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1,?_⟩
  cases op with
  | move =>
    obtain ⟨_,xs,_,words,rfl⟩ := move_iff.mp ok
    exact ⟨xs,rfl,words⟩
  | splat =>
    obtain ⟨_,a,got,rfl⟩ := splat_iff.mp ok
    refine ⟨_,rfl,List.length_replicate,fun z mem => ?_⟩
    rw [(List.mem_replicate.mp mem).2]
    exact (operand_iff.mp got).2
  | binary tag x y =>
    obtain ⟨_,xs,ys,left,right,rfl⟩ := binary_iff.mp ok
    have words := binary_words t.format tag (read_iff.mp left).2.1 (read_iff.mp right).2.1
    by_cases cmp : 21 ≤ tag <;> simp only [Result,cmp,ite_true,ite_false] at words ⊢
    all_goals exact ⟨_,rfl,words⟩
  | select =>
    obtain ⟨_,bits,xs,ys,maskOk,left,right,rfl⟩ := select_iff.mp ok
    exact ⟨_,rfl,select_words (readMask_iff.mp maskOk).2 (read_iff.mp left).2 (read_iff.mp right).2⟩
  | reduceAdd =>
    obtain ⟨_,a,rest,got,rfl⟩ := reduce_iff.mp ok
    have first := (read_iff.mp got).2.2 a (.head _)
    exact ⟨_,rfl,(reduce_order t.format first rest).2⟩

-- A consumed source is the only possible change outside the destination.
-- The packet fixes memory, mode, history and the complete suspended stack.
theorem step (hit : fetch p (point s) = some i) (act : i.action = .simd dst t op bytes)
    (ok : t.eval s op = some v) (w : World) :
    let next := s.write dst v op.kill
    (∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run next,w)) ∧ t.Result v op ∧
      next.frame.get dst = some v ∧ next.id = s.id ∧ next.saved = s.saved ∧
      next.frame.block = s.frame.block ∧ next.frame.pc = s.frame.pc+1 ∧
      ∀ y, y ≠ dst → next.frame.get y = if some y = op.kill then none else s.frame.get y := by
  intro next
  have tick : execute p w.mode s w.memory i = .tick (.run next) w.memory := by
    simp only [execute,act,ok,next]
  exact ⟨fun _ => tick_iff hit w tick,(eval_typed ok).2,by simp [next,Stack.write,Frame.write],
    rfl,rfl,rfl,rfl,fun _ ne => by simp only [next,Stack.write,Frame.write,ite_eq_right ne]⟩

theorem refused (hit : fetch p (point s) = some i) (act : i.action = .simd dst t op bytes)
    (bad : t.eval s op = none) (w : World) :
    dispatch p (.run s,w) = Packets.Op.request bytes := by
  simp only [dispatch,hit,execute,act,bad]
  rfl

theorem refuses_next (seen : Reachable p entry (.run s,w)) (hit : fetch p (point s) = some i)
    (act : i.action = .simd dst t op bytes) (bad : t.eval s op = none)
    (mem : r ∈ rs) (next : point (advance s) = r.site) : ¬ Batch.Authorized p rs entry :=
  Batch.request_refuses_next seen (refused hit act bad w) mem next

end Simd

namespace V31

theorem FloatOp.sound (ok : FloatOp.decode dst w n op = some (a,spans)) :
    ∃ f : FP, w = f.width ∧ (0 < n ∧ n ≤ 64) ∧ (Simd.mk f n).valid op ∧
      a = .simd dst ⟨f,n⟩ op [] ∧ spans = [] := by
  simp [FloatOp.decode,plainOp,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨f,format,valid,rfl,rfl⟩ := ok
  exact ⟨f,FP.ofWidth_iff.mp format,of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1,valid,rfl,rfl⟩

-- The ownership checks for Copy, StorePlace, LoadPlace and TakeSlot
-- share this projection. An integer vector has no such transport.
theorem simd_transport (dst src : Loc) (take : Bool) (f : FP) (n : Nat) (k : Integer) :
    transport (some (.floatLanes f.width n)) dst src take =
      (if 0 < n ∧ n ≤ 64 then plainOp (.simd dst ⟨f,n⟩ (.move src take) []) else none) ∧
    transport (some (.lanes k n)) dst src take = none := by
  have width : FP.ofWidth f.width = some f := FP.ofWidth_iff.mpr rfl
  refine ⟨?_,rfl⟩
  change FloatOp.decode dst f.width n _ = _
  have valid : (Simd.mk f n).valid (.move src take) = decide (0 < n ∧ n ≤ 64) :=
    Bool.and_true _
  by_cases count : 0 < n ∧ n ≤ 64 <;> simp [FloatOp.decode,width,guard,valid,count] <;> rfl

-- The projection premise reduces by definition on the four register
-- encodings. The parsed row attaches the real bytes, even on failure.
theorem Lanes.adequate (projection : project l none raw = Lanes.decode l d ty op)
    (hit : fetch p (point s) = some i) (parsed : rowAction l none raw bytes = some (i.action,i.fields))
    (w : World) :
    i.fields = [] ∧
      ((Lanes.decode l d ty op = none ∧ dispatch p (.run s,w) = Packets.Op.request bytes) ∨
       ∃ t : Simd, nth l.types ty = some (.floatLanes t.format.width t.count) ∧
         Lanes.typed l d ty t.format.width t.count op ∧ t.valid op ∧
         i.action = .simd (.reg d) t op bytes ∧
         (t.eval s op = none → dispatch p (.run s,w) = Packets.Op.request bytes) ∧
         ∀ v, t.eval s op = some v → t.Result v op ∧
           ∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run (s.write (.reg d) v),w)) := by
  cases ok : Lanes.decode l d ty op with
  | none =>
    obtain ⟨effect,empty⟩ := unmodeled_row (projection.trans ok) parsed
    exact ⟨empty,.inl ⟨rfl,by simp only [dispatch,hit,execute,effect]; rfl⟩⟩
  | some pair =>
    obtain ⟨a,spans⟩ := pair
    have projected := projection.trans ok
    obtain ⟨k,kind,h⟩ := Option.bind_eq_some_iff.mp ok
    cases k <;> try contradiction
    next width n =>
      obtain ⟨_,typed,decoded⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f,rfl,_,valid,rfl,rfl⟩ := FloatOp.sound decoded
      have shape := Simd.guarded typed
      have keep : op.kill = none := by cases op <;> first | rfl | contradiction
      obtain ⟨_,_,row⟩ := Option.bind_eq_some_iff.mp parsed
      rw [projected] at row
      dsimp only [Option.isNone_none] at row
      rw [ite_eq_left (Bool.or_true _)] at row
      have row := Prod.mk.inj (Option.some.inj row)
      have act := row.1.symm
      refine ⟨row.2.symm,.inr ⟨⟨f,n⟩,kind,shape,valid,act,fun bad => Simd.refused hit act bad w,?_⟩⟩
      intro v value
      have run := Simd.step hit act value w
      exact ⟨run.2.1,by simpa only [keep] using run.1⟩

end V31
end Oath.BIR.Generic
