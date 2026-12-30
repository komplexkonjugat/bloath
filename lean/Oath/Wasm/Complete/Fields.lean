import Oath.Wasm.Wrappers.Sound
import Oath.Wasm.Float.Sound

/- A field consumes its own bytes with an arbitrary suffix. In particular
   the continuation bytes of a LEB cannot consume the next instruction. -/
namespace Oath.Wasm.Structural.Complete
set_option backward.match.sparseCases false

def Octets (xs : Bytes) := xs.all (· < 256) = true

structure Writes (read : Read α) (xs : Bytes) (a : α) : Prop where
  bytes : Octets xs
  get : ∀ tail, read (xs ++ tail) = some (a,tail)

variable {α β : Type} {a : α} {b : β} {xs ys : Bytes} {r : Read α} {k : α → Read β}
  {i n : Nat} {z : Int}

theorem Octets.append (x : Octets xs) (y : Octets ys) : Octets (xs ++ ys) := by
  rw [Octets,List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨x,y⟩

theorem Writes.bind (x : Writes r xs a) (y : Writes (k a) ys b) :
    Writes (r >>= k) (xs ++ ys) b := by
  refine ⟨x.bytes.append y.bytes,?_⟩
  intro tail
  rw [List.append_assoc]
  change (r _).bind (fun p => k p.1 p.2) = _
  rw [x.get]; exact y.get _

theorem Writes.done (x : Writes r xs a) : r xs = some (a,[]) := by
  have h := x.get []
  rw [List.append_nil] at h; exact h

theorem Writes.byte (h : i < 256) : Writes Wasm.byte [i] i := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,rfl⟩,fun tail => ?_⟩
  rw [List.singleton_append,Wasm.byte,ite_eq_left h]

theorem Writes.fixed (h : Octets xs) : Writes (Wasm.fixed xs.length) xs xs := by
  refine ⟨h,fun tail => ?_⟩
  unfold Octets at h
  simp [Wasm.fixed,h]

theorem Writes.frame (h : Octets xs) (e : r xs = some (a,[])) :
    Writes (Wasm.frame xs.length r) xs a := by
  refine ⟨h,fun tail => ?_⟩
  unfold Wasm.frame
  rw [(Writes.fixed h).get,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [e]; rfl

theorem uleb_field (h : n < 128^(i+1)) : Writes (unsigned (i+1)) (uleb (i+1) n) n := by
  induction i generalizing n with
  | zero =>
    have lt : n < 128 := h
    have one := Writes.byte (Nat.lt_trans lt (by decide))
    rw [uleb,ite_eq_left lt]
    refine ⟨one.bytes,fun tail => ?_⟩
    rw [unsigned]
    simp only [bind,StateT.bind,one.get,Option.bind,ite_eq_left lt]; rfl
  | succ i ih =>
    rw [uleb]
    split
    · next lt =>
      have one := Writes.byte (Nat.lt_trans lt (by decide))
      refine ⟨one.bytes,fun tail => ?_⟩
      rw [unsigned]
      simp only [bind,StateT.bind,one.get,Option.bind,ite_eq_left lt]; rfl
    · next ge =>
      have sub := ih (n := n/128) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        rw [← Nat.pow_succ]; exact h))
      have one := Writes.byte (i := 128+n%128) (Nat.add_lt_add_left (Nat.mod_lt n (by decide)) 128)
      refine ⟨one.bytes.append sub.bytes,fun tail => ?_⟩
      change unsigned (i+1+1) ([128+n%128] ++ (uleb (i+1) (n/128) ++ tail)) = _
      rw [unsigned]
      simp only [bind,StateT.bind,one.get,Option.bind,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right 128 _)),
        sub.get,Nat.add_sub_cancel_left,Nat.mod_add_div]; rfl

theorem write32 (h : n < 2^32) : Writes u32 (uleb 5 n) n := by
  have x := uleb_field (i := 4) (Nat.lt_trans h (by decide))
  exact ⟨x.bytes,fun t => Option.filter_eq_some_iff.mpr ⟨x.get t,decide_eq_true h⟩⟩

theorem last_signed (lo : -64 ≤ z) (hi : z < 64) :
    Writes (signed (i+1)) [(z%128).toNat] z := by
  have pos := Int.emod_nonneg z (by decide : (128:Int) ≠ 0)
  have lt := (Int.toNat_lt (n := 128) pos).mpr (Int.emod_lt_of_pos _ (by decide))
  have one := Writes.byte (Nat.lt_trans lt (by decide))
  refine ⟨one.bytes,fun tail => ?_⟩
  rw [signed]
  simp only [bind,StateT.bind,one.get,Option.bind,ite_eq_left lt,Int.toNat_of_nonneg pos]
  by_cases neg : z < 0
  · have low : (64:Int) ≤ z+128 := Int.add_le_add_right lo 128
    have high : z+128 < (128:Int) := Int.add_lt_add_right neg 128
    have eq : z%128 = z+128 := by
      exact ((Int.ediv_emod_unique (q := -1) (by decide : (0:Int) < 128)).mpr
        ⟨by rw [Int.add_assoc]; exact Int.add_zero _,Int.le_trans (by decide) low,high⟩).2
    rw [ite_eq_right (fun h => Int.not_lt.mpr low (eq ▸ (Int.toNat_lt pos).mp h)),eq,Int.add_sub_cancel]
    rfl
  · have eq := Int.emod_eq_of_lt (Int.le_of_not_gt neg) (Int.lt_trans hi (by decide : (64:Int) < 128))
    rw [ite_eq_left ((Int.toNat_lt (n := 64) pos).mpr (by rw [eq]; exact hi)),eq]; rfl

theorem sleb_field (lo : -(64*128^i) ≤ z) (hi : z < 64*128^i) :
    Writes (signed (i+1)) (sleb (i+1) z) z := by
  induction i generalizing z with
  | zero =>
    have ok : (decide (-64 ≤ z) && decide (z < 64)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,decide_eq_true hi⟩
    rw [sleb,ite_eq_left ok]; exact last_signed lo hi
  | succ i ih =>
    rw [sleb]
    split
    · next ok =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact last_signed (of_decide_eq_true a) (of_decide_eq_true b)
    · rw [Int.pow_succ,← Int.mul_assoc] at lo hi
      have sub := ih ((Int.le_ediv_iff_mul_le (by decide : (0:Int) < 128)).mpr
        (by rw [Int.neg_mul]; exact lo)) ((Int.ediv_lt_iff_lt_mul (by decide)).mpr hi)
      have pos := Int.emod_nonneg z (by decide : (128:Int) ≠ 0)
      have lt := (Int.toNat_lt (n := 128) pos).mpr (Int.emod_lt_of_pos _ (by decide))
      have one := Writes.byte (i := 128+(z%128).toNat) (Nat.add_lt_add_left lt 128)
      refine ⟨one.bytes.append sub.bytes,fun tail => ?_⟩
      change signed (i+1+1) ([128+(z%128).toNat] ++ (sleb (i+1) (z/128) ++ tail)) = _
      rw [signed]
      have high := Nat.le_add_right 128 (z%128).toNat
      simp only [bind,StateT.bind,one.get,Option.bind,
        ite_eq_right (Nat.not_lt_of_ge high),
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 64 ≤ 128) high)),
        sub.get,Int.natCast_add,Int.toNat_of_nonneg pos]
      change some ((128+(z%128)-128+128*(z/128) : Int),tail) = _
      rw [Int.add_comm 128 (z%128),Int.add_sub_cancel,Int.emod_add_mul_ediv]

def Signed (w : Nat) (x : Int) := -(2^(w-1) : Int) ≤ x ∧ x < 2^(w-1)
instance (w : Nat) (x : Int) : Decidable (Signed w x) := by unfold Signed; infer_instance

theorem writeI32 (h : Signed 32 z) : Writes Wasm.i32 (sleb 5 z) z := by
  have x := sleb_field (i := 4) (Int.le_trans (by decide) h.1) (Int.lt_trans h.2 (by decide))
  exact ⟨x.bytes,fun t => Option.filter_eq_some_iff.mpr ⟨x.get t,decide_eq_true h⟩⟩

theorem writeI64 (h : Signed 64 z) : Writes Wasm.i64 (sleb 10 z) z := by
  have x := sleb_field (i := 9) (Int.le_trans (by decide) h.1) (Int.lt_trans h.2 (by decide))
  exact ⟨x.bytes,fun t => Option.filter_eq_some_iff.mpr ⟨x.get t,decide_eq_true h⟩⟩

theorem many_fields {vs : List α} {write : α → Bytes}
    (h : ∀ v ∈ vs, Writes r (write v) v) (acc : List α) :
    Writes (many r vs.length acc) (vs.flatMap write) (acc.reverse ++ vs) := by
  induction vs generalizing acc with
  | nil => rw [List.append_nil]; exact ⟨rfl,fun _ => rfl⟩
  | cons v vs ih =>
    have tail := ih (fun x hx => h _ (.tail _ hx)) (v::acc)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
    rw [List.length_cons,many,List.flatMap_cons]
    exact Writes.bind (k := fun x => many r vs.length (x::acc)) (h _ (.head _)) tail

theorem vector_fields {vs : List α} {write : α → Bytes}
    (bound : vs.length < 2^32) (h : ∀ v ∈ vs, Writes r (write v) v) :
    Writes (vec r) (vecBytes write vs) vs :=
  Writes.bind (k := fun i => many r i []) (write32 bound) (many_fields h [])

theorem val_field (v : Val) : Writes valueType [valByte v] v := by
  cases v <;> exact ⟨rfl,fun _ => rfl⟩

theorem type_fields {vs : List Val} (bound : vs.length < 2^32) :
    Writes (vec valueType) (lengthen (vs.map valByte)) vs := by
  have h := vector_fields (write := fun v => [valByte v]) bound (fun v _ => val_field v)
  have eq (vs : List Val) : vs.flatMap (fun v => [valByte v]) = vs.map valByte := by
    induction vs with
    | nil => rfl
    | cons v vs ih => rw [List.flatMap_cons,ih]; rfl
  simpa only [vecBytes,eq,lengthen,List.length_map] using h

theorem name_field (bound : xs.length < 2^32) (bytes : Octets xs) (valid : utf8 xs) :
    Writes name (lengthen xs) xs := by
  have h : Writes blob (lengthen xs) xs := Writes.bind (k := fixed) (write32 bound) (.fixed bytes)
  refine ⟨h.bytes,fun tail => ?_⟩
  simp only [name,bind,StateT.bind,h.get,Option.bind,valid,guard,ite_true]; rfl

end Oath.Wasm.Structural.Complete
