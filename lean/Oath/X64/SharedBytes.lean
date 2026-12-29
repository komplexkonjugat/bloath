import Oath.X64.SharedObject

namespace Oath.X64.Structural.DSO
set_option backward.match.sparseCases false

theorem pad_length (h : xs.length ≤ n) : (pad n xs b).length = n := by
  rw [pad,List.length_append,List.length_replicate,Nat.add_sub_of_le h]

theorem fixed_sizes :
    metadata.length = 4096 ∧ stubs.length = 4096 ∧ wrapper.length = 32 ∧ lastCode.length = 15 := by
  decide +kernel

theorem capacity (hc : code.length ≤ bodySize) (hp : pool.length ≤ poolSize) :
    (serialize code pool).size = 0x6000 := by
  simp only [serialize,List.size_toArray,List.length_append,fixed_sizes.1,fixed_sizes.2.1,
    pad_length hc,pad_length hp]
  rfl

private theorem get (xs : Octets) (x : UInt8) (ys : Octets) :
    (xs ++ x :: ys).toArray[xs.length]? = some x := by
  have lt : xs.length < (xs ++ x :: ys).toArray.size := by
    rw [List.size_toArray,List.length_append]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  rw [Array.getElem?_eq_getElem lt]
  change some (xs ++ x :: ys)[xs.length] = some x
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact ih (by rw [List.size_toArray,List.length_append]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _))

private theorem copy (a acc : Bytes) (xs ys zs : Octets)
    (eq : a.toList = xs ++ ys ++ zs) :
    (Array.extract.loop a ys.length xs.length acc).toList = acc.toList ++ ys := by
  induction ys generalizing xs acc with
  | nil => rw [List.length_nil,Array.extract.loop,List.append_nil]; split <;> rfl
  | cons y ys ih =>
    have h : a = (xs ++ y :: (ys ++ zs)).toArray := Array.toList_inj.mp (by
      rw [eq,List.append_assoc,List.cons_append,List.toList_toArray])
    have lt : xs.length < a.size := by
      rw [h,List.size_toArray,List.length_append]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have byte : a[xs.length] = y := by
      apply Option.some.inj
      rw [← Array.getElem?_eq_getElem lt,h,get]
    rw [List.length_cons,Array.extract.loop,dite_eq_left lt]
    change (Array.extract.loop a ys.length (xs.length+1) (acc.push a[xs.length])).toList = _
    rw [byte]
    have tail := ih (acc.push y) (xs ++ [y]) (by simp only [eq,List.append_assoc,List.cons_append,List.nil_append])
    rw [List.length_append,Array.toList_push,List.append_assoc] at tail
    exact tail

theorem extract (a : Bytes) (xs ys zs : Octets)
    (eq : a.toList = xs ++ ys ++ zs) :
    (a.extract xs.length (xs.length+ys.length)).toList = ys := by
  have fits : xs.length+ys.length ≤ a.size := by
    change _ ≤ a.toList.length
    rw [eq,List.length_append,List.length_append]
    exact Nat.le_add_right ..
  unfold Array.extract
  rw [Nat.min_eq_left fits,show (xs.length+ys.length).sub xs.length = ys.length from
    Nat.add_sub_cancel_left ..,copy _ _ xs ys zs eq]
  rfl

-- A sequential presentation of the random-access reader. This permits
-- reducing the fixed metadata while leaving both payloads symbolic.
theorem slice_list (a : Bytes) (i n : Nat) :
    a.slice i n =
      if fits a.size i n then some (((a.toList.drop i).take n).toArray) else none := by
  unfold Bytes.slice
  split
  · next valid =>
    have le : i+n ≤ a.toList.length := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
    have hi : i ≤ a.toList.length := Nat.le_trans (Nat.le_add_right ..) le
    have hn : n ≤ (a.toList.drop i).length := by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' le
    have first : (a.toList.take i).length = i := by rw [List.length_take,Nat.min_eq_left hi]
    have len : ((a.toList.drop i).take n).length = n := by rw [List.length_take,Nat.min_eq_left hn]
    have eq := extract a (a.toList.take i) ((a.toList.drop i).take n) ((a.toList.drop i).drop n)
      (by rw [List.append_assoc,List.take_append_drop,List.take_append_drop])
    rw [first,len] at eq
    exact congrArg some (Array.toList_inj.mp eq)
  · rfl

def scan (i : Nat) : Nat → Octets → Option Nat
  | 0,_ | _,[] => none
  | n+1,x::xs => if x = 0 then some i else scan (i+1) n xs

theorem indexed (a : Bytes) (i : Nat) :
    a[i]? = (a.toList.drop i).head? := by
  cases h : a.toList.drop i with
  | nil =>
    have len := List.length_drop (i := i) (l := a.toList)
    rw [h] at len
    exact Array.getElem?_eq_none (Nat.le_of_sub_eq_zero len.symm)
  | cons x xs =>
    have eq := List.take_append_drop i a.toList
    rw [h] at eq
    have le : i ≤ a.toList.length := by
      exact Nat.le_of_lt (by
        have pos := List.length_drop (i := i) (l := a.toList)
        rw [h] at pos
        exact Nat.lt_of_not_ge (fun bad => Nat.succ_ne_zero _ (pos.trans (Nat.sub_eq_zero_of_le bad))))
    have fact := get (a.toList.take i) x xs
    rw [List.length_take,Nat.min_eq_left le,eq] at fact
    exact fact

theorem scanning (a : Bytes) (i n : Nat) :
    a.terminator i n = scan i n (a.toList.drop i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Bytes.terminator,indexed,ih,← List.drop_drop]
    cases a.toList.drop i with
    | nil => rfl
    | cons x xs => rfl

-- Skip whole records before reducing individual reads. The suffix is
-- left open, including when a string crosses a record boundary.
def seek (tail : Octets) (i : Nat) : List Nat → List Octets → Octets
  | n::ns,x::xs => if n ≤ i then seek tail (i-n) ns xs
      else x.drop i ++ (xs.flatten ++ tail)
  | _,_ => tail.drop i

theorem seek_eq (tail : Octets) (i : Nat) (bs : List Octets) :
    (bs.flatten ++ tail).drop i = seek tail i (bs.map List.length) bs := by
  induction bs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,List.append_assoc,List.map_cons,seek]
    split
    · next le =>
      rw [← ih,← List.drop_left (l₁ := x) (l₂ := xs.flatten ++ tail),List.drop_drop,
        Nat.add_sub_of_le le,List.drop_left]
    · next lt =>
      have len := Nat.le_of_lt (Nat.lt_of_not_ge lt)
      generalize xs.flatten ++ tail = ys
      clear ih lt
      induction i generalizing x with
      | zero => rfl
      | succ i ih =>
        cases x with
        | nil => contradiction
        | cons a x => exact ih x (Nat.le_of_succ_le_succ len)

def sizes := [64,56,56,56,56,56,56,56,56,24,24,24,24,24,24,24,8,
  112,48,176,128,64,64,64,64,64,64,64,64,64,64,64,256,176,1808]

theorem cursor (code pool : Octets) (i : Nat) :
    (serialize code pool).toList.drop i =
      seek (stubs ++ (pad bodySize code 0xcc ++ pad poolSize pool)) i sizes blocks := by
  simp only [serialize,List.toList_toArray,metadata,List.append_assoc,seek_eq]
  rw [show blocks.map List.length = sizes by decide +kernel]

theorem spans (hc : code.length ≤ bodySize) (hp : pool.length ≤ poolSize) :
    let a := serialize code pool
    (a.extract 0x1000 0x5000).toList = stubs ++ pad bodySize code 0xcc ∧
    (a.extract 0x5000 0x6000).toList = pad poolSize pool ∧
    (a.extract 0x2000 (0x2000+code.length)).toList = code ∧
    (a.extract 0x5000 (0x5000+pool.length)).toList = pool := by
  let pre := metadata ++ stubs
  let body := pad bodySize code 0xcc
  let data := pad poolSize pool
  let a := serialize code pool
  have a1 := extract a metadata (stubs ++ body) data (by rw [← List.append_assoc]; rfl)
  have a2 := extract a (pre ++ body) data [] (by rw [List.append_nil]; rfl)
  have a3 := extract a pre code (List.replicate (bodySize-code.length) 0xcc ++ data)
    (by simp only [a,serialize,pad,List.toList_toArray,pre,data,List.append_assoc])
  have a4 := extract a (pre ++ body) pool (List.replicate (poolSize-pool.length) 0)
    (by rw [List.append_assoc]; rfl)
  have x : pre.length = 0x2000 := by rw [List.length_append,fixed_sizes.1,fixed_sizes.2.1]
  have y : body.length = bodySize := pad_length hc
  have z : data.length = poolSize := pad_length hp
  rw [fixed_sizes.1,List.length_append,fixed_sizes.2.1,y] at a1
  rw [List.length_append,x,y,z] at a2
  rw [x] at a3
  rw [List.length_append,x,y] at a4
  exact ⟨a1,a2,a3,a4⟩

theorem entries (hc : code.length ≤ bodySize) (hp : pool.length ≤ poolSize) :
    (serialize code pool).slice 0x1fe0 32 = some wrapper.toArray ∧
    (serialize code pool).slice 0x10a0 15 = some lastCode.toArray := by
  let a := serialize code pool
  let endBytes := pad bodySize code 0xcc ++ pad poolSize pool
  let s := metadata ++ services
  let t := s ++ pad (entryPC-lastPC) lastCode 0xcc
  have f := extract a t wrapper endBytes (by
    simp only [a,serialize,stubs,t,s,endBytes,List.toList_toArray,List.append_assoc])
  have g := extract a s lastCode
    (List.replicate (entryPC-lastPC-lastCode.length) 0xcc ++ wrapper ++ endBytes) (by
      simp only [a,serialize,stubs,s,endBytes,pad,List.toList_toArray,List.append_assoc])
  have len : s.length = 0x10a0 := by
    rw [List.length_append,fixed_sizes.1,show services.length = 160 by decide +kernel]
  have len' : t.length = 0x1fe0 := by
    rw [List.length_append,len,pad_length (by decide +kernel : lastCode.length ≤ entryPC-lastPC)]
    rfl
  rw [len',fixed_sizes.2.2.1] at f
  rw [len,fixed_sizes.2.2.2] at g
  rw [Bytes.slice,Bytes.slice,capacity hc hp]
  exact ⟨congrArg some (Array.toList_inj.mp f),congrArg some (Array.toList_inj.mp g)⟩

end Oath.X64.Structural.DSO
