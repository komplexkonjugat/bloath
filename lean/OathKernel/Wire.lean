import OathKernel.Machine

/- Fixed stride, little endian, no trusted count. A certificate carries
   an exact copy of the complete statement, including identity rows. -/
namespace OathKernel

set_option backward.match.sparseCases false

abbrev Bytes := List UInt8
def word (l h : UInt8) : Nat := l.toNat + 256 * h.toNat
def low (x : Nat) : UInt8 := UInt8.ofNat (x % 256)
def high (x : Nat) : UInt8 := UInt8.ofNat (x / 256)

def unpack (o a b c d e f g h i j k l : UInt8) : Row :=
  ⟨o.toNat, word a b, word c d, word e f, word g h, word i j, word k l⟩

def scan : Bytes → List Row → Option (List Row)
  | [], rev => some rev.reverse
  | o :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: tail, rev =>
    scan tail (unpack o a b c d e f g h i j k l :: rev)
  | _, _ => none

def strip : Bytes → Bytes → Option Bytes
  | [], bs => some bs
  | a :: xs, b :: ys => if a = b then strip xs ys else none
  | _, [] => none

def decode : Bytes → Option (List Row)
  | a :: b :: rest => if a = 83 ∧ b = 2 then scan rest [] else none
  | _ => none

def openProof (pin : Bytes) : Bytes → Option (List Row)
  | a :: b :: l :: h :: rest =>
    if a = 80 ∧ b = 2 ∧ pin.length = 2 + 13 * word l h then
      match strip pin rest with
      | none => none
      | some qs => scan qs []
    else none
  | _ => none

def cap := 65535

def request (pin : Bytes) : Option Request := (decode pin).bind load

def run (budget : Nat) (pin cert : Bytes) : Option Nat :=
  if pin.length ≤ cert.length ∧ cert.length ≤ 6 + 13 * min budget cap then
    match request pin, openProof pin cert with
    | some s, some rows => verify s rows
    | _, _ => none
  else none

inductive Verdict where
  | refused
  | closed
  | conditional (used : Nat)
  deriving DecidableEq

def check (budget : Nat) (pin cert : Bytes) : Verdict :=
  match run budget pin cert with
  | none => .refused
  | some 0 => .closed
  | some (n+1) => .conditional (n+1)

def Row.small (r : Row) :=
  r.op < 256 ∧ r.a < 65536 ∧ r.b < 65536 ∧ r.c < 65536 ∧ r.d < 65536 ∧
    r.e < 65536 ∧ r.f < 65536

def Small (rs : List Row) := ∀ r ∈ rs, Row.small r

def pack (r : Row) : Bytes :=
  [UInt8.ofNat r.op, low r.a, high r.a, low r.b, high r.b, low r.c, high r.c,
   low r.d, high r.d, low r.e, high r.e, low r.f, high r.f]

def body (rs : List Row) : Bytes := (rs.map pack).flatten
def statement (rs : List Row) : Bytes := 83 :: 2 :: body rs
def certificate (ps qs : List Row) : Bytes :=
  80 :: 2 :: low ps.length :: high ps.length :: (statement ps ++ body qs)

theorem word_bound (x y : UInt8) : word x y < 65536 := by
  have hi : y.toNat ≤ 255 := Nat.le_of_lt_succ y.toNat_lt
  exact Nat.add_lt_add_of_lt_of_le (b := 256) x.toNat_lt (Nat.mul_le_mul_left 256 hi)

theorem low_word (x y : UInt8) : low (word x y) = x := by
  unfold low word
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.toNat_lt, UInt8.ofNat_toNat]

theorem high_word (x y : UInt8) : high (word x y) = y := by
  unfold high word
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt x.toNat_lt,
      Nat.zero_add, UInt8.ofNat_toNat]

theorem octet {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt h

theorem word_parts {n : Nat} (h : n < 65536) : word (low n) (high n) = n := by
  have hi : n / 256 < 256 := by
    apply Nat.lt_of_not_ge
    intro p
    exact Nat.not_le_of_lt h (Nat.le_trans (Nat.mul_le_mul_left 256 p) (Nat.mul_div_le n 256))
  unfold word low high
  rw [octet (Nat.mod_lt n (by decide)), octet hi, Nat.mod_add_div]

theorem repack (o a b c d e f g h i j k l : UInt8) :
    pack (unpack o a b c d e f g h i j k l) = [o,a,b,c,d,e,f,g,h,i,j,k,l] := by
  simp only [pack, unpack, low_word, high_word, UInt8.ofNat_toNat]

theorem packed_small (o a b c d e f g h i j k l : UInt8) :
    (unpack o a b c d e f g h i j k l).small :=
  ⟨o.toNat_lt, word_bound _ _, word_bound _ _, word_bound _ _, word_bound _ _,
    word_bound _ _, word_bound _ _⟩

theorem scan_sound {bs : Bytes} {rev rs : List Row} (h : scan bs rev = some rs) :
    ∃ tail, Small tail ∧ bs = body tail ∧ rs = rev.reverse ++ tail := by
  induction bs, rev using scan.induct with
  | case1 rev =>
    rw [scan.eq_1] at h
    cases h
    exact ⟨[], by simp [Small], rfl, (List.append_nil _).symm⟩
  | case2 o a b c d e f g w i j k l tail rev ih =>
    rw [scan.eq_2] at h
    obtain ⟨suf, sm, wire, all⟩ := ih h
    refine ⟨unpack o a b c d e f g w i j k l :: suf, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|p
      · exact packed_small ..
      · exact sm r p
    · rw [wire]
      simp only [body, List.map_cons, List.flatten_cons, repack]
      rfl
    · rw [all, List.reverse_cons, List.append_assoc, List.singleton_append]
  | case3 bs rev x y =>
    rw [scan.eq_3 _ _ x y] at h
    contradiction

theorem scan_complete {rs : List Row} (small : Small rs) (rev : List Row) :
    scan (body rs) rev = some (rev.reverse ++ rs) := by
  induction rs generalizing rev with
  | nil => simp [body, scan]
  | cons r rs ih =>
    obtain ⟨ho, ha, hb, hc, hd, he, hf⟩ := small r List.mem_cons_self
    have sm : Small rs := fun x hx => small x (List.mem_cons_of_mem _ hx)
    change scan (pack r ++ body rs) rev = _
    simp only [pack, List.cons_append, List.nil_append, scan.eq_2, unpack,
      octet ho, word_parts ha, word_parts hb, word_parts hc, word_parts hd,
      word_parts he, word_parts hf]
    rw [ih sm, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem strip_iff {xs ys zs : Bytes} : strip xs ys = some zs ↔ ys = xs ++ zs := by
  induction xs generalizing ys with
  | nil => simp [strip]
  | cons x xs ih =>
    cases ys with
    | nil => simp [strip]
    | cons y ys =>
      by_cases e : x = y
      · subst y; simp [strip, ih]
      · simp [strip, e, Ne.symm e]

theorem body_length (rs : List Row) : (body rs).length = 13 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (pack r ++ body rs).length = _
    rw [List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    rfl

theorem statement_length (ps : List Row) : (statement ps).length = 2 + 13 * ps.length := by
  simp only [statement, List.length_cons, body_length]
  rw [Nat.add_comm 2]

theorem certificate_length (ps qs : List Row) :
    (certificate ps qs).length = 6 + 13 * (ps.length + qs.length) := by
  change ([80,2,low ps.length,high ps.length] ++ (statement ps ++ body qs)).length = _
  rw [List.length_append, List.length_append, statement_length, body_length, Nat.mul_add,
    Nat.add_assoc, ← Nat.add_assoc]
  rfl

theorem framing {bs : Bytes} {rs : List Row} :
    decode bs = some rs ↔ Small rs ∧ bs = statement rs := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · split at h
      next eq =>
        obtain ⟨rfl, rfl⟩ := eq
        obtain ⟨suf, sm, wire, all⟩ := scan_sound h
        cases all
        exact ⟨sm, by rw [wire]; rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨sm, rfl⟩
    simpa only [statement, decode, and_self, ite_true, List.reverse_nil, List.nil_append]
      using scan_complete sm []

theorem proof_frame {bs : Bytes} {ps qs : List Row} :
    openProof (statement ps) bs = some qs ↔
      ps.length ≤ cap ∧ Small qs ∧ bs = certificate ps qs := by
  constructor
  · intro h
    unfold openProof at h
    split at h
    next a b l j rest =>
      split at h
      next eq =>
        obtain ⟨rfl, rfl, len⟩ := eq
        rw [statement_length] at len
        have size := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) (Nat.add_left_cancel len)
        split at h
        · contradiction
        next bs' hs =>
          obtain ⟨suf, sm, wire, all⟩ := scan_sound h
          cases all
          refine ⟨by rw [size]; exact Nat.le_of_lt_succ (word_bound l j), sm, ?_⟩
          rw [strip_iff.mp hs, wire, certificate, size, low_word, high_word]
          rfl
      contradiction
    contradiction
  · rintro ⟨len, sm, rfl⟩
    have bound : ps.length < 65536 := Nat.lt_succ_of_le len
    have h : strip (statement ps) (statement ps ++ body qs) = some (body qs) := strip_iff.mpr rfl
    simp only [certificate, openProof, word_parts bound, statement_length, and_self, ite_true, h]
    exact scan_complete sm []

theorem size_policy (ps qs : List Row) (b : Nat) :
    ((statement ps).length ≤ (certificate ps qs).length ∧
      (certificate ps qs).length ≤ 6 + 13 * min b cap) ↔
      ps.length + qs.length ≤ b ∧ ps.length + qs.length ≤ cap := by
  rw [statement_length, certificate_length, Nat.add_le_add_iff_left, ← Nat.le_min]
  constructor
  · exact fun h => Nat.le_of_mul_le_mul_left h.2 (by decide)
  · exact fun h => ⟨Nat.add_le_add (by decide) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),
      Nat.mul_le_mul_left _ h⟩

end OathKernel
