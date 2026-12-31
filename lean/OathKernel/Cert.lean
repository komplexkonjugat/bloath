import OathKernel.CertDigest
import OathKernel.JobAdapter
import OathKernel.Codec
import OathKernel.Position

/- OKC1 (Oath Kernel Certificate v1). The input to replay is a consumer job and a byte string.
   The proof never supplies a permission predicate. A residual is still
   an obligation, including when a consumer has permitted its site. -/
namespace OathKernel.Cert
open GraphCheck JobAdapter

set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000

abbrev Book := List Leaf

structure Certificate where
  descriptor : Bytes
  pinDigest : Bytes
  mask : Nat
  compact : Codec.Streams

structure Report where
  mask : Nat
  residual : List Leaf
  deriving DecidableEq

def le (width n : Nat) : Bytes :=
  (List.range width).map (fun i => UInt8.ofNat (n / 256^i))

def uint (bs : Bytes) (start width : Nat) : Nat :=
  ((bs.drop start).take width).foldr (fun b n => b.toNat + 256*n) 0

def blob (bs : Bytes) := le 8 bs.length ++ bs

def target : JobTarget → Bytes
  | .sourceFragment => 0 :: blob []
  | .bir33 p => 1 :: blob p
  | .wasm p => 2 :: blob p
  | .x64 p => 3 :: blob p

def edit (a : EditSite) := [a.fn,a.block,a.instruction]
def site (l : Leaf) := [l.frame,l.slot,l.subject,l.statementRef]

def descriptor (s : Subject) (book : Book) : Bytes :=
  target s.target ++ blob s.entry ++ le 8 s.linked.length ++ s.linked.flatMap blob ++
  blob s.original ++ le 8 s.edits.length ++ s.edits.flatMap (fun a => (edit a).flatMap (le 8)) ++
  blob s.candidate ++ blob s.released ++ blob s.domain ++ blob s.observation ++
  blob s.externalPolicy ++ le 8 book.length ++ book.flatMap (fun l => (site l).flatMap (le 8))

-- A Blood edit coordinate or leaf component is already a u64.
def valid (s : Subject) (book : Book) : Prop :=
  book.length ≤ 64 ∧ book.Nodup ∧
  s.edits.all (fun a => (edit a).all (fun n => decide (n < 2^64))) = true ∧
  book.all (fun l => (site l).all (fun n => decide (n < 2^64))) = true ∧
  (descriptor s book).length ≤ byteCap

instance (s : Subject) (book : Book) : Decidable (valid s book) := by
  unfold valid
  infer_instance

def permit (book : Book) (l : Leaf) := decide (l ∈ book)

def grantMask (book leaves : Book) :=
  bits 64 (fun i => (position book i).any (permit leaves))

def report (book : Book) (e : Evidence) : Report :=
  ⟨grantMask book e.residual,e.residual⟩

theorem mask_at {book leaves : Book} {l : Leaf} {i : Nat}
    (cap : book.length ≤ 64) (key : position book i = some l) :
    hit (grantMask book leaves) i = true ↔ l ∈ leaves := by
  have lt := Nat.lt_of_lt_of_le (position_lt key) cap
  rw [grantMask,hit_bits,key,decide_eq_true lt]
  exact decide_eq_true_iff

theorem mask_width (book leaves : Book) : grantMask book leaves < 2^64 := bits_lt ..

-- Same offsets as the Blood reader. Re-encoding validates the complete
-- header, both lengths, the subject digest and the final checksum at once.
def wire (c : Certificate) : Bytes :=
  let head := [79,75,67,49,1] ++ le 4 c.descriptor.length ++ le 4 c.compact.1.length ++
    le 8 c.mask ++ c.pinDigest ++ digest c.descriptor
  let data := head ++ c.descriptor ++ c.compact.1 ++ c.compact.2
  data ++ digest data

def decode_cert (raw : Bytes) : Option Certificate :=
  if raw.length ≤ 117 ∨ 117 + 2*byteCap < raw.length then none else
  let d := uint raw 5 4
  let n := uint raw 9 4
  let start := 85+d
  let stop := raw.length-32
  if byteCap < d ∨ n = 0 ∨ stop ≤ start+n ∨ byteCap < stop-start then none else
  let compact := ((raw.drop start).take n,(raw.drop (start+n)).take (stop-start-n))
  let c : Certificate :=
    ⟨(raw.drop 85).take d,(raw.drop 21).take 32,uint raw 13 8,compact⟩
  if compact.1.head? = some (Codec.tag .D) ∧ raw = wire c then some c else none

theorem decode_exact {raw : Bytes} {c : Certificate} (h : decode_cert raw = some c) :
    raw = wire c ∧ c.compact.1.head? = some (Codec.tag .D) := by
  unfold decode_cert at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  split at h
  next ok => cases h; exact ⟨ok.2,ok.1⟩
  contradiction

def encode_cert (b : ByteJob) (actual : Subject) (budget : Nat) (proof : Bytes)
    (book : Book) : Option Bytes := do
  if ¬valid actual book then none else
    let e ← checkJob b actual budget b.consumerPin proof (permit book)
    let packed ← Codec.pack .D budget (b.consumerPin,proof)
    some (wire ⟨descriptor actual book,digest b.consumerPin,(report book e).mask,packed⟩)

def check_cert (b : ByteJob) (actual : Subject) (budget : Nat) (c : Certificate)
    (book : Book) : Option Report := do
  if actual = b.expected ∧ b.consumerPin.length ≤ byteCap ∧ valid actual book ∧
     c.compact.1.head? = some (Codec.tag .D) ∧ c.descriptor = descriptor actual book ∧
     c.pinDigest = digest b.consumerPin then
    let x ← Codec.expand .D budget c.compact
    let e ← checkJob b actual budget x.1 x.2 (permit book)
    let r := report book e
    if r.mask = c.mask then some r else none
  else none

def check_cert_standalone (b : ByteJob) (actual : Subject) (budget : Nat) (raw : Bytes)
    (book : Book) : Option Report := do
  let c ← decode_cert raw
  check_cert b actual budget c book

-- Executable byte-level model of the Blood adapter. Its implementation
-- is compared with Blood on the same input bytes in the kernel certification gates.
def BloodAccepts (b : ByteJob) (actual : Subject) (budget : Nat) (raw : Bytes)
    (book : Book) (r : Report) :=
  check_cert_standalone b actual budget raw book = some r

-- Independently stated using the fixed-width graph semantics. The
-- consumer's original pin is the input here, without any digest lookup.
structure LeanAccepts (j : Job S) (actual : Subject) (budget : Nat) (raw : Bytes)
    (book : Book) (r : Report) (proof : Bytes) (e : Evidence) : Prop where
  checked : checkGraph budget j.consumerPin proof = some e
  bound : Job.ExactBinding j actual j.consumerPin e
  inputs : e.inputs = (j.consumerPin,proof)
  canonical : ∃ packed, Codec.pack .D budget (j.consumerPin,proof) = some packed ∧
    raw = wire ⟨descriptor j.expected book,digest j.consumerPin,r.mask,packed⟩
  authority : valid actual book
  ordered : r.residual = e.residual
  allowed : ∀ l ∈ r.residual, j.permitted l
  exactMask : r.mask = grantMask book e.residual
  bitsMatch : ∀ i l, position book i = some l → (hit r.mask i = true ↔ l ∈ r.residual)

theorem check_cert_correspondence {S : Type} {j : Job S} {actual : Subject}
    {budget : Nat} {raw : Bytes} {book : Book} {r : Report}
    (fit : Small j.root) (sites : ∀ l, l ∈ book ↔ j.permitted l)
    (ok : BloodAccepts (describe j) actual budget raw book r) :
    ∃ proof e, LeanAccepts j actual budget raw book r proof e := by
  obtain ⟨c,read,accept⟩ := Option.bind_eq_some_iff.mp ok
  unfold check_cert at accept
  split at accept
  next checks =>
    obtain ⟨_,_,auth,_,desc,pinDigest⟩ := checks
    obtain ⟨⟨pin,proof⟩,expand,accept⟩ := Option.bind_eq_some_iff.mp accept
    obtain ⟨e,job,accept⟩ := Option.bind_eq_some_iff.mp accept
    dsimp only at accept
    split at accept
    next exactMask =>
      have reportEq : report book e = r := Option.some.inj accept
      subst r
      have permits : ∀ l, permit book l = true ↔ j.permitted l :=
        fun l => decide_eq_true_iff.trans (sites l)
      obtain ⟨replayed,bound,allowed⟩ := (check_job_correspondence fit permits).mp job
      have eq : pin = j.consumerPin := bound.statement
      subst pin
      refine ⟨proof,e,replayed,bound,(graph_decode replayed).exactInputs,?_,auth,
        rfl,allowed,rfl,fun _ _ key => mask_at auth.1 key⟩
      refine ⟨c.compact,Codec.expand_iff.mp expand,?_⟩
      rw [(decode_exact read).1,exactMask]
      change c.pinDigest = digest j.consumerPin at pinDigest
      rw [bound.subject] at desc
      rw [← desc,← pinDigest]
    nomatch accept
  nomatch accept

end OathKernel.Cert
