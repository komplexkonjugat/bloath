import Oath.Wasm.Complete.Bodies

/- The function import prefix, if present, refers to type zero. Every
   defined function has one following type, in final definition order.
   The code payload splices original framed bodies before generated ones. -/
namespace Oath.Wasm.Structural.Complete
open Wrappers (Sibling)
set_option backward.match.sparseCases false

structure File where
  service : Bool
  pages : Nat
  names : List Export
  others : List Sibling
  original : List Body
  generated : List (Signature × Body)

namespace File
def imports (f : File) := if f.service then Heap.imports else []
def signatures (f : File) := f.others.map Sibling.sig ++ f.generated.map Prod.fst
def types (f : File) := signatureOf 3 :: f.signatures
def numbers (f : File) := (List.range f.signatures.length).map Nat.succ
def code (f : File) := f.original ++ f.generated.map Prod.snd
def init (f : File) := Instr.int64 (pageSize * f.pages)
def module (f : File) : Module :=
  {types := f.types, imports := f.imports, functions := f.numbers,
   memories := [⟨f.pages,some f.pages⟩], globals := [(⟨.i64,true⟩,f.init)],
   exports := f.names, code := f.code}

def typeData (f : File) := vecBytes signatureBytes f.types
def serviceData (f : File) := vecBytes Heap.importBytes f.imports
def functionData (f : File) := vecBytes (uleb 5) f.numbers
def limitsData (f : File) := [1,1] ++ (uleb 5 f.pages ++ uleb 5 f.pages)
def globalData (f : File) := [1,126,1] ++ (wordBytes f.init ++ [11])
def nameData (f : File) := vecBytes exportBytes f.names
def codeData (f : File) := uleb 5 f.code.length ++
  (f.others.flatMap Sibling.bytes ++ (f.generated.map Prod.snd).flatMap framed)
def header (f : File) := sectionBytes 1 f.typeData ++ (sectionBytes 2 f.serviceData ++
    (sectionBytes 3 f.functionData ++ (sectionBytes 5 f.limitsData ++
    (sectionBytes 6 f.globalData ++ sectionBytes 7 f.nameData))))
def encode (f : File) := magic ++ (f.header ++ sectionBytes 10 f.codeData)

def nameOK (e : Export) := e.name.length < 2^32 && e.name.all (· < 256) && utf8 e.name && e.index < 2^32
def sigOK (s : Signature) := s.params.length < 2^32 && s.results.length < 2^32
def sizes (f : File) := [f.typeData,f.serviceData,f.functionData,f.limitsData,f.globalData,
    f.nameData,f.codeData].all (·.length < 2^32)

-- These are sizes of the individual Wasm fields and vectors. No
-- whole-module limit, parsing test or round-trip premise is needed.
def fits (f : File) := f.pages ≤ 65536 && f.types.length < 2^32 && f.types.all sigOK &&
  f.names.length < 2^32 && f.names.all nameOK && f.code.length < 2^32 &&
  f.others.all (fun s => s.bytes.all (· < 256)) &&
  f.generated.all (fun x => representable x.2) && f.sizes

end File

variable {f : File} {m out : Module} {xs ys : Bytes} {n i prev next : Nat}

theorem sig_field {sig : Signature} (h : File.sigOK sig) : Writes signature (signatureBytes sig) sig := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  have x := type_fields (of_decide_eq_true p)
  have y := type_fields (of_decide_eq_true q)
  refine ⟨((Writes.byte (by decide : 96 < 256)).bytes.append x.bytes).append y.bytes,fun t => ?_⟩
  rw [signatureBytes,List.cons_append,List.cons_append,List.append_assoc]
  change (do return Signature.mk (← vec valueType) (← vec valueType))
    (lengthen (sig.params.map valByte) ++ (lengthen (sig.results.map valByte) ++ t)) = _
  rw [consume (x.get _),consume (y.get _)]; rfl

theorem export_field {e : Export} (h : File.nameOK e) : Writes readExport (exportBytes e) e := by
  simp only [File.nameOK,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨len,bytes⟩,utf⟩,bound⟩ := h
  have x := name_field len bytes utf
  have y : Writes exportKind [e.kind.ctorIdx] e.kind := by
    cases e.kind <;> exact ⟨rfl,fun _ => rfl⟩
  have z := write32 bound
  refine ⟨(x.bytes.append y.bytes).append z.bytes,fun t => ?_⟩
  rw [exportBytes,List.append_assoc,List.append_assoc,
    readExport,consume (x.get _),consume (y.get _),consume (z.get _)]; rfl

theorem number_fields (h : f.types.length < 2^32) :
    Writes (vec u32) f.functionData f.numbers := by
  have len : f.signatures.length < 2^32 := Nat.lt_trans (Nat.lt_succ_self _) h
  apply vector_fields
  · rw [File.numbers,List.length_map,List.length_range]; exact len
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    exact write32 (Nat.lt_of_le_of_lt (List.mem_range.mp hk) len)

theorem limits_field (bound : f.pages ≤ 65536) :
    Octets f.limitsData ∧ vec memory f.limitsData = some ([⟨f.pages,some f.pages⟩],[]) := by
  have p := write32 (Nat.lt_of_le_of_lt bound (by decide))
  refine ⟨Octets.append (xs := [1,1]) rfl (p.bytes.append p.bytes),?_⟩
  have lim : memory (1::(uleb 5 f.pages ++ uleb 5 f.pages)) =
      some (⟨f.pages,some f.pages⟩,[]) := by
    simp only [memory,limits,bind,StateT.bind,byte,guard,show 1 < 256 by decide,
      show 1 ≤ 1 by decide,ite_true,Option.bind,pure,StateT.pure,p.get,bound,p.done,
      ite_eq_right (by decide : ¬(1:Nat) = 0),Nat.le_refl,and_self]
  change (memory (1::(uleb 5 f.pages ++ uleb 5 f.pages))).bind (fun p => some ([p.1],p.2)) = _
  rw [lim]; rfl

theorem init_field (bound : f.pages ≤ 65536) :
    Octets f.globalData ∧ vec global f.globalData = some ([(⟨.i64,true⟩,f.init)],[]) := by
  have lim : pageSize * f.pages ≤ 2^32 := Nat.mul_le_mul_left pageSize bound
  have ok : Signed 64 (pageSize * f.pages : Nat) :=
    ⟨Int.le_trans (by decide) (Int.natCast_nonneg _),Int.lt_of_le_of_lt (Int.ofNat_le.mpr lim) (by decide)⟩
  have field := op_field (op := f.init) (decide_eq_true ok)
  refine ⟨Octets.append (xs := [1,126,1]) rfl (field.bytes.append (ys := [11]) rfl),?_⟩
  have hit : initializer (wordBytes f.init ++ [11]) = some (f.init,[]) := by
    rw [initializer,consume (field.get _)]; rfl
  have g : global (126::1::(wordBytes f.init ++ [11])) = some ((⟨.i64,true⟩,f.init),[]) := by
    change (initializer (wordBytes f.init ++ [11])).bind
      (fun p => some ((GlobalType.mk .i64 true,p.1),p.2)) = _
    rw [hit]; rfl
  change (global (126::1::(wordBytes f.init ++ [11]))).bind (fun p => some ([p.1],p.2)) = _
  rw [g]; rfl

-- This converse to `sections_exact` accounts for the fuel the ordinary
-- reader derives from the actual remaining bytes.
def Parses (prev : Nat) (m : Module) (xs : Bytes) (out : Module) :=
  ∀ fuel, xs.length < fuel → sections fuel prev m xs = some out

theorem Parses.last : Parses prev m [] m := by rintro (_|n) h <;> first | contradiction | rfl

theorem Parses.more {mid : Module} (ord : order prev i = some next)
    (bound : xs.length < 2^32) (oct : Octets xs) (field : readSection i m xs = some (mid,[]))
    (rest : Parses next mid ys out) : Parses prev m (sectionBytes i xs ++ ys) out := by
  have payload := Writes.frame oct field
  rintro (_|n) len
  · contradiction
  rw [sectionBytes,lengthen,List.cons_append,List.append_assoc] at len ⊢
  rw [sections,ord,Option.bind_eq_bind,Option.bind_some,(write32 bound).get,
    Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [payload.get,Option.bind_eq_bind,Option.bind_some]
  apply rest
  rw [List.length_cons,List.length_append,List.length_append] at len
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))
    (Nat.lt_of_succ_lt_succ len)

theorem serialization (read : f.others.mapM Sibling.read = some f.original) (ok : f.fits) :
    parse f.encode = some f.module := by
  simp only [File.fits,File.sizes,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨page,count⟩,sigs⟩,exports⟩,names⟩,len⟩,raw⟩,gen⟩,s₁,s₂,s₃,s₅,s₆,s₇,s₁₀⟩ := ok
  have types := vector_fields (write := signatureBytes) count
    (fun _ hx => sig_field (List.all_eq_true.mp sigs _ hx))
  have imps : Octets f.serviceData ∧ vec readImport f.serviceData = some (f.imports,[]) := by
    unfold File.serviceData File.imports
    cases f.service <;> exact ⟨rfl,rfl⟩
  have ns := number_fields count
  have ⟨lim,limits⟩ := limits_field page
  have ⟨ini,init⟩ := init_field page
  have es := vector_fields (write := exportBytes) exports
    (fun _ hx => export_field (List.all_eq_true.mp names _ hx))
  have bs : Writes (vec functionBody) f.codeData f.code := by
    refine Writes.bind (k := fun n => many functionBody n []) (write32 len)
      (siblings_field (fun s hs => List.all_eq_true.mp raw s hs) read ?_ [])
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact List.all_eq_true.mp gen x hx
  let m₁ : Module := {types := f.types}
  let m₂ := {m₁ with imports := f.imports}
  let m₃ := {m₂ with functions := f.numbers}
  let m₅ := {m₃ with memories := [⟨f.pages,some f.pages⟩]}
  let m₆ := {m₅ with globals := [(⟨.i64,true⟩,f.init)]}
  let m₇ := {m₆ with exports := f.names}
  have h : Parses 0 {} (f.header ++ sectionBytes 10 f.codeData) f.module := by
    simp only [File.header,List.append_assoc]
    apply Parses.more (mid := m₁) (next := 1) rfl s₁ types.bytes
    · change (vec signature _).bind (fun p => some (({types := p.1} : Module),p.2)) = _
      rw [File.typeData,types.done]; rfl
    apply Parses.more (mid := m₂) (next := 2) rfl s₂ imps.1
    · change (vec readImport _).bind (fun p => some ({m₁ with imports := p.1},p.2)) = _
      rw [imps.2]; rfl
    apply Parses.more (mid := m₃) (next := 3) rfl s₃ ns.bytes
    · change (vec u32 _).bind (fun p => some ({m₂ with functions := p.1},p.2)) = _
      rw [ns.done]; rfl
    apply Parses.more (mid := m₅) (next := 5) rfl s₅ lim
    · change (vec memory _).bind (fun p => some ({m₃ with memories := p.1},p.2)) = _
      rw [limits]; rfl
    apply Parses.more (mid := m₆) (next := 6) rfl s₆ ini
    · change (vec global _).bind (fun p => some ({m₅ with globals := p.1},p.2)) = _
      rw [init]; rfl
    apply Parses.more (mid := m₇) (next := 7) rfl s₇ es.bytes
    · change (vec readExport _).bind (fun p => some ({m₆ with exports := p.1},p.2)) = _
      rw [File.nameData,es.done]; rfl
    rw [← List.append_nil (sectionBytes 10 _)]
    apply Parses.more (mid := f.module) (next := 11) rfl s₁₀ bs.bytes _ .last
    change (vec functionBody _).bind (fun p => some ({m₇ with code := p.1},p.2)) = _
    rw [bs.done]; rfl
  exact h _ (Nat.lt_succ_self _)

end Oath.Wasm.Structural.Complete
