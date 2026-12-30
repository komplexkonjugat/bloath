import Oath.X64.Stream

/- The LLVM profile admits scalar VEX. Bind the read-only spans, symbol
   inventory and relocation obligations to the same file as the selected
   instruction stream. Siblings contribute only their symbol extents. -/
namespace Oath.X64.LLVM.Target
set_option backward.match.sparseCases false

def separate (s t : Symbol) :=
  decide (t.name = s.name) || apart s.value s.size t.value t.size

def object (a : Bytes) (requested : Octets) : Option ElfImage := do
  let l ← Layout.read a 0
  let text ← l.named ".text"
  let str ← l.named ".dynstr"
  let dyn ← l.named ".dynamic"
  let ds ← l.dynamic a str dyn
  let syms ← l.symbols a ds text str
  let rs ← l.relocations a ds syms
  let entry ← selectExport syms requested
  let off ← l.fileOffset entry.value entry.size
  let body ← a.slice off entry.size
  let bs ← Boundary.scalarWalk body entry.value 0 [] body.size
  let code ← l.spans a true
  let data ← l.spans a false
  Option.guard (fun e => e.exports.all (Symbol.inText e.text) &&
    e.exports.all (separate entry) && bs.all (Boundary.valid l text entry rs bs))
    ⟨l,text,ds,syms,rs,code,data,entry,body,bs⟩

structure Bound (a : Bytes) (name : Octets) (e : ElfImage) : Prop where
  file : Layout.read a 0 = some e.layout
  text : e.layout.named ".text" = some e.text
  symbols : ∃ str dyn, e.layout.named ".dynstr" = some str ∧ e.layout.named ".dynamic" = some dyn ∧
    e.layout.dynamic a str dyn = some e.dynamic ∧
    e.layout.symbols a e.dynamic e.text str = some e.symbols
  relocations : e.layout.relocations a e.dynamic e.symbols = some e.relocations
  executable : e.layout.spans a true = some e.executable
  constants : e.layout.spans a false = some e.constants
  entry : selectExport e.symbols name = some e.entry
  exports : ∀ y ∈ e.exports, y.inText e.text = true
  isolated : ∀ y ∈ e.exports, separate e.entry y = true
  body : ∃ off, e.layout.fileOffset e.entry.value e.entry.size = some off ∧
    a.slice off e.entry.size = some e.body
  walk : Boundary.scalarWalk e.body e.entry.value 0 [] e.body.size = some e.boundaries
  boundaries : ∀ b ∈ e.boundaries, b.valid e.layout e.text e.entry e.relocations e.boundaries = true

theorem bound (ok : object a name = some e) : Bound a name e := by
  simp only [object,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,Bool.and_eq_true] at ok
  obtain ⟨_,file,_,text,str,hs,dyn,hd,_,ds,_,syms,_,rs,_,entry,off,atOff,_,body,
    _,walk,_,code,_,data,rfl,⟨exp,sep⟩,valid⟩ := ok
  exact ⟨file,text,⟨str,dyn,hs,hd,ds,syms⟩,rs,code,data,entry,List.all_eq_true.mp exp,
    List.all_eq_true.mp sep,⟨off,atOff,body⟩,walk,List.all_eq_true.mp valid⟩

theorem siblings (h : Bound a name e) (other : s ∈ e.exports) (ne : s.name ≠ name) :
    apart e.entry.value e.entry.size s.value s.size = true := by
  have hit := h.isolated _ other
  rw [separate,(selectExport_sound h.entry).2.1,decide_eq_false ne,Bool.false_or] at hit
  exact hit

end Oath.X64.LLVM.Target
