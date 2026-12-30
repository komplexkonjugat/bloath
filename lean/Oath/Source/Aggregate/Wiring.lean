import Oath.Source.Aggregate.Semantics

/- A proposed wiring only supplies locations. Reconstruct the entire
   action, including the nominal parent and every address component,
   from the source event. Payload bytes on variant reads are only used
   by the open machine on an invalid scrutinee. -/
namespace Oath.Source.Aggregate
open BIR (Loc)
open BIR.Generic (Action)
set_option backward.match.sparseCases false

structure Wiring where
  d : Nat
  a : Nat := 0
  b : Nat := 0
  base : Loc := .slot 0
  args : List Nat := []
  data : Bytes := []
  inferred : Bool := false

def Wiring.slot (r : Wiring) := match r.base with
  | .slot s | .reg s => s

def Wiring.mode (r : Wiring) : BIR.Bounds := if r.inferred then .proved else .checked

def Wiring.inputs (r : Wiring) : Op → List Loc
  | .calc .. | .same | .filled .. => [.reg r.a,.reg r.b]
  | .pack .. | .array .. => r.args.map Loc.reg
  | .literal .. | .empty .. => []
  | .project .. => [r.base]
  | .tag .. | .repeat .. | .length .text => [.reg r.a]
  | .length .. => [.slot r.slot]
  | .read .text => [.reg r.a,.reg r.b]
  | .read .. | .push .. | .truncate .. | .update .. => [.slot r.slot,.reg r.a]
  | .write .. => [.slot r.slot,.reg r.a,.reg r.b]

def Wiring.output (r : Wiring) : Op → Loc
  | .update .. | .push .. | .truncate .. | .write .. => .slot r.slot
  | _ => .reg r.d

def Wiring.action (r : Wiring) : Op → Action
  | .calc op => op.action r.d r.a r.b r.inferred
  | .pack f => .make r.d f r.args
  | .project p =>
    match p with
    | [(.variant id k,j)] => .variantRead r.d id r.base k j r.data
    | [] | _::_::_ | [(.record _,_)] | [(.tuple,_)] => .extract r.d r.base p
  | .update p => .update r.slot r.a p false
  | .tag id width => .enumTag r.d width id r.a
  | .array w => .array r.d (some w) r.args
  | .repeat w n => .fill r.d n r.a w
  | .literal _ xs => .strConst r.d xs
  | .same => .strEq r.d r.a r.b
  | .empty _ w => .empty r.d (.word w)
  | .filled _ w => .resize (.filled r.d r.a r.b w)
  | .push w => .resize (.push r.slot r.a w)
  | .truncate w => .resize (.truncate r.slot r.a w)
  | .length (.array t) => .length r.d r.slot (some t)
  | .length (.vec w) => .bufLen r.d r.slot (.word w)
  | .length .text => .strLen r.d r.a
  | .read (.array t) => .guard (.load r.d r.slot r.a t) r.mode
  | .read (.vec w) => .guard (.bufGet r.d r.slot r.a w) r.mode
  | .read .text => .guard (.strByte r.d r.a r.b) r.mode
  | .write (.array t) => .guard (.store r.slot r.a r.b t) r.mode
  | .write (.vec w) => .guard (.bufSet r.slot r.a r.b w) r.mode
  | .write .text => .effect []

def wiring : Action → Option Wiring
  | .make d _ rs | .array d _ rs => some {d,args := rs}
  | .extract d src _ => some {d,base := src}
  | .variantRead d _ src _ _ data => some {d,base := src,data}
  | .enumTag d _ _ a | .cast d _ _ a | .complement d _ a | .fill d _ a _
  | .strLen d a => some {d,a,b := a}
  | .strEq d a b | .binary d _ _ a b | .resize (.filled d a b _) => some {d,a,b}
  | .guard (.arithmetic d _ _ a b) m | .guard (.strByte d a b) m =>
    some {d,a,b,inferred := m == .proved}
  | .update s a .. | .resize (.push s a _) | .resize (.truncate s a _) =>
    some {d := 0,a,base := .slot s}
  | .length d s _ | .bufLen d s .. => some {d,base := .slot s}
  | .empty d _ | .strConst d _ => some {d}
  | .guard (.load d s a _) m | .guard (.bufGet d s a ..) m =>
    some {d,a,base := .slot s,inferred := m == .proved}
  | .guard (.store s a b _) m | .guard (.bufSet s a b ..) m =>
    some {d := 0,a,b,base := .slot s,inferred := m == .proved}
  | _ => none

end Oath.Source.Aggregate
