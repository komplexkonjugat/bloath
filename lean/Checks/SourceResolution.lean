import Checks.SourceLinks

namespace Checks.Source.ResolutionTests
open Oath.Source
set_option backward.match.sparseCases false

private def files (dir : System.FilePath) (names : List String) : IO Files :=
  names.mapM fun (name : String) => do
    return (name,(← IO.FS.readBinFile (dir / name)).data.toList.map UInt8.toNat)

private def symbol (q : String) (pkg := "") : Symbol :=
  ⟨bytes pkg,(q.splitOn ".").map bytes⟩

private def checked (s : Selection) (count : Nat) : IO Program := do
  let label := s.entry.path.map fun k => String.ofList (k.map Char.ofNat)
  let some r := resolve s | throw (IO.userError s!"resolution failed: {label}")
  require s!"instance count {label}, got {r.program.bodies.length}" (r.program.bodies.length == count)
  return r.program

private def single (file name : String) (count := 1) : IO Program := do
  let data ← IO.FS.readBinFile file
  checked ⟨.linux64,symbol name,[],[("input.blood",data.data.toList.map UInt8.toNat)]⟩ count

private def workspace : IO Program := do
  let dir := "Checks/source"
  let ds ← files dir ["app/package.blood","dep/package.blood","base/package.blood"]
  let paths := ["app/export.blood","app/types.blood","base/defs.blood","dep/types.blood"]
  let fs ← files dir paths.reverse
  let root := symbol "api.masked" "api"
  let key : Oath.Ground.GroundGate.Key :=
    ⟨Oath.Ground.GroundGate.linux,[],[],canonical fs,["masked"],[]⟩
  let some s := fromKey key root ds | throw (IO.userError "consumer key")
  require "package root differs from directory; sorted closure"
    (s.sources.map Prod.fst == paths && (fromKey {key with sources := fs} root ds).isNone)
  let p ← checked s 7
  let calls := p.signatures.filter fun sig => decide (sig.symbol = symbol "dep.keep" "dep")
  let widths := calls.flatMap fun sig => sig.arguments.filterMap fun i => p.types[i]?.bind fun c =>
    match c.form with | .int bits false => some bits | _ => none
  require "inferred and explicit instances, transitive constant" (widths == [8,64] &&
    p.signatures.any fun sig => decide (sig.symbol = symbol "base.STEP" "base"))
  let more := ("app/other.blood",bytes "namespace api\nfn unused(){ missing() }") :: fs
  let p' ← checked {s with sources := more} 7
  require "unrelated declarations do not perturb typing" (p == p' &&
    !confirms {s with sources := more} ⟨s,p⟩)
  require "entry exclusion and missing source" ((resolve {s with entry := symbol "api.broken" "api"}).isNone &&
    (resolve {s with sources := fs.filter (·.1 != "base/defs.blood")}).isNone &&
    (resolve {s with descriptors := ds.dropLast}).isNone)
  let extra := fun src => {s with sources := ("app/extra.blood",bytes src)::fs}
  require "duplicate reached helper" (resolve (extra "namespace api\nfn local_mask(x:u64)->u64{x}")).isNone
  let unseen := extra "namespace api\nfn forbidden()->u64{base.STEP}"
  require "no transitive import" (resolve {unseen with entry := symbol "api.forbidden" "api"}).isNone
  let secret := bytes "namespace vault\npub struct Secret{priv val:u32,other:u32}"
  let uses := bytes "namespace vault\nfn set(mut s:Secret){s.val=7}\n\
    namespace api\nfn read(s:vault.Secret)->u32{s.val}\nfn read_other(s:vault.Secret)->u32{s.other}\n\
    fn write(mut s:vault.Secret){s.val=7}\nfn lend(mut s:vault.Secret){inc(mut s.val)}\nfn inc(mut a:u32){a+=1}"
  let field := fun dir entry => {s with
    entry := symbol entry "api"
    sources := (dir ++ "/secret.blood",secret)::("app/use.blood",uses)::fs}
  let _ ← checked (field "app" "vault.set") 1
  let _ ← checked (field "app" "api.read") 1
  let _ ← checked (field "dep" "api.read_other") 1
  require "private reads require the defining package" (resolve (field "dep" "api.read")).isNone
  require "private writes and mutable loans require the defining namespace"
    ((resolve (field "app" "api.write")).isNone && (resolve (field "app" "api.lend")).isNone)
  checked {s with entry := symbol "api.from_dep" "api"} 5

def ecosystem : System.FilePath := ".." / "release-examples" / "ecosystem"

def entries := [("varint_len","pb_varint_len"),("slots_of","slots_of"),
  ("frame_samples","frame_samples"),("value_size","value_size"),("ilog","ilog")]

private def releases : IO Unit := do
  for (dir,entry) in entries do
    -- The descriptor unloads the reference. Resolve each source independently
    -- and reject a selection that accidentally includes both definitions.
    let fs ← files (ecosystem / dir) [dir ++ ".blood","reference.blood"]
    for t in [Target.wasm32,.linux64] do
      let both : Selection := ⟨t,symbol ("example." ++ entry),[],fs⟩
      for src in fs do
        let selection := {both with sources := [src]}
        if dir == "value_size" && src.1 == "reference.blood" then
          require "value_size range loop parses but is outside source resolution"
            ((parse src.2).isSome && (resolve selection).isNone)
        else
          let _ ← checked selection 1
      require s!"duplicate definition: {entry}" (resolve both).isNone

private def controls : IO Unit := do
  let select := fun src => Selection.mk .linux64 (symbol "f") [] [("s.blood",bytes src)]
  let reject := fun src => require s!"source semantic refusal {src}"
    ((parse (bytes src)).isSome && (resolve (select src)).isNone)
  let _ ← checked (select "fn f(move x:u8)->u8{let y=x;{let x=false;assert !x};y}") 1
  let _ ← checked (select "fn f(x:u8)->u8{let y=x;inc(mut y);y}\nfn inc(mut a:u8){a+=1}") 2
  let _ ← checked (select "fn f(x:u32)->u32{let p=Pair<u32>{v:x};p.v}\nstruct Pair<T>{v:T}") 1
  let _ ← checked (select "fn f()->E{.Some(3)}\nenum E{None,Some(i16)}") 1
  let _ ← checked (select "fn f(move s:str)->bool{s==s}") 1
  let _ ← checked (select "fn f(x:u64,s:u8)->u64{x<<s}") 1
  let q := "namespace probe\npriv fn secret()->u8{1}\nfn f()->u8{probe.secret()}"
  let _ ← checked {(select q) with entry := symbol "probe.f"} 2
  let box := "enum E{One(Vec<u8>),Empty}\n"
  let _ ← checked (select (box ++ "fn f(move e:E)->u64{let n=match e{.One(v)=>v.len(),.Empty=>0};\
    drop_box(move e);n}\nfn drop_box(move e:E){}")) 2
  -- Only the slice base changes. Both uses outlive the scrutinee.
  let owner := box ++ "fn drop_box(move e:E){}\n"
  for src in [
      owner ++ "fn f(move e:E,xs:Vec<u8>)->u8{let s=match e{.One(v)=>v[0..1],.Empty=>xs[0..1]};\
        drop_box(move e);s[0]}",
      owner ++ "struct Hold{s:[u8]}\nfn f(move e:E,xs:Vec<u8>)->u8{let h=Hold{s:xs[0..1]};\
        match e{.One(v)=>{h=Hold{s:v[0..1]}},.Empty=>{}};drop_box(move e);h.s[0]}"] do
    let _ ← checked (select (src.replace "v[" "xs[")) 2
    reject src
  let _ ← checked (select "fn f(xs:view [u8])->u8{let s=xs[0..1];s[0]}") 1
  for (decl,ty,field) in [("","u8",""),("","(u8,u8)",".0"),("@derive(Copy)\nstruct S{a:u8}\n","S",".a")] do
    let arm := decl ++ "enum E{One(" ++ ty ++ "),Empty}\nfn f(e:E)->u8{match e{.One(v)=>{"
    let place := "v" ++ field
    let tail := "},.Empty=>0}}"
    let _ ← checked (select (arm ++ "let n=" ++ place ++ ";let x=move v;n+x" ++ field ++ tail)) 1
    reject (arm ++ place ++ "=9;" ++ place ++ tail)
    reject (arm ++ "inc(mut " ++ place ++ ");" ++ place ++ tail ++ "\nfn inc(mut a:u8){a+=1}")
  let _ ← checked (select "fn f(x:u8,y:f32)->(u16,f64){(x.to_u16(),y.to_f64())}") 1
  for (ty,lanes) in [("f32","2"),("f32","4"),("f32","8"),("f64","2"),("f64","4")] do
    let op := "std.simd." ++ ty ++ "x" ++ lanes ++ ".splat(x).reduce_add()"
    let _ ← checked (select ("fn f(x:" ++ ty ++ ")->" ++ ty ++ "{" ++ op ++ "}")) 1
  let nested := "enum I{X(u8),Y}\nenum O{Wrap(I),Empty}\n"
  let _ ← checked (select (nested ++ "fn f(o:O)->u8{match o{.Wrap(i)=>match i{.X(n)=>n,.Y=>1},.Empty=>0}}")) 1
  let asserted ← checked (select "enum E{A(u8),B}\nfn f(move p:(E,u8))->u8{let assert (.A(x),y)=p;x+y}") 1
  require "nested let assert retains a check" (asserted.bodies.any fun b => b.steps.contains .assertion)
  let cross := select "fn f(a:simd<f32,4>,b:simd<f32,4>,c:simd<f64,4>,d:simd<f64,4>)->simd<f64,4>{\
    let mask:simd<bool,4> = a>b;std.simd.f64x4.select(mask,c,d)}"
  for target in [Target.wasm32,.linux64] do
    let p ← checked {cross with target} 1
    let masks := p.types.filter fun c => c.form matches .lanes _ _ true
    require "one byte per Boolean lane across float widths"
      (masks.map Cell.plan == [{size := 4,align := 1,stride := some (4,1)}])
  for src in [
      "fn f(x:u8)->u8{x.to_u8()}", "fn f(x:f32)->f32{x.to_f32()}",
      "fn f(x:simd<f32,16>)->f32{x.reduce_add()}",
      "fn f(x:simd<f64,8>)->f64{x.reduce_add()}",
      "fn f(x:simd<f32,3>)->f32{x.reduce_add()}",
      "fn f(x:f32)->simd<f32,16>{std.simd.f32x16.splat(x)}",
      "fn f(x:f64)->simd<f64,8>{std.simd.f64x8.splat(x)}",
      box ++ "fn f(move e:E)->u64{match e{.One(v)=>{drop_box(move e);v.len()},.Empty=>{return 0}}}\nfn drop_box(move e:E){}",
      box ++ "fn f(move e:E)->u64{match e{.One(v)=>{clear(mut e);v.len()},.Empty=>0}}\nfn clear(mut e:E){}",
      "fn f(move s:str)->bool{s==eat(move s)}\nfn eat(move s:str)->str{s}",
      nested ++ "fn f(o:O)->u8{match o{.Wrap(.X(n))=>n,.Empty=>0u8}}",
      "enum I{X{n:u8},Y}\nenum O{Wrap(I),Empty}\nfn f(o:O)->u8{match o{.Wrap(.X{n})=>n,.Empty=>0u8}}",
      "enum E{A(u8),B}\nfn f(move p:(E,u8))->u8{let (.A(x),y)=p;x+y}",
      "enum E{A(u8),B}\nstruct W{e:E}\nfn f(move w:W)->u8{let W{e:.A(x)}=w;x}",
      "enum E{A{x:u8},B}\nfn f(move p:(E,u8))->u8{let (.A{x},y)=p;x+y}",
      "fn f(a:simd<f32,4>,b:simd<f32,4>,c:simd<f64,2>)->simd<f64,2>{std.simd.f64x2.select(a>b,c,c)}",
      "fn f(x:u8,s:u64)->u8{x>>s}", "fn f(x:u64,s:i8)->u64{x<<s}",
      "fn f(x:u8)->u8{let y={let x=false;x};y}",
      "fn f(x:u8)->u8 requires x {x}", "fn f(x:u8)->u8 ensures {r=>r==false}{x}",
      "fn f(x:u8){assert x}", "fn f(x:u8)->i8{x}", "fn f(x:u8)->u8{x+1u16}",
      "fn f(x:i8)->i8{x+128}", "fn f(x:bool)->u8{if x {0u8} else {1u32}}",
      "fn f(x:u8)->u8{g(x)}\nfn g(x:u8)->u8{false}",
      "fn f(x:u8)->u8{g<u16>(x)}\nfn g<T>(move x:T)->T{x}",
      "fn f(p:S)->u8{p.y}\nstruct S{x:u8}",
      "fn f()->S{S{x:1u8}}\nstruct S{x:u8,y:u8}",
      "fn f(e:E)->u8{match e{.A(x)=>x}}\nenum E{A(u8),B}",
      "fn f(x:u8)->u8{x=1;x}", "fn f(xs:[u8]){xs[0]=1}",
      "fn f(move x:Vec<u8>)->u64{let y=x;x.len()}",
      "fn f(move x:Vec<u8>){x.push(g(move x))}\nfn g(move v:Vec<u8>)->u8{v[0]}",
      "fn f(move x:Vec<u8>,b:bool)->u64{if b {let y=move x};x.len()}",
      "fn f(move x:u8){g(mut x,mut x)}\nfn g(mut x:u8,mut y:u8){x=y}",
      "fn f(move x:u8){g(mut x,x+1)}\nfn g(mut x:u8,y:u8){x=y}",
      "fn f()->u8{A}\nconst A:u8=B\nconst B:u8=A",
      "fn f(x:A){}\nstruct A{b:B}\nenum B{Back(A)}"] do
    reject src

private def layouts (p : Program) : IO Unit := do
  let some packet := p.types.find? (fun c => c.form matches .record ..)
    | throw (IO.userError "missing Packet")
  require "default record order: align, size, niche, declaration" (packet.plan.size == 16 &&
    packet.plan.align == 8 && packet.plan.fields.map Part.offset == [15,0,14,8])
  let some event := p.types.find? (fun c => c.form matches .enumeration ..)
    | throw (IO.userError "missing Event")
  require "ordinal tags and aligned payload" (event.plan.size == 24 && event.plan.align == 8 &&
    event.plan.variants.map VariantPlan.discriminant == [some 0,some 1,some 2] &&
    event.plan.variants.map VariantPlan.payload == [8,8,8])
  let some a := p.types.find? (fun c => c.form matches .array ..)
    | throw (IO.userError "missing fixed array")
  require "element offsets" (a.plan.element 2 == some 4 && (a.plan.element 3).isNone)
  let some b := layout .wasm32 [] .boolean | throw (IO.userError "bool")
  require "Boolean payload niche" ((sumPlan [[],[b]]).any fun l =>
    l.size == 1 && l.variants.map VariantPlan.discriminant == [some 2,none])
  let some w := layout .wasm32 [] .text | throw (IO.userError "str")
  let some l := layout .linux64 [] .text | throw (IO.userError "str")
  require "only 64-bit handles offer a capacity niche"
    ((sumPlan [[],[w]]).any (·.size == 32) && (sumPlan [[],[l]]).any (fun t =>
      t.size == 24 && t.tag.map Part.offset == some 16 &&
      t.variants.map VariantPlan.discriminant == [some (2^64-1),none]))
  let ts := [Cell.mk (.int 64 false) {size := 8,align := 8}]
  require "Wasm32 signed address bound"
    ((layout .wasm32 ts (.array 0 (2^28))).isNone && (layout .linux64 ts (.array 0 (2^28))).isSome)

def tests : IO Unit := do
  releases
  controls
  let dep ← workspace
  let file := "Checks/source/layouts.blood"
  layouts (← single file "shapes.read")
  let count ← single file "shapes.count"
  require "drop the move parameter only" (count.bodies.any fun b => b.steps.any fun s =>
    s matches .cleanup _ [0])
  let amount ← single file "shapes.amount"
  let scale ← single file "shapes.scale"
  let active ← single "Checks/safety.blood" "demo.active"
  for name in ["fold_slice","fold_view","products","fold_array","fold_vec","resize_vec","casts"] do
    let _ ← single "Checks/safety.blood" ("demo." ++ name)
  let numeric := "Checks/numeric/numeric.blood"
  for name in ["scale_probe","round32","exact","clamp","order"] do
    let _ ← single numeric ("demo." ++ name)
  let mask ← single numeric "demo.mask"
  let _ ← single "Checks/move.blood" "demo.mut_move_param"
  Links.complete (← single "Checks/wasm/complete.blood" "complete.examples" 12)
  Links.compareLinks [("dep","Checks/source/app","api.from_dep",dep),
    ("amount",file,"shapes.amount",amount),("active","Checks/safety.blood","demo.active",active),
    ("scale",file,"shapes.scale",scale),("mask",numeric,"demo.mask",mask)]

end Checks.Source.ResolutionTests
