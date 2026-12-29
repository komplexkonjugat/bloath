import Oath.Wasm.Registers

/- The handler has no reads from the activation. Compute its effects once
   on the initial scalar store. The following transport proof reinstates
   arbitrary locals, operand continuations and recursive callers. -/
namespace Oath.Wasm.Structural
set_option backward.match.sparseCases false

structure Cold where
  mem : Memory
  writes : List (Nat × Nat)

def blank : Cold := ⟨⟨1,1,Nat.le_refl _,by decide,fun _ => 0⟩,[]⟩

def Cold.install (z : Cold) (m : Module) : Instance :=
  {store m with memory := some z.mem, stores := z.writes}

def Cold.state (z : Cold) (c : Site) (ls : Locals) (fs : List Frame)
    (ops : List Instr) (xs : Stack) : State :=
  ⟨z.install c.m,result,.run (c.frame ls ops xs) fs⟩

def Cold.stop (z : Cold) (c : Site) := (z.state c [] [] [] []).abort .unreachable

def storeWord (a x : Nat) : List Instr :=
  [.int32 a,.int32 (signedWord 32 x),.access 0x36 ⟨2,0⟩]

def Cold.write (z : Cold) (a x : Nat) : Option Cold := do
  let addr := (intWord .i32 a).bits
  let n := (intWord .i32 (signedWord 32 x)).bits
  return ⟨← z.mem.store addr 4 n,(addr,n)::z.writes.take 3⟩

def Cold.run (c : Site) (rest : List Instr) (r : Record) :
    List (Nat × Nat) → Cold → Bool
  | [],z => c.ready (.unreachable::rest) [] && (z.install c.m).typesOK &&
      (z.stop c).trapOK 0 r
  | (a,x)::more,z =>
    let tail := more.flatMap (fun (i,v) => storeWord i v) ++ (.unreachable::rest)
    c.ready (storeWord a x ++ tail) [] &&
    c.ready (.int32 (signedWord 32 x)::.access 0x36 ⟨2,0⟩::tail) [.i32] &&
    c.ready (.access 0x36 ⟨2,0⟩::tail) [.i32,.i32] &&
    (z.install c.m).typesOK &&
    (z.write a x).any (fun u => (u.install c.m).typesOK && c.ready tail [] && run c rest r more u)

variable {c : Site} {ls : Locals} {fs : List Frame} {ops : List Instr}
  {z u : Cold} {a x : Nat} {xs : Stack}

theorem Cold.typed (e : Env c ls fs) (ok : c.ready ops (types xs) = true)
    (good : (z.install c.m).typesOK = true) :
    (z.state c ls fs ops xs).typed = true :=
  Bool.and_eq_true_iff.mpr ⟨good,(Bool.and_eq_true_iff.mp (e.typed ok)).2⟩

theorem cold_store (h : z.write a x = some u) :
    let vs := [intWord .i32 (signedWord 32 x),intWord .i32 a]
    dispatch (z.state c ls fs (.access 0x36 ⟨2,0⟩::ops) vs) =
      some (.tick (u.state c ls fs ops [])) := by
  obtain ⟨mem,w,done⟩ := Option.bind_eq_some_iff.mp h
  cases done
  let addr := (intWord .i32 a).bits
  let n := (intWord .i32 (signedWord 32 x)).bits
  intro vs
  change Cursor.commit ⟨z.install c.m,result,c.frame ls ops vs,fs⟩ ⟨[.i32,.i32],[]⟩
      (z.mem.store addr 4 n) (some (addr,n)) = _
  rw [w]
  rfl

theorem cold_step {r : Record} {writes : List (Nat × Nat)} (e : Env c ls fs)
    (ok : Cold.run c ops r writes z = true) :
    ∃ t, Segment (z.state c ls fs
      (writes.flatMap (fun (i,v) => storeWord i v) ++ (.unreachable::ops)) []) t ∧
      t.trapOK 0 r = true := by
  induction writes generalizing z with
  | nil =>
    obtain ⟨a,ok⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ready,good⟩ := Bool.and_eq_true_iff.mp a
    exact ⟨z.stop c,.last (issuing (Cold.typed (xs := []) e ready good)
      (Bool.and_eq_true_iff.mpr ⟨good,rfl⟩ : (z.stop c).typed = true) rfl rfl),ok⟩
  | cons pair more ih =>
    obtain ⟨a,x⟩ := pair
    rw [Cold.run] at ok
    cases w : z.write a x with
    | none => simp [w] at ok
    | some u =>
      simp only [w,Option.any,Bool.and_eq_true_iff] at ok
      obtain ⟨⟨⟨⟨first,second⟩,third⟩,good⟩,⟨healthy,last⟩,ready⟩ := ok
      obtain ⟨t,path,trap⟩ := ih ready
      let aa := intWord .i32 a
      let xx := intWord .i32 (signedWord 32 x)
      have h₀ := Cold.typed (xs := []) e first good
      have h₁ := Cold.typed (xs := [aa]) e second good
      have h₂ := Cold.typed (xs := [xx,aa]) e third good
      have h₃ := Cold.typed (xs := []) e last healthy
      refine ⟨t,.more (issuing h₀ h₁ rfl rfl) ?_
        (.more (issuing h₁ h₂ rfl rfl) ?_ (.more (issuing h₂ h₃ rfl (cold_store w)) ?_ path)),trap⟩
      all_goals
        simp only [rank,Cold.state,weight,Site.frame,storeWord,List.flatMap_cons,List.cons_append,List.nil_append,
          List.length_cons,Nat.succ_add]
        exact Nat.lt_succ_self _

def coldOK (c : Site) (rest : List Instr) (r : Record) := Cold.run c rest r (r.stores 0) blank

theorem handler_exact {r : Record} (e : Env c ls fs) (ok : coldOK c ops r = true) :
    ∃ t, Segment (c.atOps ls fs (handler r ++ ops) []) t ∧ targetOut t (.trap r.kind) := by
  obtain ⟨t,path,trap⟩ := cold_step e ok
  unfold handler
  rw [List.append_assoc]
  exact ⟨t,path,r.origin,r.fnId,trap⟩

end Oath.Wasm.Structural
