import Oath.Source.Control.Steps

namespace Oath.Source.Control
open Scalar (Value Inputs Store Facts Holds)
open BIR.Generic (World Code Config Values fetch execute terminalExit blame enter finish)
set_option backward.match.sparseCases false

theorem call_sound {id : Nat} (valid : validates q = true) (a : Admitted q d) (heads : Bound q d hs)
    (stack : Stack q d.f.result cs ss) (h : Fits x s vs) (factsOk : Holds x facts)
    (hit : fetch q.code (d.site s) = some i) (act : i.action = .direct dst width id bs data)
    (ok : accept q d (walk q d k) forks hs s facts (.call o fn args ty next) i.origin
      (.direct dst width id bs data) = true) (w : World) :
    Progress q w (.run d.fn x (loops hs) cs (.call o fn args ty next)) (config w d s vs ss) := by
  simp only [accept] at ok
  split at ok <;> try contradiction
  next f l fnEq layout =>
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨origin,rfl,rfl,_,_,agree⟩ := checks
      let child : Definition := ⟨fn,f,l⟩
      have admitted : Admitted q child := ⟨fnEq,layout⟩
      obtain ⟨argv,bound,live⟩ := bind_sound (st := machine d s vs ss) h agree
      have push := Stack.push (ty := f.result) (dst := dst) (t := next ()) a heads h factsOk
        stack hit origin ⟨_,_,ok⟩
      refine ⟨_,_,?_,.one ?_,.live (facts := []) admitted .nil live (fun _ _ m => nomatch m)
        push (entry_checked valid admitted)⟩
      · rw [Edge,step,fnEq]; rfl
      · apply tick (st := machine d s vs ss) (w := world w ss) (m := (world w ss).memory.enter)
          (c := .run (enter (machine d s vs ss) dst child.id argv)) hit (by rw [act]; rfl)
        simp only [execute,act,bound,child,Definition.id]

theorem return_sound (stack : Stack q d.f.result cs ss) (h : Fits x s vs)
    (hit : fetch q.code (d.site s) = some i) (act : i.action = .ret r)
    (read : s.get (.reg r) = some v) (ty : v.ty = d.f.result) (hs w) :
    Progress q w (.run d.fn x (loops hs) cs (.ret v)) (config w d s vs ss) := by
  have small := v.bound x
  rw [ty] at small
  have live := h read
  cases stack with
  | nil =>
    let st := machine d s vs []
    refine ⟨_,_,rfl,.one (tick (st := st) (w := w) (c := .stop st (.returned (.word (v.eval x))))
      (m := w.memory.unwind) hit (by rw [act]; rfl) ?_),.done ⟨_,_,rfl,rfl,rfl⟩⟩
    simp only [execute,act,st,machine,frame,live,finish]
  | @push caller outer store values words known rest tail _ o dst t inst
      a heads fits holds saved _ _ checked =>
    let back := BIR.Saved.mk caller.id (frame store values) dst
    let st := machine d s vs (back::tail)
    refine ⟨_,_,?_,.one (tick (st := st) (w := world w (back::tail))
      (c := .run (back.resume tail (.word (v.eval x)))) (m := (world w (back::tail)).memory.leave)
      hit (by rw [act]; rfl) ?_),.live (s := resume store dst (resultCell caller.f.params.length o)
        d.f.result) a heads (fits.resume dst small) (keep_sound holds _ _) saved checked⟩
    · rw [Edge,step,a.1]; rfl
    · simp only [execute,act,st,machine,frame,live]

theorem trap_sound (a : Admitted q d) (stack : Stack q d.f.result cs ss)
    (hit : fetch q.code (d.site s) = some i) (act : i.action = .trap k)
    (origin : i.origin = some o) (hs x vs w) :
    Progress q w (.run d.fn x (loops hs) cs (.fail k o)) (config w d s vs ss) := by
  let st := machine d s vs ss
  let e := terminalExit q.code w.mode st k i.origin
  refine ⟨_,_,rfl,.one (tick (st := st) (w := world w ss) (c := .stop st e)
    (m := (world w ss).memory.unwind) hit (by rw [act]; rfl)
    (by simp only [execute,act,e,finish,world])),.done ⟨st,e,?_,?_⟩⟩
  · simp only [world,restored]
  have loc : located q d.fn st.id := ⟨_,a.2,rfl⟩
  by_cases pre : k = 4
  · subst k
    cases stack with
    | nil =>
      by_cases admitted : w.mode = .contract
      · simp only [fault,ite_true,admitted]
        exact ⟨by simp [e,terminalExit,st,machine,admitted],rfl,trivial,i,hit,origin,act⟩
      · simp only [fault,ite_true,ite_eq_right admitted]
        exact ⟨loc,⟨i,hit,origin⟩,by simp [e,terminalExit,st,machine,admitted,origin]⟩
    | @push caller outer store values words known rest tail _ site dst t inst
        ok _ _ _ _ found atSite _ =>
      refine ⟨loc,⟨i,hit,origin⟩,rfl,_,_,rfl,⟨_,ok.2,rfl⟩,?_,inst,found,atSite⟩
      change fetch q.code ⟨caller.id,store.block,store.pc⟩ = some inst at found
      simp [e,terminalExit,blame,st,machine,frame,found,atSite]
  · simp only [fault,ite_eq_right pre]
    exact ⟨loc,⟨i,hit,origin⟩,by simp only [e,terminalExit,ite_eq_right pre,origin]⟩

end Oath.Source.Control
