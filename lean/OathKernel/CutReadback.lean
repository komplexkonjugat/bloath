import OathKernel.Synth

/- Recover the consumer's equations from the loaded sequent. The argument
   uses graph_closed with a single separating valuation. It makes no
   assumption about the provenance or arrangement of private proof rows. -/
namespace OathKernel.Synth
open GraphCheck
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

def mark : Nat → Tree
  | 0 => .nil
  | n+1 => .fork (mark n) .nil

def height : Tree → Nat
  | .nil => 0
  | .fork a _ => height a + 1

theorem height_mark (i : Nat) : height (mark i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

def env := plain fun i => mark (i+2)
def port (t : Table) : Nat → Bool
  | 0 => decide (hd t 0 = .nil)
  | 1 => decide (hd t 0 = .nil ∧ hd t 1 = .fork 0 0)
  | i+2 => decide (hd t (i+2) = .var i)

variable {t : Table} {η : Relations} {d : Den} {i : Nat}

theorem port_value (m : Model η t d) (h : port t i) : (d i env).1 = mark i := by
  match i with
  | 0 => rw [m.atHead (of_decide_eq_true h : hd t 0 = .nil)]; rfl
  | 1 =>
    obtain ⟨z,f⟩ := (of_decide_eq_true h : hd t 0 = .nil ∧ hd t 1 = .fork 0 0)
    rw [m.atHead f,meaning,m.atHead z]
    rfl
  | n+2 => rw [m.atHead (of_decide_eq_true h : hd t (n+2) = .var n)]; rfl

def Cell.read (c : Cell) (t : Table) (i : Nat) : Bool :=
  port t c.x && port t c.y && port t c.want &&
  if c.project then
    match hd t i with
    | .left p => decide (c.right = false ∧ hd t p = .fork c.x c.y)
    | .right p => decide (c.right = true ∧ hd t p = .fork c.x c.y)
    | _ => false
  else port t c.right.toNat && decide (hd t i = .sel c.right.toNat c.x c.y)

theorem cell_value (m : Model η t d) {c : Cell} (h : c.read t i) :
    (d i env).1 = mark c.pick ∧ (d c.want env).1 = mark c.want := by
  unfold Cell.read at h
  obtain ⟨rest,op⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨lr,w⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp lr
  refine ⟨?_,port_value m w⟩
  split at op
  · split at op
    next p hd =>
      obtain ⟨side,pair⟩ := of_decide_eq_true op
      rw [m.atHead hd,meaning,m.atHead pair,meaning,Cell.pick,side]
      exact port_value m l
    next p hd =>
      obtain ⟨side,pair⟩ := of_decide_eq_true op
      rw [m.atHead hd,meaning,m.atHead pair,meaning,Cell.pick,side]
      exact port_value m r
    contradiction
  · obtain ⟨s,h⟩ := Bool.and_eq_true_iff.mp op
    rw [m.atHead (of_decide_eq_true h),meaning,port_value m s,Cell.pick]
    cases c.right
    · exact port_value m l
    · exact port_value m r

def Plan.read (t : Table) : Plan → Nat → Bool
  | .test c,n =>
    match hd t n with
    | .eq i w => decide (w = c.want) && c.read t i
    | _ => false
  | .both l r,n =>
    match hd t n with
    | .conj a b => l.read t a && r.read t b
    | _ => false

theorem read_plan (m : Model η t d) {p : Plan} (ok : p.read t i)
    (holds : (d i env).2) : p.valid := by
  induction p generalizing i with
  | test c =>
    rw [Plan.read] at ok
    split at ok
    next j w eq =>
      obtain ⟨same,shape⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,b⟩ := cell_value m shape
      rw [m.atHead eq,meaning] at holds
      change (d j env).1 = (d w env).1 at holds
      rw [of_decide_eq_true same,a,b] at holds
      exact (height_mark _).symm.trans ((congrArg height holds).trans (height_mark _))
    contradiction
  | both l r left right =>
    rw [Plan.read] at ok
    split at ok
    next a b eq =>
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
      rw [m.atHead eq,meaning] at holds
      exact ⟨left x holds.1,right y holds.2⟩
    contradiction

def readList (t : Table) : List Nat → Nat → Bool
  | [],_ => false
  | x::xs,n =>
    if xs.isEmpty then decide (n = x) && port t x else
    match hd t n with
    | .fork a b => decide (a = x) && port t x && readList t xs b
    | _ => false

def unroll : Nat → Tree → List Nat
  | 0,_ => []
  | 1,x => [height x]
  | n+2,x => height x.left :: unroll (n+1) x.right

theorem read_list (m : Model η t d) {xs : List Nat} (ok : readList t xs i) :
    unroll xs.length (d i env).1 = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil =>
      change (decide (i = a) && port t a) = true at ok
      obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp ok
      rw [of_decide_eq_true eq,port_value m h]
      exact congrArg (fun n => [n]) (height_mark a)
    | cons b bs =>
      rw [readList,List.isEmpty_cons,ite_eq_right (by decide : ¬ false = true)] at ok
      split at ok
      next j k fork =>
        obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨eq,first⟩ := Bool.and_eq_true_iff.mp h
        rw [m.atHead fork,meaning,of_decide_eq_true eq,port_value m first]
        exact congr (congrArg List.cons (height_mark a)) (ih tail)
      contradiction

def Goal.read (t : Table) (i : Nat) : Goal → Bool
  | .selectors _ p => p.read t i
  | .column ordered ps =>
    let rows := keep ordered ps
    match hd t i with
    | .eq a b => readList t (labels rows Prod.fst) a && readList t (labels rows Prod.snd) b
    | _ => false

theorem read_goal (m : Model η t d) {g : Goal} (ok : g.read t i)
    (holds : (d i env).2) : g.valid := by
  cases g with
  | selectors _ p => exact read_plan m (p := p) ok holds
  | column ordered ps =>
    unfold Goal.read at ok
    dsimp only at ok
    split at ok
    next a b eq =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      have l := read_list m left
      have r := read_list m right
      rw [m.atHead eq,meaning] at holds
      change (d a env).1 = (d b env).1 at holds
      simp only [labels,List.length_map,holds] at l r
      exact reflect_columns (ordered := ordered) (ps := ps) (l.symm.trans r)
    contradiction

def review (g : Goal) (e : Evidence) : Bool :=
  let r := e.last.req
  decide (e.residual = [] ∧ hd r.nodes r.domain = .top) && g.read r.nodes r.observation

theorem readback {g : Goal} {budget : Nat} {pin proof : Bytes} {e : Evidence}
    (run : checkGraph budget pin proof = some e) (h : review g e) : g.valid := by
  obtain ⟨base,shape⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨closed,top⟩ := of_decide_eq_true base
  have decoded := graph_decode run
  have loaded := ((checkPlan_sound decoded.accepted).valid.good.replay.2 _ _ decoded.last).good.loaded
  let world : Relations := fun _ _ => False
  obtain ⟨m,_,final,dom,obs,_⟩ := semantics_model loaded world
  have claim := graph_closed run closed world
  simp only [Claim,final,Option.getD_some,dom,obs] at claim
  exact read_goal m shape (claim env (by rw [m.atHead top]; exact True.intro))

def replay (budget : Nat) (s : Subject) (g : Goal) (raw : Bytes) : Option Evidence := do
  let p ← emitProofGraph s g
  let c ← Cert.decode_cert raw
  if Cert.check_cert p.job p.job.expected budget c [] = some ⟨0,[]⟩ then
    let e ← Codec.checkCompact .D budget p.job.consumerPin c.compact
    if review g e then some e else none
  else none

theorem replay_sound {budget : Nat} {s : Subject} {g : Goal} {raw : Bytes} {e : Evidence}
    (ok : replay budget s g raw = some e) :
    g.valid ∧ e.residual = [] ∧ ∃ p proof, emitProofGraph s g = some p ∧
      Cert.BloodAccepts p.job p.job.expected budget raw [] ⟨0,[]⟩ ∧
      checkGraph budget p.job.consumerPin proof = some e ∧
      e.inputs = (p.job.consumerPin,proof) ∧ e.state.batch.ticks ≤ budget := by
  obtain ⟨p,emitted,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  next verified =>
    obtain ⟨v,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next shape =>
      have eq : v = e := Option.some.inj ok
      subst v
      obtain ⟨_,proof,_,_,_,run,_⟩ := Codec.checked checked
      have closed := (of_decide_eq_true (Bool.and_eq_true_iff.mp shape).1).1
      exact ⟨readback run shape,closed,p,proof,emitted,
        Option.bind_eq_some_iff.mpr ⟨c,decoded,verified⟩,run,(graph_decode run).exactInputs,
        (graph_sound run).2.2.1⟩
    nomatch ok
  nomatch ok

end OathKernel.Synth
