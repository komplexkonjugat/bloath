import Oath.Ground.Fallback

/- The consumer supplies frozen batches independently of the records
   under review. Retain the complete file even when its digest is known.
   The sent stream includes empty batches; the log includes failures. -/
namespace Oath.Ground.Ledger
open GroundGate (Key Route Bytes)
open GroundFallback

abbrev Batches := List (List Key)

structure Seal (File : Type) where
  route : Route
  file : File
  digest : Bytes
  installation : Bytes
  deriving DecidableEq

structure Row (File : Type) where
  key : Key
  source : Bool
  output : Option (Seal File)
  deriving DecidableEq

structure Policy (File Hint Proof : Type) where
  driver : Driver File Hint Proof
  offer : Offer File Hint
  digest : File → Bytes
  install : Key → Route → File → Bool

variable {File Hint Proof : Type} {p : Policy File Hint Proof}
  {f s : Batches} {log : List (Row File)} {k : Key}

def installedFile (p : Policy File Hint Proof) (k : Key) (r : Route) (b : File) : Option (Seal File) :=
  if p.install k r b then some ⟨r,b,p.digest b,k.installation⟩ else none

def row (p : Policy File Hint Proof) (k : Key) : Row File :=
  let result := route p.driver k p.offer
  ⟨k,result.source,result.output.bind fun (r,b) => installedFile p k r b⟩

def declines (p : Policy File Hint Proof) (k : Key) := due p.driver k p.offer

def Audit (p : Policy File Hint Proof) (f s : Batches) (log : List (Row File)) : Prop :=
  f.flatten.Nodup ∧ s = f.map (List.filter (declines p)) ∧ log = f.flatten.map (row p)

def Complete (log : List (Row File)) : Prop :=
  log.all (fun r => !r.source || r.output.isSome) = true

instance [DecidableEq File] (p : Policy File Hint Proof) (f s log) :
    Decidable (Audit p f s log) := by unfold Audit; infer_instance
instance (log : List (Row File)) : Decidable (Complete log) := by unfold Complete; infer_instance

-- Delivery of a required cohort also checks for a missing positive
-- source. A log of all blocked entries can be accurate and complete.
def deliver [DecidableEq File] (p : Policy File Hint Proof) (f s : Batches)
    (log : List (Row File)) :=
  !f.flatten.isEmpty && f.flatten.all p.driver.source && decide (Audit p f s log ∧ Complete log)

theorem exactInput (ok : Audit p f s log) :
    s.flatten = f.flatten.filter (declines p) ∧ s.flatten.Nodup ∧
    log.map Row.key = f.flatten := by
  obtain ⟨unique,rfl,rfl⟩ := ok
  have eq : (f.map (List.filter (declines p))).flatten = f.flatten.filter (declines p) := by
    clear unique
    induction f with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,List.flatten_cons,List.filter_append,ih]
  refine ⟨eq,eq.symm ▸ unique.filter _,?_⟩
  simp [List.map_map,Function.comp_def,row]

theorem duplicate {u v w : List Key} (twice : s.flatten = u ++ k :: (v ++ k :: w)) :
    ¬Audit p f s log := by
  intro ok
  have h := (exactInput ok).2.1
  rw [twice] at h
  have tail := (List.nodup_append.mp h).2.1
  exact (List.nodup_cons.mp tail).1 (List.mem_append_right _ (.head _))

theorem required (ok : Audit p f s log) (all : Complete log)
    (mem : k ∈ f.flatten) (good : p.driver.source k = true) :
    ∃ out, Row.mk k true (some out) ∈ log := by
  have hit : row p k ∈ log := by rw [ok.2.2]; exact List.mem_map_of_mem mem
  have valid := List.all_eq_true.mp all _ hit
  have yes : (row p k).source = true := (dispatch _ _ _).1.trans good
  rw [yes] at valid
  obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp (show (row p k).output.isSome = true from valid)
  refine ⟨out,?_⟩
  rw [← h,← yes]
  exact hit

theorem installed {G : Key → Route → File → Prop} {source : Bool} {out : Seal File}
    (fast : ∀ k b h, p.driver.fast k b h = true → G k .llvm b)
    (slow : ∀ k b h, p.driver.structural k b h = true → G k .structural b)
    (ok : Audit p f s log) (mem : Row.mk k source (some out) ∈ log) :
    k ∈ f.flatten ∧ source = true ∧ p.driver.source k = true ∧
    (route p.driver k p.offer).output = some (out.route,out.file) ∧ G k out.route out.file ∧
    p.install k out.route out.file = true ∧ out.digest = p.digest out.file ∧
    out.installation = k.installation ∧
    (declines p k = true → out.route = .structural ∧
      ∃ h, p.driver.emit k = some (out.file,h) ∧ p.driver.structural k out.file h = true) := by
  rw [ok.2.2] at mem
  obtain ⟨i,inside,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl,output⟩ := Row.mk.inj eq
  obtain ⟨⟨r,b⟩,hit,passed⟩ := Option.bind_eq_some_iff.mp output
  obtain ⟨yes,sound,required⟩ := publication fast slow hit
  dsimp only [installedFile] at passed
  split at passed <;> try contradiction
  cases passed
  exact ⟨inside,(dispatch ..).1.trans yes,yes,hit,sound,by assumption,rfl,rfl,required⟩

theorem delivered [DecidableEq File] {G : Key → Route → File → Prop}
    (fast : ∀ k b h, p.driver.fast k b h = true → G k .llvm b)
    (slow : ∀ k b h, p.driver.structural k b h = true → G k .structural b)
    (ok : deliver p f s log = true) (mem : k ∈ f.flatten) :
    ∃ out, Row.mk k true (some out) ∈ log ∧ p.driver.source k = true ∧
      (route p.driver k p.offer).output = some (out.route,out.file) ∧ G k out.route out.file ∧
      p.install k out.route out.file = true ∧ out.digest = p.digest out.file ∧
      out.installation = k.installation := by
  obtain ⟨src,both⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨audit,all⟩ := of_decide_eq_true both
  obtain ⟨out,hit⟩ := required audit all mem (List.all_eq_true.mp (Bool.and_eq_true_iff.mp src).2 _ mem)
  obtain ⟨_,_,yes,selected,sound,install,digest,contract,_⟩ := installed fast slow audit hit
  exact ⟨out,hit,yes,selected,sound,install,digest,contract⟩

end Oath.Ground.Ledger
