import OathKernel.Job

/- The fixed-width consumer check. The last body is a slice of the input
   pin. The expression dictionary and source links follow that slice. -/
namespace OathKernel.JobAdapter
open GraphCheck
set_option backward.match.sparseCases false
set_option maxHeartbeats 1200000

variable {pin proof bs rest : Bytes} {budget : Nat} {e : Evidence}

theorem rows_read {n : Nat} {rs : List Row}
    (h : many takeRow n bs = some (rs,rest)) :
    rs.length = n ∧ Small rs ∧ bs = body rs ++ rest := by
  suffices ∀ rev : List Row, repeatRead takeRow n rev bs = some (rs,rest) →
      ∃ xs, rs = rev.reverse ++ xs ∧ xs.length = n ∧ Small xs ∧ bs = body xs ++ rest by
    obtain ⟨xs,rfl,len,sm,wire⟩ := this [] h
    exact ⟨len,sm,wire⟩
  clear h
  induction n generalizing bs with
  | zero =>
    intro rev h
    cases h
    exact ⟨[],(List.append_nil _).symm,rfl,(fun _ h => nomatch h),rfl⟩
  | succ n ih =>
    intro rev h
    rw [repeatRead] at h
    split at h
    · contradiction
    next row tail eq =>
      obtain ⟨xs,acc,len,sm,wire⟩ := ih _ h
      iterate 13 (cases bs <;> first | contradiction | rename_i _ bs)
      cases eq
      refine ⟨_::xs,by rw [acc,List.reverse_cons,List.append_assoc,List.singleton_append],
        congrArg Nat.succ len,?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|mem
        · exact packed_small ..
        exact sm _ mem
      change _ = (pack _ ++ body xs) ++ rest
      rw [repack,List.append_assoc,← wire]
      rfl

-- Locate the *last* item, keeping its actual initial and final cursors.
-- No byte search: another frame may have the very same body.
theorem last_read {α σ : Type} {get : σ → Option (α × σ)} {n : Nat}
    {s t : σ} {xs : List α} {x : α} (bytes : σ → Bytes)
    (suffix : ∀ {s a t}, get s = some (a,t) → bytes t <:+ bytes s)
    (h : many get n s = some (xs,t)) (last : xs.reverse.head? = some x) :
    ∃ u, bytes u <:+ bytes s ∧ get u = some (x,t) := by
  suffices ∀ (rev : List α), repeatRead get n rev s = some (xs,t) →
      (∃ u, bytes u <:+ bytes s ∧ get u = some (x,t)) ∨
        (s = t ∧ rev.head? = some x) by
    rcases this [] h with answer|⟨_,bad⟩
    · exact answer
    contradiction
  clear h
  induction n generalizing s with
  | zero =>
    intro rev h
    cases h
    exact .inr ⟨rfl,by rw [List.reverse_reverse] at last; exact last⟩
  | succ n ih =>
    intro rev h
    rw [repeatRead] at h
    split at h
    · contradiction
    next a u eq =>
      rcases ih _ h with ⟨v,p,found⟩|⟨rfl,same⟩
      · exact .inl ⟨v,p.trans (suffix eq),found⟩
      cases same
      exact .inl ⟨_,⟨[],rfl⟩,eq⟩

theorem many_suffix {α σ : Type} {get : σ → Option (α × σ)} {n : Nat}
    {s t : σ} {xs : List α} (bytes : σ → Bytes)
    (suffix : ∀ {s a t}, get s = some (a,t) → bytes t <:+ bytes s)
    (h : many get n s = some (xs,t)) : bytes t <:+ bytes s := by
  unfold many at h
  generalize ([] : List α) = rev at h
  induction n generalizing s rev with
  | zero => cases h; exact ⟨[],rfl⟩
  | succ n ih =>
    rw [repeatRead] at h
    split at h
    · contradiction
    next a u eq => exact (ih _ h).trans (suffix eq)

theorem many_length {α σ : Type} {get : σ → Option (α × σ)} {n : Nat}
    {s t : σ} {xs : List α} (h : many get n s = some (xs,t)) : xs.length = n := by
  suffices ∀ rev, repeatRead get n rev s = some (xs,t) → xs.length = n + rev.length from
    this [] h
  clear h
  induction n generalizing s with
  | zero => intro rev h; cases h; rw [List.length_reverse,Nat.zero_add]
  | succ n ih =>
    intro rev h
    rw [repeatRead] at h
    split at h
    · contradiction
    rw [ih _ h,List.length_cons,Nat.succ_add,← Nat.add_assoc]

theorem word_suffix {a : Nat} (h : take16 bs = some (a,rest)) : rest <:+ bs := by
  cases bs with
  | nil => contradiction
  | cons l bs =>
    cases bs with
    | nil => contradiction
    | cons r bs => cases h; exact ⟨[l,r],rfl⟩

theorem ids_suffix {tags : Array UInt8} {n : Nat} {s t : MapCursor}
    (h : Assignment tags n s t) : t.rest <:+ s.rest := by
  induction h with
  | done => exact ⟨[],rfl⟩
  | fresh _ _ ih => exact ih
  | old _ eq _ _ ih =>
    rw [eq]
    exact ih.trans ⟨[_,_,_,_],rfl⟩

theorem word_read {a : Nat} (h : take16 bs = some (a,rest)) : bs = low a :: high a :: rest := by
  cases bs with
  | nil => contradiction
  | cons l bs =>
    cases bs with
    | nil => contradiction
    | cons r bs => cases h; rw [low_word,high_word]

def counts (p u g : Nat) : Bytes := [low p,high p,low u,high u,low g,high g]

def Span (pin : Bytes) (f : Frame) (rest : Bytes) :=
  Small f.publicRows ∧ ∃ before tail base u g ids links,
    pin = before ++ (counts f.publicRows.length u g ++ statement f.publicRows ++ tail) ∧
      readMap base u tail = some ids ∧ ids.ids = f.names ∧
      many take16 g ids.rest = some (links,rest) ∧ links.toArray = f.sources ∧
      f.publicRows.length = u + g + 1

theorem frame_read {s t : Cursor} {f : Frame} (h : takeFrame s = some (f,t)) :
    t.2 <:+ s.2 ∧ Span s.2 f t.2 := by
  unfold takeFrame at h
  obtain ⟨⟨⟨p,u,g⟩,rows⟩,header,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rs,tail⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ids,map,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨links,last⟩,endLinks,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨len,sm,wire⟩ := rows_read read
  obtain ⟨tags,more,splitMap,_,_,assigned,_⟩ := readMap_ok map
  have suffix : last <:+ tail :=
    ((many_suffix id word_suffix endLinks).trans (ids_suffix assigned)).trans ⟨tags,splitMap.symm⟩
  unfold frameHeader at header
  obtain ⟨⟨_,b⟩,one,header⟩ := Option.bind_eq_some_iff.mp header
  obtain ⟨⟨_,c⟩,two,header⟩ := Option.bind_eq_some_iff.mp header
  obtain ⟨⟨_,d⟩,three,header⟩ := Option.bind_eq_some_iff.mp header
  dsimp only at header
  split at header
  · contradiction
  next good =>
    cases d with
    | nil => contradiction
    | cons a d =>
      by_cases ha : a = 83
      case neg => simp [ha] at header
      subst a
      cases d with
      | nil => contradiction
      | cons b d =>
      by_cases hb : b = 2
      case neg => simp [hb] at header
      subst b
      cases header
      rw [word_read one,word_read two,word_read three,wire]
      refine ⟨suffix.trans ⟨counts p u g ++ statement rs,by rw [List.append_assoc]; rfl⟩,
        sm,[],tail,_,_,_,_,_,?_,map,rfl,endLinks,rfl,?_⟩
      · dsimp only; rw [len]; rfl
      exact len.trans (Decidable.of_not_not (fun bad => good (.inl bad))).symm

theorem part_read {s t : Cursor} {p : Part} (h : takePart s = some (p,t)) :
    t.2 <:+ s.2 ∧ ∀ f, p.frames.reverse.head? = some f → Span s.2 f t.2 := by
  unfold takePart at h
  obtain ⟨⟨⟨_,_⟩,bs⟩,header,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,left⟩,deps,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,frames,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold partHeader at header
  obtain ⟨⟨_,_⟩,one,header⟩ := Option.bind_eq_some_iff.mp header
  obtain ⟨⟨_,_⟩,two,header⟩ := Option.bind_eq_some_iff.mp header
  dsimp only at header
  split at header
  · contradiction
  cases header
  have pre := (many_suffix id word_suffix deps).trans ((word_suffix two).trans (word_suffix one))
  refine ⟨(many_suffix Prod.snd (fun h => (frame_read h).1) frames).trans pre,?_⟩
  intro f last
  obtain ⟨_,pos,h⟩ := last_read Prod.snd (fun h => (frame_read h).1) frames last
  obtain ⟨a,eq⟩ := pos.trans pre
  obtain ⟨sm,b,tail,base,u,g,ids,links,wire,after⟩ := (frame_read h).2
  exact ⟨sm,a ++ b,tail,base,u,g,ids,links,by rw [← eq,wire,List.append_assoc a b],after⟩

theorem unsnoc {α : Type} {xs : List α} (ne : xs ≠ []) : ∃ ys x, xs = ys ++ [x] := by
  cases eq : xs.reverse with
  | nil => exact (ne (by rw [← List.reverse_reverse xs,eq]; rfl)).elim
  | cons a l => exact ⟨l.reverse,a,by rw [← List.reverse_reverse xs,eq,List.reverse_cons]⟩

theorem net_end {net : Net} {x : Vertex} (h : net[net.size-1]? = some x) :
    ∃ ys, net.toList = ys ++ [x] := by
  have ne : net.toList ≠ [] := by
    intro eq
    have len : net.size = 0 := by rw [← Array.length_toList,eq]; rfl
    have lt := (Array.getElem?_eq_some_iff.mp h).1
    rw [len] at lt
    contradiction
  obtain ⟨ys,y,eq⟩ := unsnoc ne
  have p : net = ys.toArray.push y := Array.toList_inj.mp (by rw [Array.toList_push,List.toList_toArray,eq])
  rw [p,Array.size_push,Nat.add_sub_cancel,Array.getElem?_push_size] at h
  exact ⟨ys,by rw [← Option.some.inj h,eq]⟩

theorem root_span (h : checkGraph budget pin proof = some e) : Span pin e.last.frame [] := by
  have d := graph_decode h
  have ok := checkPlan_sound d.accepted
  obtain ⟨ys,last⟩ := net_end d.last
  have frame : (flatten e.plan.parts).reverse.head? = some e.last.frame := by
    change e.state.batch.reg.net.toList = _ at last
    rw [← ok.publicFrames,last,List.map_append,List.reverse_append]
    rfl
  have layoutOk := d.publicPlan
  unfold layout at layoutOk
  obtain ⟨⟨_,bs⟩,header,layoutOk⟩ := Option.bind_eq_some_iff.mp layoutOk
  obtain ⟨⟨ps,t⟩,parts,layoutOk⟩ := Option.bind_eq_some_iff.mp layoutOk
  dsimp only at layoutOk
  split at layoutOk
  next done =>
    have same := congrArg Plan.parts (Option.some.inj layoutOk)
    change ps = e.plan.parts at same
    rw [← same] at frame
    obtain ⟨xs,p,hp⟩ := unsnoc (xs := ps) (by intro eq; rw [eq] at frame; contradiction)
    have endp : ps.reverse.head? = some p := by rw [hp,List.reverse_append]; rfl
    obtain ⟨u,pos,read⟩ := last_read Prod.snd (fun h => (part_read h).1) parts endp
    have ne : p.frames ≠ [] := by
      unfold takePart at read
      obtain ⟨⟨⟨_,n⟩,_⟩,hd,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨_,_⟩,_,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨fs,_⟩,run,read⟩ := Option.bind_eq_some_iff.mp read
      cases read
      unfold partHeader at hd
      obtain ⟨⟨_,_⟩,_,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨⟨_,_⟩,_,hd⟩ := Option.bind_eq_some_iff.mp hd
      dsimp only at hd
      split at hd
      · contradiction
      next good =>
        cases hd
        exact fun eq => good (.inr (.inl ((many_length run).symm.trans (congrArg List.length eq))))
    obtain ⟨fs,f,eq⟩ := unsnoc ne
    simp only [hp,flatten,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      eq,List.reverse_append] at frame
    have found := (part_read read).2 e.last.frame (by rw [eq,List.reverse_append]; exact frame)
    rw [List.isEmpty_iff.mp done] at found
    obtain ⟨sm,b,tail,base,u,g,ids,links,wire,after⟩ := found
    have head : bs <:+ pin := by
      unfold pinHeader at header
      cases pin with
      | nil => contradiction
      | cons a pin =>
        by_cases ha : a = 71
        case neg => simp [ha] at header
        subst a
        cases pin with
        | nil => contradiction
        | cons b pin =>
        by_cases hb : b = 3
        case neg => simp [hb] at header
        subst b
        dsimp only at header
        obtain ⟨⟨_,_⟩,r,header⟩ := Option.bind_eq_some_iff.mp header
        dsimp only at header
        split at header
        · contradiction
        cases header
        exact (word_suffix r).trans ⟨[71,3],rfl⟩
    obtain ⟨a,eq⟩ := pos.trans head
    exact ⟨sm,a ++ b,tail,base,u,g,ids,links,by rw [← eq,wire,List.append_assoc a b],after⟩
  contradiction

theorem Span.slice {f : Frame} (h : Span pin f []) :
    ∃ pp u g, (pin.drop pp).take 8 = counts f.publicRows.length u g ++ [83,2] ∧
      (pin.drop (pp+8)).take (13 * f.publicRows.length) = body f.publicRows ∧
      (pin.drop (pp+6)).take (2 + 13 * f.publicRows.length) = statement f.publicRows := by
  obtain ⟨_,pre,tail,_,u,g,_,_,eq,_⟩ := h
  refine ⟨pre.length,u,g,?_⟩
  rw [eq,← List.drop_drop,← List.drop_drop,List.drop_left,← statement_length,← body_length]
  exact ⟨rfl,List.take_left (l₁ := body f.publicRows) (l₂ := tail),
    List.take_left (l₁ := statement f.publicRows) (l₂ := tail)⟩

theorem body_injective {a b : List Row} (ha : Small a) (hb : Small b)
    (same : body a = body b) : a = b := by
  have left := scan_complete ha []
  rw [same,scan_complete hb] at left
  exact (Option.some.inj left).symm

structure ByteJob where
  expected : Subject
  consumerPin : Bytes
  root : Bytes

def describe (j : Job S) : ByteJob := ⟨j.expected,j.consumerPin,body j.root⟩

-- The replay's public rows repack to exactly pin[start..end], by root_span
-- and Span.slice. Equality with this body excludes the two envelope octets.
def checkJob (b : ByteJob) (actual : Subject) (budget : Nat) (pin proof : Bytes)
    (permit : Leaf → Bool) : Option Evidence := do
  if byteCap < pin.length ∨ pin ≠ b.consumerPin ∨ actual ≠ b.expected then none else
    let e ← checkGraph budget pin proof
    if body e.last.frame.publicRows = b.root ∧ e.residual.all permit then some e else none

-- At the final frame cursor pp, the Blood slice starts after the three
-- counts and the S 02 envelope and ends before the descriptor bitmap.
theorem check_job_offsets (checked : checkGraph budget pin proof = some e) :
    ∃ pp u g, (pin.drop pp).take 8 = counts e.last.frame.publicRows.length u g ++ [83,2] ∧
      ∀ b actual permit, checkJob b actual budget pin proof permit = some e ↔
        pin = b.consumerPin ∧ actual = b.expected ∧
        (pin.drop (pp+8)).take (13 * e.last.frame.publicRows.length) = b.root ∧
        e.residual.all permit = true := by
  obtain ⟨pp,u,g,header,rows,_⟩ := (root_span checked).slice
  refine ⟨pp,u,g,header,?_⟩
  intro b actual permit
  have room := Nat.le_trans (Nat.le_add_right ..) (graph_decode checked).lengths
  rw [rows,checkJob]
  split
  next bad =>
    refine ⟨fun h => by contradiction,fun ⟨pinEq,subject,_⟩ => ?_⟩
    rcases bad with huge|wrong|wrong
    · exact (Nat.not_lt.mpr room huge).elim
    · exact (wrong pinEq).elim
    exact (wrong subject).elim
  next good =>
    rw [checked]
    change (if body e.last.frame.publicRows = b.root ∧ e.residual.all permit then some e else none) = _ ↔ _
    split
    next ok =>
      exact ⟨fun _ => ⟨Decidable.of_not_not (fun bad => good (.inr (.inl bad))),
        Decidable.of_not_not (fun bad => good (.inr (.inr bad))),ok⟩,fun _ => rfl⟩
    next fail => exact ⟨fun h => by contradiction,fun h => (fail h.2.2).elim⟩

theorem check_job_correspondence {S : Type} {j : Job S} {actual : Subject}
    {permit : Leaf → Bool} (fit : Small j.root) (sites : ∀ l, permit l = true ↔ j.permitted l) :
    checkJob (describe j) actual budget pin proof permit = some e ↔
      checkGraph budget pin proof = some e ∧ Job.ExactBinding j actual pin e ∧
        (∀ l ∈ e.residual, j.permitted l) := by
  constructor
  · intro h
    unfold checkJob at h
    split at h
    · contradiction
    next ok =>
      obtain ⟨v,replay,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next checks =>
        cases h
        exact ⟨replay,⟨Decidable.of_not_not (fun bad => ok (.inr (.inr bad))),
          Decidable.of_not_not (fun bad => ok (.inr (.inl bad))),
          body_injective (root_span replay).1 fit checks.1⟩,
          fun l mem => (sites l).mp (List.all_eq_true.mp checks.2 l mem)⟩
      contradiction
  rintro ⟨checked,bound,allowed⟩
  have room := Nat.le_trans (Nat.le_add_right ..) (graph_decode checked).lengths
  have permits := List.all_eq_true.mpr (fun l mem => (sites l).mpr (allowed l mem))
  unfold checkJob
  rw [ite_eq_right (by
    rintro (tooBig|other|other)
    · exact Nat.not_lt.mpr room tooBig
    · exact other bound.statement
    exact other bound.subject),checked]
  change (if body e.last.frame.publicRows = body j.root ∧ e.residual.all permit then some e else none) = _
  exact ite_eq_left ⟨congrArg body bound.root,permits⟩

end OathKernel.JobAdapter
