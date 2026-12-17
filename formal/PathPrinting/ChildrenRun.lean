module

public import PathPrinting.Remainder
public import PathPrinting.VisitJoin
public import PathPrinting.Advance
public import PathPrinting.Regular

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {C : Q.Calls r L} {ok : V → Stack r L → Prop}
  {x y a b : V}

/-- Enter at the first vertex, with that vertex already printed. Return
at the last, restoring the caller's frames and array. The list of visits
is evidence about the run; neither it nor `p` is an input to `step`. -/
def Returns (C : Q.Calls r L) (σ : Q.Seeds) (s : Stack r L) (p : G.Walk x y) : Prop :=
  ∃ ts, C.Regular σ ⟨.enter,s,Q.stamps σ x s.length,x⟩ ⟨.back,s,Q.stamps σ x s.length,y⟩
    p.support.tail ts ∧ Q.Visits σ s.length p ts

private theorem run_one (h : C.Exact σ ok)
    (s : Stack r L) (hi : s.length < Q.m) (p : G.Walk x y)
    (hp : Q.Interval σ s.length p) (hok : ok x s)
    (child : ∀ (t : Stack r L), t.length = s.length+1 → ∀ {u v} (q : G.Walk u v),
      Q.Interval σ t.length q → ok u t → C.Returns σ t q)
    (w : G.Walk a b) (hw : w.IsSubwalk p) (hc : Q.Interval σ (s.length+1) w)
    (n : ℕ) (hn : n ≤ Q.L*Q.N^16) :
    let t := (⟨n+1,C.code s (Q.stamps σ x s.length) x⟩ : Frame r L) :: s
    let A := Q.stamps σ x (s.length+1)
    ∃ ts, C.Regular σ ⟨.enter,t,A,a⟩ ⟨.back,t,A,b⟩ w.support.tail ts ∧
      Q.Visits σ (s.length+1) w ts := by
  intro t A
  have ha := hw.support_subset w.start_mem_support
  have hg : ok a t := h.extend s p hp hok hi a ha _ (by omega) (by omega)
  have he := child t rfl w hc hg
  unfold Returns at he
  change ∃ ts, C.Regular σ ⟨.enter,t,Q.stamps σ a (s.length+1),a⟩
    ⟨.back,t,Q.stamps σ a (s.length+1),b⟩ w.support.tail ts ∧
      Q.Visits σ (s.length+1) w ts at he
  rw [← (hp.subgraph ha).2] at he
  exact he

/-- Induction on the number of cuts in the remaining suffix. The active
child is included in the counter. When no cut remains, pop just once. -/
theorem Exact.children (h : C.Exact σ ok) (hQ : Q.Valid)
    (s : Stack r L) (hi : s.length < Q.m) (p : G.Walk x y)
    (hp : Q.Interval σ s.length p) (hok : ok x s)
    (child : ∀ (t : Stack r L), t.length = s.length+1 → ∀ {u v} (q : G.Walk u v),
      Q.Interval σ t.length q → ok u t → C.Returns σ t q)
    (n : ℕ) (w : G.Walk a y) (hw : w.IsSubwalk p)
    (hall : Q.Whole (Q.graph σ x (s.length+1)) w)
    (hn : (w.edges.filter (outside (Q.graph σ x (s.length+1)))).length = n)
    (hb : n ≤ Q.L*Q.N^16) :
    ∃ ts, C.Regular σ ⟨.enter,⟨n+1,C.code s (Q.stamps σ x s.length) x⟩ :: s,
      Q.stamps σ x (s.length+1),a⟩ ⟨.back,s,Q.stamps σ x s.length,y⟩
      w.support.tail ts ∧ Q.Visits σ (s.length+1) w ts := by
  let J := Q.graph σ x (s.length+1)
  have hJ : J ≤ G := G.deleteEdges_le _
  let A := Q.stamps σ x (s.length+1)
  let tag := C.code s (Q.stamps σ x s.length) x
  induction n generalizing a with
  | zero =>
    have hpath := Walk.isPath_of_isSubwalk (hw.trans hp.sub) hQ.path
    have hy := (scan_inside hQ.forest hJ w hpath).mp (no_cuts.mp hn)
    obtain ⟨ts,hr,ht⟩ := run_one h s hi p hp hok child w hw (hp.child hQ hw hall hy) 0 hb
    have hpop : C.step ⟨.back,⟨1,tag⟩ :: s,A,y⟩ =
        some (⟨.back,s,Q.stamps σ x s.length,y⟩,[]) := by
      simp [step,A,Q.rewind_stamps σ x (Nat.le_succ s.length)]
    refine ⟨ts,?_,ht⟩
    simpa only [Control.visit,List.nil_append,List.append_nil] using
      hr.then_run (.more hpop (hp.subgraph p.end_mem_support).2 Reachable.rfl (.done _))
  | succ n ih =>
    have hpath := Walk.isPath_of_isSubwalk (hw.trans hp.sub) hQ.path
    obtain ⟨⟨u,v⟩,he⟩ := Option.ne_none_iff_exists'.mp
      (show scan (outside J) w ≠ none from fun h0 => by
        have hzero := no_cuts.mpr h0
        unfold J at hzero
        omega)
    have hx := exit_of_scan hQ.forest hJ w hpath he
    obtain ⟨l,q,_,rfl⟩ := hx.split hQ.forest hJ w hpath
    have hl : l.IsSubwalk p := (Walk.isSubwalk_of_append_left rfl).trans hw
    have htail : (Walk.cons hx.edge q).IsSubwalk p :=
      (Walk.isSubwalk_of_append_right rfl).trans hw
    have hq := (q.isSubwalk_cons hx.edge).trans htail
    have hout := hx.catches le_rfl
    have sep := split_separates hQ.forest hJ l hx.edge q hpath hout
    obtain ⟨left,right⟩ := hall.cut sep
    have hc := hp.child hQ hl left hx.near
    obtain ⟨ts,hr,ht⟩ := run_one h s hi p hp hok child l hl hc (n+1) hb
    have hn' := Nat.succ.inj ((split_count hQ.forest hJ l hx.edge q hpath hx.near hout).symm.trans hn)
    obtain ⟨us,hg,hv⟩ := ih q hq right hn' (by omega)
    have hcros : C.step ⟨.back,⟨n+2,tag⟩ :: s,A,u⟩ =
        some (⟨.enter,⟨n+1,tag⟩ :: s,A,v⟩,[v]) := by
      simp [step,A,h.advance hQ s hi p hp hok hx.edge q htail hout]
    have hu := hl.support_subset l.end_mem_support
    have hxu := ((hp.support u).mp hu).2
    have hxv := ((hp.support v).mp (hq.support_subset q.start_mem_support)).2
    have huv : (Q.graph σ u s.length).Reachable u v := by
      rw [← Q.graph_eq σ _ hxu]
      exact hxu.symm.trans hxv
    refine ⟨ts ++ us,?_,ht.join hv hx.edge ?_⟩
    · have hhead : v :: q.support.tail = q.support := by cases q <;> simp
      simpa only [Control.visit,List.nil_append,Walk.tail_support_append,Walk.support_cons,
        List.tail_cons,List.cons_append,hhead] using
        hr.then_run (.more hcros (hp.subgraph hu).2 huv hg)
    · intro z hz t ht'
      rw [← (hp.subgraph (hl.support_subset hz)).1]
      exact sep z hz t ht'

end PathPrinting.Forest.CutPlan.Calls
