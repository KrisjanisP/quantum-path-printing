module

public import PathPrinting.ExecutionLog

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  {C : Q.Calls r L} {σ : Q.Seeds}

def Calls.Past (C : Q.Calls r L) (σ : Q.Seeds) (rows : List (Row V r L)) : Prop :=
  ∀ i : Fin rows.length, C.Spine σ (rows.take i.val) (rows.get i).2 (rows.get i).1

private theorem Calls.past_observe {a : Q.Control r L} {rows : List (Row V r L)}
    (hp : C.Past σ rows) (hs : C.Spine σ rows a.pin a.frames) :
    C.Past σ (rows ++ observe a) := by
  rcases a with ⟨phase,s,A,x⟩
  cases phase with
  | back => simpa [observe] using hp
  | enter =>
    intro i
    by_cases h : i.val < rows.length
    · have h' := hp ⟨i.val,h⟩
      change C.Spine σ ((rows ++ [(s,x)]).take i.val)
        (rows ++ [(s,x)])[i.val].2 (rows ++ [(s,x)])[i.val].1
      simpa only [List.take_append_of_le_length (Nat.le_of_lt h),
        List.get_eq_getElem, List.getElem_append_left h] using h'
    · have hi : i.val = rows.length := by
        have := i.isLt
        simp [observe] at this
        omega
      have he : i = ⟨rows.length, by simp [observe]⟩ := Fin.ext hi
      subst i
      simpa [observe] using hs

theorem Calls.Regular.past {a b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}
    (h : C.Regular σ a b out ts) {rows : List (Row V r L)}
    (hp : C.Past σ rows) (hr : C.Recorded σ rows)
    (hs : C.Spine σ rows a.pin a.frames) : C.Past σ (rows ++ C.logRows a b ts) := by
  induction h generalizing rows with
  | done a => simpa [Calls.logRows, Calls.duration, Calls.trace] using hp
  | @more a b d out head ts step aligned stay rest ih =>
    have hp' := Calls.past_observe hp hs
    obtain ⟨_,hr',hs'⟩ := (Calls.Regular.more step aligned stay (.done _)).history hr hs
    have hlog : C.logRows a b (a.visit ++ []) = observe a := by
      unfold Calls.logRows
      rw [(Calls.Run.done b).trace_more step]
      simp [Calls.duration, Calls.trace]
    rw [hlog] at hr' hs'
    simp only [Calls.logRows, Calls.Run.trace_more rest.run step, List.flatMap_cons]
    simpa only [Calls.logRows, List.append_assoc] using ih hp' hr' hs'

theorem Calls.Spine.positive {rows : List (Row V r L)} {x : V} {s : Stack r L}
    (h : C.Spine σ rows x s) : ∀ f ∈ s, 0 < f.remaining := by
  induction h with
  | nil => simp
  | cons _ _ _ lo _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact lo
    · exact ih f hf

theorem Journal.earlier [Fintype V] {rows : List (Row V r L)}
    (j : Journal σ rows) (past : C.Past σ rows)
    {tag : Fin rows.length → Option (Direction.Code r L)}
    {par : Fin rows.length → Option (Fin rows.length)}
    (hl : j.entries.Lineage (fun i => (rows.get i).1) tag par)
    (i v : Fin rows.length) (hv : par i = some v) : v < i := by
  classical
  have hs := past i
  obtain ⟨hvi,rem,hstack⟩ := hl.step i v hv
  cases he : rows.get i with
  | mk s x =>
    rw [he] at hs hstack
    cases hs with
    | nil => simp at hstack
    | @cons u z s n prev mem near lo hi =>
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp mem
      let w : Fin rows.length := ⟨k.val, by
        have := k.isLt
        simp only [List.length_take] at this
        omega⟩
      have hw : rows.get w = (s,u) := by
        simpa [w, List.get_eq_getElem] using hk
      have hlt : w < i := by
        have := k.isLt
        simp only [List.length_take] at this
        change k.val < i.val
        omega
      have hlevel : j.entries.level v = j.entries.level w := by
        apply Fin.ext
        have hdv := hl.depth v
        have hdw := hl.depth w
        rw [hw] at hdw
        simp only at hdw
        have : s.length = (rows.get v).1.length := by
          injection hstack with hhead htail
          simpa using congrArg List.length htail
        omega
      have hreach : (j.entries.net v).Reachable (j.entries.pin v) (j.entries.pin w) := by
        have hvi' : (j.entries.net v).Reachable (j.entries.pin v) x := by
          change (j.entries.net v).Reachable (j.entries.pin v) (rows.get i).2 at hvi
          rw [he] at hvi
          exact hvi
        have hwi : (j.entries.net w).Reachable (j.entries.pin w) x := by
          change (Q.graph σ (rows.get w).2 (rows.get w).1.length).Reachable
            (rows.get w).2 x
          rw [hw]
          exact near
        have eq := Q.graph_eq σ _ hvi'
        have eq' := Q.graph_eq σ _ hwi
        have hn : j.entries.net w = j.entries.net v := by
          unfold Entries.net
          rw [← hlevel] at eq' ⊢
          exact eq'.trans eq.symm
        rw [hn] at hwi
        exact hvi'.trans hwi.symm
      have hvw := j.entries.unique v w hlevel hreach
      simpa [hvw] using hlt

open Hash Direction

/-- In the actual prefix, both the parent and the decoding checkpoint
are earlier processed rows. In particular no leaf completion can serve
as a direction argument for an earlier call. -/
theorem Answers.Correct.chronology [Fintype V] {R : Answers V r L} {f : V ↪ Bits r}
    {c : V → ℕ} {τ : Fin L → Seed r} {B m : ℕ} {write : Bool}
    {b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}
    (hR : R.Correct σ f c τ)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    let C := R.calls σ f
    let rows := C.logRows (Q.start r L) b ts
    (∀ a ∈ b.frames, 0 < a.remaining) ∧ C.Past σ rows ∧
      ∃ (j : Journal σ rows) (p : Fin rows.length → Option (Fin rows.length))
        (D : j.entries.Archive c p f τ),
        (∀ i, D.tag i = C.choiceAt σ (rows.get i)) ∧
        (∀ i v, D.par i = some v → v < i) ∧ (∀ i v, p i = some v → v < i) := by
  intro C rows
  obtain ⟨_,_,⟨_,reg⟩,_,_,_,sp,_⟩ := hR.journal hQ hr hs hm hc ht h
  have past : C.Past σ rows := reg.past (rows := []) (fun i => Fin.elim0 i)
    (by simp [Calls.Recorded]) (.nil _)
  obtain ⟨_,_,j,p,D,_,_,hl,hcode,_⟩ := hR.archive hQ hr hs hm hc ht h
  have before := j.earlier past hl
  refine ⟨sp.positive,past,j,p,D,hcode,before,?_⟩
  intro i v hp
  exact (D.links.inheritPtr.ancestor Fin.val before (fun i v => v < i)
    before (fun _ _ _ a b => lt_trans b a) i v hp).1

end PathPrinting.Forest.CutPlan
