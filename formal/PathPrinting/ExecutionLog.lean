module

public import PathPrinting.Ordered
public import PathPrinting.History
public import PathPrinting.Book
public import PathPrinting.RunArchive
public import PathPrinting.GuardTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  {C : Q.Calls r L} {a b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}

theorem Calls.Run.depth (h : C.Run a b out ts) (ha : a.frames.length ≤ Q.m) :
    b.frames.length ≤ Q.m := by
  induction h with
  | done => exact ha
  | @more a b d out head ts step _ ih =>
    apply ih
    rcases a with ⟨phase,s,A,x⟩
    change s.length ≤ Q.m at ha
    cases phase with
    | enter =>
      simp only [Calls.step] at step
      split at step
      · cases step; exact ha
      · split at step
        · rename_i hlt
          split at step
          · cases step; exact hlt
          · contradiction
        · contradiction
    | back =>
      rcases s with _ | ⟨_ | _ | n,t⟩
      · contradiction
      · contradiction
      · cases step; exact (Nat.le_succ _).trans ha
      · simp only [Calls.step,Option.map_eq_some_iff] at step
        obtain ⟨_,_,he⟩ := step
        cases he
        exact ha

variable [Fintype V] {σ : Q.Seeds} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {B m : ℕ} {write : Bool}

/-- Every prefix, including one ending just before a rejected entry, has
the recorded ancestor stack. Finite indices are the actual visit order,
and exclude the unprocessed end state. -/
theorem Answers.Correct.journal (hR : R.Correct σ f c τ)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    let C := R.calls σ f
    let rows := C.logRows (Q.start r L) b ts
    Aligned σ b ∧ b.frames.length ≤ Q.m ∧
      (∃ o, C.Regular σ (Q.start r L) b o ts) ∧ rows.map project = ts ∧
      Journal σ rows ∧ C.Recorded σ rows ∧ C.Spine σ rows b.pin b.frames ∧
      Calls.charge Q ts = m ∧ m ≤ B := by
  intro C rows
  obtain ⟨o,hraw,_,he,hb⟩ := h.erase (Nat.zero_le _)
  obtain ⟨_,_,full,_,_,hv,_⟩ := (hR.exact hQ hr hc ht).regular hQ hr hs hm
  obtain ⟨reg,hpre,hal⟩ := hraw.prefix full (by simp [stop,Calls.step]) rfl
  obtain ⟨hmap,hist,hsp⟩ := reg.history (rows := []) (by simp [Calls.Recorded]) (.nil _)
  refine ⟨hal,hraw.depth (Nat.zero_le _),⟨o,reg⟩,hmap,
    journal_of_prefix hv (by rw [show rows.map project = ts from hmap]; exact hpre),
    hist,hsp,?_,hb⟩
  simpa only [zero_add] using he.symm

/-- The checkpoint archive, stack codec premise and accounting counter
are obtained for the same prefix of the guarded controller. -/
theorem Answers.Correct.archive (hR : R.Correct σ f c τ)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    let C := R.calls σ f
    let rows := C.logRows (Q.start r L) b ts
    Aligned σ b ∧ b.frames.length ≤ Q.m ∧
    ∃ (j : Journal σ rows) (p : Fin rows.length → Option (Fin rows.length))
      (D : j.entries.Archive c p f τ),
      j.entries.counter = m ∧ m ≤ B ∧
      j.entries.Lineage (fun i => (rows.get i).1) D.tag D.par ∧
      (∀ i, D.tag i = C.choiceAt σ (rows.get i)) ∧
      (∀ i v, p i = some v → (j.entries.level v).val = latest (rows.get i).1) ∧
      (b.frames = [] ∨ ∃ i, D.Live i b.frames ∧ (j.entries.net i).Reachable (j.entries.pin i) b.pin) := by
  intro C rows
  obtain ⟨ha,hd,_,hmap,j,hist,hsp,hcost,hb⟩ := hR.journal hQ hr hs hm hc ht h
  obtain ⟨par,hl⟩ := j.lineage hist
  obtain ⟨p,D,hpar,htag,hp⟩ := j.archive hR hQ hr hc ht hist hl
  have hl' : j.entries.Lineage (fun i => (rows.get i).1) D.tag D.par := by
    rw [hpar,funext htag]
    exact hl
  refine ⟨ha,hd,j,p,D,?_,hb,hl',htag,hp,j.live D hl' htag hsp⟩
  rw [j.counter,hmap,hcost]

end PathPrinting.Forest.CutPlan
