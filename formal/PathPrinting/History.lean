module

public import PathPrinting.Spine
public import PathPrinting.CostTrace

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  {C : Q.Calls r L} {σ : Q.Seeds}

private theorem history_step {a b : Q.Control r L} {out : List V}
    (step : C.step a = some (b,out)) (aligned : Aligned σ a)
    (stay : (Q.graph σ a.pin (a.frames.length-1)).Reachable a.pin b.pin)
    {rows : List (Row V r L)} (hr : C.Recorded σ rows)
    (hs : C.Spine σ rows a.pin a.frames) :
    (observe a).map project = a.visit ∧ C.Recorded σ (rows ++ observe a) ∧
      C.Spine σ (rows ++ observe a) b.pin b.frames := by
  rcases a with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    let us : List (Row V r L) := [(s,x)]
    have hmono : rows ⊆ rows ++ us := List.subset_append_left rows us
    have hs' := hs.mono hmono
    have hrec : C.Recorded σ (rows ++ us) := by
      intro row hm
      rcases List.mem_append.mp hm with hm | hm
      · exact (hr row hm).mono hmono
      · simp [us] at hm
        subst row
        exact hs'
    refine ⟨rfl, hrec, ?_⟩
    simp only [Calls.step] at step
    split at step
    · cases step
      exact hs'
    · split at step
      · split at step
        next hbound =>
          cases step
          change C.Spine σ (rows ++ us) x
            (⟨(C.prepare s A x).2, C.code s A x⟩ :: s)
          have hA : A = Q.stamps σ x s.length := aligned
          rw [hA] at hbound
          rw [hA]
          exact .cons hs' (by simp [us]) Reachable.rfl hbound.1 hbound.2
        next => contradiction
      · contradiction
  | back =>
    refine ⟨rfl, by simpa [observe] using hr, ?_⟩
    simp only [observe,List.append_nil]
    cases s with
    | nil => simp [Calls.step] at step
    | cons f s =>
      rcases f with ⟨n, tag⟩
      cases n with
      | zero => simp [Calls.step] at step
      | succ n =>
        cases n with
        | zero =>
          simp only [Calls.step, Option.some.injEq, Prod.mk.injEq] at step
          obtain ⟨rfl, _⟩ := step
          exact hs.pop
        | succ n =>
          simp only [Calls.step] at step
          cases hc : C.cross s A x with
          | none => simp [hc] at step
          | some e =>
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at step
            obtain ⟨rfl, _⟩ := step
            exact hs.cross (by simpa using stay)

theorem Regular.history {a b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}
    (h : C.Regular σ a b out ts) {rows : List (Row V r L)}
    (hr : C.Recorded σ rows) (hs : C.Spine σ rows a.pin a.frames) :
    let us := C.logRows a b ts
    us.map project = ts ∧ C.Recorded σ (rows ++ us) ∧
      C.Spine σ (rows ++ us) b.pin b.frames := by
  induction h generalizing rows with
  | done a => simp [logRows,duration,trace,hr,hs]
  | more step aligned stay rest ih =>
    obtain ⟨he,hr',hs'⟩ := history_step step aligned stay hr hs
    have hg := ih hr' hs'
    simp only [logRows,rest.run.trace_more step,List.flatMap_cons,List.map_append,he]
    exact ⟨congrArg (_ ++ ·) hg.1,by simpa only [logRows,List.append_assoc] using hg.2⟩

end PathPrinting.Forest.CutPlan.Calls
