module

public import PathPrinting.Reserved
public import PathPrinting.Regular

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {r L : ℕ} {C : Q.Calls r L} {σ : Q.Seeds} {a b : Q.Control r L}
  {out : List V} {ts : List (ℕ × V)}

/-- Every successful descent sets aside enough credit for all the
returns to this frame. Crossings spend credit without charging a new
entry, even when the next entry will be rejected. -/
theorem step_load (c : V → ℕ) (step : C.step a = some (b,out))
    (stay : (Q.graph σ a.pin (a.frames.length-1)).Reachable a.pin b.pin) :
    C.queryLoad σ c a + reserve σ c b.pin b.frames ≤
      ((observe a).map (fee σ c)).sum + reserve σ c a.pin a.frames := by
  rcases a with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    simp only [Calls.step] at step
    split at step
    · cases step
      have h := C.entry_fee σ c s A x 0 (Nat.zero_le _)
      simp only [observe,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact add_le_add_left (by simpa using h) _
    · split at step
      · split at step
        next hw =>
          cases step
          have h := C.entry_fee σ c s A x _ hw.2
          simp only [observe,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,reserve]
          linarith
        next => contradiction
      · contradiction
  | back =>
    rcases s with _ | ⟨_ | _ | n,t⟩
    · contradiction
    · contradiction
    · cases step
      simp only [queryLoad,reserve,observe,List.map_nil,List.sum_nil,zero_add]
      exact le_add_of_nonneg_right (by have := bill_nonneg σ c x t; positivity)
    · simp only [Calls.step,Option.map_eq_some_iff] at step
      obtain ⟨e,_,he⟩ := step
      cases he
      have hs : (Q.graph σ x t.length).Reachable x e.2 := stay
      simp only [queryLoad,observe,List.map_nil,List.sum_nil,zero_add,reserve,
        ← reserve_move σ c t hs,← bill_move σ c t hs]
      push_cast
      unfold bill
      linarith [baseAt_nonneg σ c x t.length,baseAt_nonneg σ c x (latest t)]

theorem Regular.load (h : C.Regular σ a b out ts) (c : V → ℕ) :
    C.totalLoad σ c a b ts + reserve σ c b.pin b.frames ≤
      ((C.logRows a b ts).map (fee σ c)).sum + reserve σ c a.pin a.frames := by
  induction h with
  | done a => simp [totalLoad,logRows,duration,trace]
  | more step _ stay rest ih =>
    have hstep := step_load c step stay
    simp only [totalLoad,logRows,rest.run.trace_more step,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.map_append,List.sum_append] at ih ⊢
    linarith

end PathPrinting.Forest.CutPlan.Calls
