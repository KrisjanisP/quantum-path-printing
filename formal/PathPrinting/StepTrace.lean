module

public import PathPrinting.CostTrace
public import PathPrinting.GuardTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Calls

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  {C : Q.Calls r L} {a b d : Q.Control r L} {n m k B : ℕ} {write : Bool}
  {out head : List V} {ts us : List (ℕ × V)}

theorem Run.trace_append (h : C.Run a b out ts) (g : C.Run b d head us) :
    C.trace (duration a d (ts ++ us)) a =
      C.trace (duration a b ts) a ++ C.trace (duration b d us) b := by
  induction h with
  | done a => simp [duration,trace]
  | more step rest ih =>
    rw [List.append_assoc,(rest.then_run g).trace_more step,rest.trace_more step,
      List.cons_append,ih g]

theorem Guarded.append (h : C.Guarded B write a n b m out ts)
    (g : C.Guarded B write b m d k head us) :
    C.Guarded B write a n d k (out ++ head) (ts ++ us) := by
  induction h with
  | done => exact g
  | more step rest ih =>
    simpa only [List.append_assoc] using Guarded.more step (ih g)

theorem Guarded.snoc (h : C.Guarded B write a n b m out ts) (hn : n ≤ B)
    (step : C.guardStep B write b m = some (d,k,head)) :
    C.Guarded B write a n d k (out ++ head) (ts ++ b.visit) ∧
      C.trace (duration a d (ts ++ b.visit)) a = C.trace (duration a b ts) a ++ [b] := by
  have hg : C.Guarded B write b m d k head b.visit := by
    simpa only [List.append_nil] using Guarded.more step (Guarded.done d k)
  refine ⟨h.append hg,?_⟩
  obtain ⟨_,raw,_⟩ := h.erase hn
  simp only [guardStep] at step
  split at step
  · obtain ⟨⟨b',o⟩,hs,eq⟩ := Option.map_eq_some_iff.mp step
    cases eq
    have one : C.Run b b' o b.visit := by
      simpa only [List.append_nil] using Run.more hs (Run.done b')
    rw [raw.trace_append one]
    have ht := C.step_ticks hs
    have hd : duration b b' b.visit = 1 := by unfold duration; omega
    rw [hd,trace,hs]
    rfl
  · contradiction

end PathPrinting.Forest.CutPlan.Calls
