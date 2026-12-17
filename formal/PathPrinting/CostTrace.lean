module

public import PathPrinting.Journal
public import PathPrinting.WalkTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Calls

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (C : Q.Calls r L)

/-- Read-only observations of the deterministic steps of `drive`. The
controller never stores this list. The last, unprocessed state is absent. -/
def trace : ℕ → Q.Control r L → List (Q.Control r L)
  | 0, _ => []
  | n+1, a => match C.step a with
    | none => []
    | some (b,_) => a :: trace n b

def duration (a b : Q.Control r L) (ts : List (ℕ × V)) :=
  2*ts.length + potential a - potential b

def observe : Q.Control r L → List (Row V r L)
  | ⟨.enter,s,_,x⟩ => [(s,x)]
  | ⟨.back,_,_,_⟩ => []

def logRows (a b : Q.Control r L) (ts : List (ℕ × V)) :=
  (C.trace (duration a b ts) a).flatMap observe

variable {C} {a b d : Q.Control r L} {out head : List V} {ts : List (ℕ × V)}

theorem Run.trace_more (h : C.Run b d out ts) (step : C.step a = some (b,head)) :
    C.trace (duration a d (a.visit ++ ts)) a = a :: C.trace (duration b d ts) b := by
  have ht := C.step_ticks step
  obtain ⟨_,_,hn⟩ := h.ticks C
  have he : duration a d (a.visit ++ ts) = duration b d ts + 1 := by
    simp only [duration,List.length_append]
    omega
  rw [he,trace,step]

theorem Run.trace_length (h : C.Run a b out ts) :
    (C.trace (duration a b ts) a).length + potential b = 2*ts.length + potential a := by
  induction h with
  | done a => simp [duration,trace]
  | more step rest ih =>
    rw [rest.trace_more step,List.length_cons,List.length_append]
    have ht := C.step_ticks step
    omega

end PathPrinting.Forest.CutPlan.Calls
