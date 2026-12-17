module

public import PathPrinting.BranchTick
public import PathPrinting.BranchSample

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)
    {t : ℕ}

def snapshot (o : I → A) (l : Log B t) : Frame I H C V :=
  (p.record l,unit (p.branch o t l))

theorem conditional (o : I → A) (l : Log B (t+1)) :
    p.weights o (t+1) l = p.weights o t (older l) *
      p.kernel o (p.record (older l)).1 (p.branch o t (older l)) (l 0) := by
  rw [weights_apply,weights_apply,p.kernel_mass]
  rfl

/-- The measured execution forgets everything except the current
controller, the emitted string and the normalized remaining state. -/
theorem run_eq (o : I → A) (t : ℕ) :
    p.run o t = (p.weights o t).map (p.snapshot o) := by
  induction t with
  | zero =>
    exact log_start p.start (p.weights o 0)
      (fun b => (p.beginAt b,unit (p.prepare b))) (fun _ => rfl)
  | succ t ih =>
    rw [run,ih,PMF.bind_map]
    let k (l : Log B t) := p.kernel o (p.record l).1 (p.branch o t l)
    let report (l : Log B t) (b : B) : Frame I H C V :=
      (p.advance (p.record l) b,
        unit (p.operator (p.record l).1 b (p.fetch o (p.record l).1 (p.branch o t l))))
    have he : p.tick o ∘ (p.snapshot o (t := t)) = fun l => (k l).map (report l) :=
      funext fun l => p.tick_unit o (p.record l) (p.branch o t l)
    rw [he]
    exact log_bind (p.weights o t) (p.weights o (t+1)) k report (p.conditional o)

def stream (T : ℕ) (o : I → A) : PMF (List V) := (p.run o T).map (fun z => z.1.2)

theorem stream_eq (T : ℕ) (o : I → A) : p.stream T o = p.output o T := by
  rw [stream,p.run_eq,PMF.map_comp]
  rfl

end PathPrinting.Deferred.Press
