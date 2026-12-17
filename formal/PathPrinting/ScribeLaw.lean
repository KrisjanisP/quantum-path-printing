module

public import PathPrinting.OneWrite

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Paid.send_id {A : Type} (p : Paid A) : p.send (fun x => x) = p := PMF.map_id _

namespace Scribe
variable {V S R : Type}

def respond (step : Scribe V S) (k : ℕ) : Tick V S → Paid (Bool × List V)
  | .inl b => Paid.ret (b,[])
  | .inr (v,y) => (step.run k y).send (append v)

theorem run_succ (step : Scribe V S) (k : ℕ) (x : S) :
    step.run (k+1) x = (step x).seq (step.respond k) := by
  rw [run]
  rfl

theorem respond_none (step : Scribe V S) (k : ℕ) (x : S) :
    step.respond k (.inr (none,x)) = step.run k x := by
  rw [respond]
  exact Paid.send_id _

def liftTick (f : S → R) : Tick V S → Tick V R
  | .inl b => .inl b
  | .inr (v,x) => .inr (v,f x)

theorem lift_run {step : Scribe V S} {step' : Scribe V R} (f : S → R)
    (h : ∀ x, step' (f x) = (step x).send (liftTick f)) (k : ℕ) (x : S) :
    step'.run k (f x) = step.run k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [run_succ,run_succ,h,Paid.seq_send]
    congr 1
    funext y
    rcases y with b|⟨v,y⟩
    · rfl
    · simp only [liftTick,respond,ih]

end Scribe
end PathPrinting
