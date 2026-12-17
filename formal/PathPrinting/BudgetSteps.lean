module

public import PathPrinting.PrintCompose
public import PathPrinting.BallDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Paid

def vertices {V I S : Type} (step : Scribe (Arrow V I) S) : Scribe V S :=
  fun s => (step s).send fun
    | .inl b => .inl b
    | .inr (a,t) => .inr (a.map Arrow.dst,t)

theorem vertices_run {V I S : Type} (step : Scribe (Arrow V I) S) (k : ℕ) (u : S) :
    (vertices step).run k u = (step.run k u).send (fun z => (z.1,z.2.map Arrow.dst)) := by
  induction k generalizing u with
  | zero => simp [Scribe.run,send_ret]
  | succ k ih =>
    simp only [Scribe.run,vertices,seq_send,send_seq]
    congr 1
    funext z
    rcases z with b | ⟨a,t⟩
    · simp [send_ret]
    · simp only
      rw [ih,send_send,send_send]
      congr 1
      funext z
      rcases a with _ | a <;> simp [Scribe.append]

theorem Spells.support {V I : Type} {D : SimpleGraph V} {read : Fetch V I}
    {x y : V} {p : D.Walk x y} {l : List (Arrow V I)} (h : Spells read p l) :
    x :: l.map Arrow.dst = p.support := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end PathPrinting.Electrical
