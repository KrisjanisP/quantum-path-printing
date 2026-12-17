module

public import PathPrinting.ScribeLaw
public import PathPrinting.PayScript

@[expose] public section
noncomputable section

namespace PathPrinting.Scribe
variable {V S R : Type} {step : Scribe V S} {step' : Scribe V R}

/-- A tickwise simulation preserves the stopped invoice and all earlier
writes. Equality only after forgetting aborted prefixes would be weaker. -/
theorem lift_limited (f : S → R)
    (h : ∀ x, step' (f x) = (step x).send (liftTick f)) (k : ℕ) (x : S) (m : ℕ) :
    step'.limited k (f x) m = step.limited k x m := by
  induction k generalizing x m with
  | zero => rfl
  | succ k ih =>
    rw [limited, limited, h, Paid.timeout_send]
    simp only [Paid.send, PMF.bind_map]
    congr 1
    funext z
    rcases z with ⟨_ | (b | ⟨v,y⟩), i⟩
    · rfl
    · rfl
    · simp only [Function.comp_def, Option.map_some, liftTick, ih]

theorem lift_surcharge (f : S → R)
    (h : ∀ x, step' (f x) = (step x).send (liftTick f)) (fee : ℕ) (x : S) :
    (step'.surcharge fee) (f x) = ((step.surcharge fee) x).send (liftTick f) := by
  simp only [surcharge, h, Paid.send, PMF.map_comp]
  congr 1
  funext z
  rcases z with ⟨b,i⟩
  rcases b with b | ⟨v,y⟩
  · rfl
  · cases v <;> rfl

end PathPrinting.Scribe

namespace PathPrinting.Electrical
variable {V I S R : Type} {step : Scribe (Arrow V I) S}
  {step' : Scribe (Arrow V I) R}

theorem lift_vertices (f : S → R)
    (h : ∀ x, step' (f x) = (step x).send (Scribe.liftTick f)) (x : S) :
    vertices step' (f x) = (vertices step x).send (Scribe.liftTick f) := by
  simp only [vertices, h, Paid.send, PMF.map_comp]
  congr 1
  funext z
  rcases z with ⟨b,i⟩
  rcases b with b | ⟨v,y⟩ <;> rfl

theorem lift_beginAt {step : Scribe V S} {step' : Scribe V R} (f : S → R)
    (h : ∀ x, step' (f x) = (step x).send (Scribe.liftTick f))
    (v : V) (u : S) (x : Option S) :
    beginAt step' v (f u) (x.map f) =
      (beginAt step v u x).send (Scribe.liftTick (Option.map f)) := by
  cases x with
  | none => simp [beginAt, Paid.send, Scribe.liftTick, PMF.pure_map]
  | some x =>
    simp only [Option.map_some, beginAt, h, Paid.send, PMF.map_comp]
    congr 1
    funext z
    rcases z with ⟨b,i⟩
    rcases b with b | ⟨a,y⟩ <;> rfl

end PathPrinting.Electrical
