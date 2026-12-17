module

public import PathPrinting.TrimRecipe
public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type} {P : Pricing}

abbrev Timed (P : Pricing) (V S : Type) := S → ℕ → Recipe P (Option (Tick V S))

/-- The clock is checked while requesting individual observations.
Only a completed tick can commit a new vertex. -/
def execute (t : Timed P V S) : ℕ → S → ℕ → Paid (Option Bool × List V)
  | 0, _, _ => Paid.ret (some false,[])
  | k+1, x, m => (t x m).law.bind fun z =>
      match z.1 with
      | none => PMF.pure ((none,[]),m)
      | some (.inl b) => PMF.pure ((some b,[]),z.2)
      | some (.inr (v,y)) =>
        (execute t k y (m-z.2)).map (fun w => (keep v w.1,z.2+w.2))

theorem execute_eq {t : Timed P V S} {step : Scribe V S}
    (h : ∀ x m, (t x m).law = (step x).timeout m) (k : ℕ) (x : S) (m : ℕ) :
    execute t k x m = step.limited k x m := by
  induction k generalizing x m with
  | zero => rfl
  | succ k ih =>
    simp only [execute,limited,h,ih]
    rfl

theorem compile {step : Scribe V S} (h : ∀ x, Builds P (step x)) :
    ∃ t : Timed P V S, (∀ x m, (t x m).Within m) ∧
      (∀ x m, (t x m).law = (step x).timeout m) ∧
      ∀ k x m, execute t k x m = step.limited k x m := by
  unfold Builds at h
  choose code hc using h
  let t : Timed P V S := fun x m => (code x).trim m
  have hl (x : S) (m : ℕ) : (t x m).law = (step x).timeout m := by
    rw [← hc x]; exact Recipe.trim_law _ _
  exact ⟨t,fun _ _ => Recipe.trim_within _ _,hl,execute_eq hl⟩

end PathPrinting.Scribe
