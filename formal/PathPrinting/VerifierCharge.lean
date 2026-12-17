module

public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type}

def surcharge (step : Scribe V S) (fee : ℕ) : Scribe V S :=
  fun x => (step x).map fun z =>
    (z.1,z.2 + match z.1 with | .inr (some _,_) => fee | _ => 0)

theorem surcharge_run (step : Scribe V S) (fee k : ℕ) (x : S) :
    (step.surcharge fee).run k x =
      (step.run k x).map (fun z => (z.1,z.2 + z.1.2.length * fee)) := by
  induction k generalizing x with
  | zero => simp [run, Paid.ret, PMF.pure_map]
  | succ k ih =>
    simp only [run, surcharge, Paid.seq, PMF.bind_map, PMF.map_bind]
    congr 1
    funext z
    rcases z with ⟨b,i⟩
    rcases b with b | ⟨v,y⟩
    · simp [Paid.ret, PMF.pure_map]
    · simp only [ih, Paid.send, PMF.map_comp, Function.comp_def]
      cases v <;> simp [append, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem surcharge_meets {step : Scribe V S} {k d fee : ℕ} {x : S}
    {P : Bool × List V → Prop} {T δ : ℝ}
    (h : Paid.Meets (step.run k x) P T δ)
    (hl : ∀ z, P z → z.2.length ≤ d) :
    Paid.Meets ((step.surcharge fee).run k x) P (T + d*(fee:ℝ)) δ := by
  rw [surcharge_run]
  unfold Paid.Meets Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  change Confidence.miss (step.run k x)
    (fun z => P z.1 ∧ ((z.2 + z.1.2.length * fee : ℕ) : ℝ) ≤ T + d * (fee : ℝ)) ≤ δ
  apply (Confidence.miss_mono (p := step.run k x) ?_).trans h
  intro z hz
  refine ⟨hz.1, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul]
  exact add_le_add hz.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hl z.1 hz.1) (Nat.cast_nonneg fee))

end PathPrinting.Scribe
