module

public import PathPrinting.BudgetSteps

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Paid Balls

variable {V I S : Type}

/-- The source is a real initial write, including when a later tick
overruns. Only destinations of ordinary edges are visible thereafter. -/
def beginAt (step : Scribe V S) (x : V) (u : S) : Scribe V (Option S)
  | none => PMF.pure (.inr (some x,some u),1)
  | some v => (step v).send fun
    | .inl b => .inl b
    | .inr (a,w) => .inr (a,some w)

theorem beginAt_tail (step : Scribe V S) (x : V) (u v : S) (k : ℕ) :
    (beginAt step x u).run k (some v) = step.run k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Scribe.run,Scribe.run,beginAt,seq_send]
    congr 1
    funext z
    rcases z with b|⟨a,w⟩
    · rfl
    · exact congrArg (fun r : Paid (Bool × List V) => r.send (Scribe.append a)) (ih w)

theorem beginAt_print {step : Scribe (Arrow V I) S} {k : ℕ} {u : S}
    {read : Fetch V I} {G : SimpleGraph V} {s t : V} {T δ : ℝ}
    (hd : 0 ≤ δ) (ho : Meets (step.run k u) (Delivered G read s t (G.dist s t)) T δ) :
    Meets ((beginAt (vertices step) s u).run (k+1) none)
      (fun z => z.1 = true ∧ Shortest G s t z.2) (1+T) δ := by
  have h₀ : Meets (beginAt (vertices step) s u none)
      (fun z => z = .inr (some s,some u)) 1 0 := by
    unfold Meets beginAt
    rw [Confidence.miss_pure ⟨rfl,by simp⟩]
  rw [Scribe.run]
  refine (h₀.seq hd ?_).weaken (fun _ hz => hz) le_rfl (zero_add _).le
  rintro _ rfl
  simp only [beginAt_tail,vertices_run,send_send]
  apply ho.send
  rintro z ⟨hok,q,hq,hl⟩
  refine ⟨hok,q,hq,hl.support,?_⟩
  change (s :: z.2.map Arrow.dst).Nodup
  rw [hl.support]
  exact (Walk.isPath_def q).mp (q.isPath_of_length_eq_dist hq)

end PathPrinting.Electrical
