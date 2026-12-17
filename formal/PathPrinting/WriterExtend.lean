module

public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type} {step : Scribe V S} {k : ℕ} {x : S}

theorem extend_limited (h : ∀ z ∈ (step.run k x).support, z.1.1 = true)
    (m l : ℕ) (hl : k ≤ l) : step.limited k x m = step.limited l x m := by
  induction k generalizing x m l with
  | zero =>
    have := h ((false, []), 0) (by simp [run, Paid.ret])
    contradiction
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      have hkl : k ≤ l := by omega
      rw [limited, limited]
      ext a
      simp only [PMF.bind_apply]
      apply tsum_congr
      rintro ⟨z, i⟩
      by_cases hz : (step x).timeout m (z, i) = 0
      · simp [hz]
      · have hs : (z, i) ∈ ((step x).timeout m).support := hz
        rcases z with _ | (b | ⟨v,y⟩)
        · rfl
        · rfl
        · have hs' : (.inr (v,y), i) ∈ (step x).support := by
            obtain ⟨⟨t,j⟩, ht, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
            split at he
            · cases he
              exact ht
            · simp at he
          have hy : ∀ w ∈ (step.run k y).support, w.1.1 = true := by
            intro w hw
            have hw' : ((append v w.1), i + w.2) ∈ (step.run (k+1) x).support := by
              rw [run, Paid.seq]
              apply (PMF.mem_support_bind_iff _ _ _).mpr
              refine ⟨(.inr (v,y),i), hs', ?_⟩
              apply (PMF.mem_support_map_iff _ _ _).mpr
              refine ⟨(append v w.1,w.2), ?_, rfl⟩
              exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
            exact h ((append v w.1), i + w.2) hw'
          dsimp only
          rw [ih hy (m-i) l hkl]

end PathPrinting.Scribe
