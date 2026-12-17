module

public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type}

inductive Trail (step : Scribe V S) : S → ℕ → ℕ → Prop
  | start {x d} : Trail step x 0 d
  | more {x y : S} {v : Option V} {i n d : ℕ} :
      (.inr (v,y),i) ∈ (step x).support → i ≤ d →
      Trail step y n (d-i) → Trail step x (n+1) d

theorem Trail.shorter {step : Scribe V S} {x : S} {n d : ℕ}
    (h : Trail step x n d) {j : ℕ} (hj : j ≤ n) : Trail step x j d := by
  induction h generalizing j with
  | start =>
    have : j = 0 := by omega
    subst j
    exact .start
  | more hs hd ht ih =>
    cases j with
    | zero => exact .start
    | succ j => exact .more hs hd (ih (by omega))

theorem Trail.exhausted {step : Scribe V S} {x : S} {n d : ℕ}
    (h : Trail step x n d) :
    ∃ z ∈ (step.limited n x d).support, z.1.1 = some false := by
  induction h with
  | start =>
    exact ⟨((some false,[]),0), by simp [limited,Paid.ret], rfl⟩
  | @more x y v i n d hs hd ht ih =>
    obtain ⟨w, hw, hf⟩ := ih
    refine ⟨(keep v w.1,i+w.2), ?_, ?_⟩
    · rw [limited]
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      refine ⟨(some (.inr (v,y)),i), ?_, ?_⟩
      · apply (PMF.mem_support_map_iff _ _ _).mpr
        exact ⟨(.inr (v,y),i), hs, by simp [hd]⟩
      · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    · simpa [keep] using hf

theorem no_false {step : Scribe V S} {x : S} {k : ℕ}
    (h : ∀ z ∈ (step.run k x).support, z.1.1 = true) (d : ℕ) :
    ∀ z ∈ (step.limited k x d).support, z.1.1 ≠ some false := by
  intro z hz hf
  have ho : (observe z.1,z.2) ∈ ((step.run k x).timeout d).support := by
    rw [← limited_eq]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  obtain ⟨w, hw, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have ht := h w hw
  have he1 := congrArg Prod.fst he
  split at he1
  · simp [observe, hf] at he1
    have := congrArg Prod.fst he1
    simp [ht] at this
  · simp [observe, hf] at he1

end PathPrinting.Scribe
