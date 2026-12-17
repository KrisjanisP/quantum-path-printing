module

public import PathPrinting.WriterTally
public import PathPrinting.WriterTrail

@[expose] public section
noncomputable section
namespace PathPrinting.Observer
variable {V S : Type} {P : Pricing} (D : Observer P) {t : Scribe.Timed P V S}
  {step : Scribe V S} (cost : S → ℕ)

theorem watched_step (ht : ∀ x d, (t x d).law = (step x).timeout d)
    {x y : S} {v : Option V} {d i : ℕ} {a : ℕ × ℕ}
    (h : ((some (.inr (v,y)),a),i) ∈ (D.watch (t x d)).support) :
    (.inr (v,y),i) ∈ (step x).support := by
  have hs : (some (.inr (v,y)),i) ∈ ((step x).timeout d).support := by
    rw [← ht,← D.watch_law]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,h,rfl⟩
  obtain ⟨⟨q,j⟩,hq,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  split at he
  · cases he; exact hq
  · cases he

/-- Every tick except possibly the last was a continuing step. These
steps fit in the debit of the outcome, even if the public cap was loose. -/
theorem tally_trail (ht : ∀ x d, (t x d).law = (step x).timeout d)
    (k : ℕ) (x : S) (d : ℕ) :
    ∀ z ∈ (D.tally t cost k x d).support, step.Trail x (z.1.2.1-1) z.2 := by
  induction k generalizing x d with
  | zero =>
    intro z hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact .start
  | succ k ih =>
    intro z hz
    rw [tally] at hz
    obtain ⟨⟨⟨q,a⟩,i⟩,ha,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rcases q with _ | (b | ⟨v,y⟩)
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact .start
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact .start
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have h := ih y (d-i) w hw
      have he := D.watched_step ht ha
      have hp : step.Trail x (w.1.2.1-1+1) (i+w.2) := by
        apply Scribe.Trail.more he (Nat.le_add_right _ _)
        simpa using h
      exact hp.shorter (by dsimp only; omega)

/-- Contraposition of fuel exhaustion. It is enough to rule out the
failure status at the smaller cap, not to couple the two controllers. -/
theorem tally_amortized (ht : ∀ x d, (t x d).law = (step x).timeout d)
    (x : S) (fuel : ℕ → ℕ)
    (h : ∀ d, ∀ z ∈ (step.limited (fuel d) x d).support, z.1.1 ≠ some false)
    (k d : ℕ) :
    ∀ z ∈ (D.tally t cost k x d).support, z.1.2.1 ≤ fuel z.2 := by
  intro z hz
  by_contra! hl
  have hp := D.tally_trail cost ht k x d z hz
  obtain ⟨w,hw,he⟩ := (hp.shorter (j := fuel z.2) (by omega)).exhausted
  exact h z.2 w hw he

end PathPrinting.Observer
