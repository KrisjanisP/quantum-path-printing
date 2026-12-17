module

public import PathPrinting.Profiles

@[expose] public section

noncomputable section

namespace PathPrinting.Locality

open SimpleGraph
open scoped BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {q : G.Walk x y} {U σ γ : ℝ} {f : Span q.length → V → ℝ}

theorem Profiles.mass_bounds (p : Profiles q U σ γ f) (hU : 1 ≤ U)
    (I : Span q.length) (c : V → ℝ) (hc : ∀ v, 1 ≤ c v) :
    1 ≤ OnePin.normSq c (f I) ∧
      OnePin.normSq c (f I) ≤ OnePin.mass (Slots.cut G x c) := by
  classical
  have hcenter : f I (q.getVert I.left) = 1 := by
    apply p.ball I
    refine ⟨Walk.nil, ?_, ?_⟩
    · simp
    · simp only [Walk.length_nil, Nat.cast_zero]
      positivity
  constructor
  · have hsum : c (q.getVert I.left) * (f I (q.getVert I.left))^2 ≤ OnePin.normSq c (f I) := by
      unfold OnePin.normSq
      apply Finset.single_le_sum (s := Finset.univ) (f := fun v => c v * (f I v)^2)
      · intro v _
        exact mul_nonneg (by linarith [hc v]) (sq_nonneg _)
      · simp
    rw [hcenter] at hsum
    simpa using (hc (q.getVert I.left)).trans (by simpa using hsum)
  · unfold OnePin.normSq OnePin.mass
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : G.Reachable x v
    · have hr := p.range I v
      have hc0 : 0 ≤ c v := by linarith [hc v]
      have hf : (f I v)^2 ≤ 1 := by nlinarith [hr.1, hr.2]
      simpa [Slots.cut, hv] using mul_le_mul_of_nonneg_left hf hc0
    · simp [Slots.cut, hv, p.outside I v hv]

theorem Profiles.uniform_cap (p : Profiles q U σ γ f) (hU : 1 ≤ U)
    (I : Span q.length) (c : V → ℝ) (hc : ∀ v, 1 ≤ c v)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    1 ≤ 4*U/θ * (I.len*OnePin.normSq c (f I)) ∧
    4*U/θ * (I.len*OnePin.normSq c (f I)) ≤
      4*U/θ * (q.length*OnePin.mass (Slots.cut G x c)) := by
  have hm := p.mass_bounds hU I c hc
  have hl : (1 : ℝ) ≤ I.len := by exact_mod_cast I.pos
  have hq : (I.len : ℝ) ≤ q.length := by
    exact_mod_cast (show I.len ≤ q.length by have hb := I.bound; unfold Span.len; omega)
  have hfactor : 1 ≤ 4*U/θ := by
    apply (le_div_iff₀ hθ).2
    linarith
  have hmass : 0 ≤ OnePin.mass (Slots.cut G x c) := by linarith
  have hprod : 1 ≤ (I.len : ℝ) * OnePin.normSq c (f I) := by nlinarith
  constructor
  · nlinarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul hq hm.2 (by linarith) (by positivity)

end PathPrinting.Locality
