module

public import PathPrinting.BudgetWeights
public import PathPrinting.BandClock

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Locality GraphFlow Balls

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {d : ℕ} {U θ X γ : ℝ} {c : V → ℝ}

/-- Two consequences of a successful calibration at any scale from
`d` to `U*d`. The price `X` includes the square root of the tolerance.
The upper bound is simultaneous for every comparison profile, so the
ambient optimum can be chosen after the reading. -/
structure Meter (G : SimpleGraph V) (c : V → ℝ) (x y : V) (d : ℕ) (U θ X : ℝ) : Prop where
  positive : 0 < X
  parent : ∃ q : V → ℝ, (∀ v, q v ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ v, ClockReuse.Ball G x v d → q v = 1) ∧
    PathEnergy.energy G q ≤ 16*θ/d ∧ OnePin.normSq c q ≤ 16*X^2/d
  upper : ∀ f : V → ℝ, f x = 1 → f y = 1 →
    PathEnergy.energy G f ≤ θ/(4*(U*d)) → X^2 ≤ 16*U*d*OnePin.normSq c f

namespace Ten

def Readings (G : SimpleGraph V) (c : V → ℝ) (x y : V) (d : ℕ) (U N a : ℝ)
    (X : Fin 10 → ℝ) := ∀ i, Meter G c x y d U (theta N a i) (X i)

theorem Readings.positive {N a : ℝ} {z : Fin 10 → ℝ} (h : Readings G c x y d U N a z)
    (hn : 1 ≤ N) : 0 < potential N z := by
  have : 0 < N := zero_lt_one.trans_le hn
  exact Finset.sum_pos (fun i _ => mul_pos (pow_pos this _) (h i).positive)
    Finset.univ_nonempty

end Ten

omit [Fintype V] in
theorem span_ball (p : G.Walk s t) (I : Span p.length) (hu : 1 ≤ U) :
    ClockReuse.Ball G (p.getVert I.left) (p.getVert I.left) (U*I.len) ∧
    ClockReuse.Ball G (p.getVert I.left) (p.getVert I.right) (U*I.len) := by
  have hl : (I.len:ℝ) ≤ U*I.len := le_mul_of_one_le_left (Nat.cast_nonneg _) hu
  obtain ⟨w,_,hw⟩ := segment_exists p I.lt.le I.bound
  refine ⟨clockBall_iff.mpr ⟨.rfl,?_⟩,clockBall_iff.mpr ⟨w.reachable,?_⟩⟩
  · simpa using (Nat.cast_nonneg (α := ℝ) I.len).trans hl
  · exact (Nat.cast_le.mpr ((G.dist_le w).trans_eq hw)).trans hl

theorem span_pins {f : Span p.length → V → ℝ} (hf : Profiles p U θ γ f) (hu : 1 ≤ U)
    (I : Span p.length) :
    f I (p.getVert I.left) = 1 ∧ f I (p.getVert I.right) = 1 :=
  ⟨hf.ball _ _ (span_ball p I hu).1,hf.ball _ _ (span_ball p I hu).2⟩

end PathPrinting.Electrical
