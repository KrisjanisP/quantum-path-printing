module

public import PathPrinting.Adversary

@[expose] public section

namespace PathPrinting.Adversary

open scoped BigOperators

variable {I A H J R : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Common start and inter-query operations. Binary tests use a separate
output space J, which can retain the entire address and work registers. -/
structure Circuit (I A H J R : Type) [Fintype I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup J] [InnerProductSpace ℂ J] where
  oracle : A → H →ₗᵢ[ℂ] H
  start : I → H
  start_norm : ∑ i, ‖start i‖^2 = 1
  step : ℕ → (I → H) → (I → H)
  step_inner : ∀ t (v u : I → H),
    (∑ i, inner ℂ (step t v i) (step t u i)) = ∑ i, inner ℂ (v i) (u i)
  yes : R → (I → H) → J
  no : R → (I → H) → J
  readout_inner : ∀ r (v u : I → H),
    inner ℂ (yes r v) (yes r u) + inner ℂ (no r v) (no r u) = ∑ i, inner ℂ (v i) (u i)
  exclusive : ∀ r s, r ≠ s → ∀ v : I → H, (∑ i, ‖v i‖^2) = 1 →
    ‖yes r v‖^2 + ‖yes s v‖^2 ≤ 1

/-- The state after `t` queries and their following common steps. -/
def Circuit.state (c : Circuit I A H J R) : ℕ → (I → A) → I → H
  | 0, _ => c.start
  | t + 1, x => c.step t (fun i => c.oracle (x i) (c.state t x i))

/-- The answer test for `r` accepts with probability at least two thirds. -/
def Circuit.Wins (c : Circuit I A H J R) (T : ℕ) (x : I → A) (r : R) : Prop :=
  (2 : ℝ)/3 ≤ ‖c.yes r (c.state T x)‖^2

private theorem selfOverlap_re (v : I → H) :
    (∑ i, inner ℂ (v i) (v i)).re = ∑ i, ‖v i‖^2 := by
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) (v i)

/-- The state has unit squared norm at every query count. -/
theorem Circuit.normalized (c : Circuit I A H J R) (t : ℕ) (x : I → A) :
    ∑ i, ‖c.state t x i‖^2 = 1 := by
  induction t with
  | zero => exact c.start_norm
  | succ t ih =>
    let v : I → H := fun i => c.oracle (x i) (c.state t x i)
    have h := congrArg Complex.re (c.step_inner t v v)
    rw [selfOverlap_re, selfOverlap_re] at h
    change (∑ i, ‖c.step t v i‖^2) = 1
    rw [h]
    simpa [v, LinearIsometry.norm_map] using ih

private theorem Circuit.readout_normalized (c : Circuit I A H J R) (t : ℕ) (x : I → A) (r : R) :
    ‖c.yes r (c.state t x)‖^2 + ‖c.no r (c.state t x)‖^2 = 1 := by
  have h := congrArg Complex.re (c.readout_inner r (c.state t x) (c.state t x))
  rw [Complex.add_re, selfOverlap_re] at h
  change RCLike.re (inner ℂ (c.yes r (c.state t x)) (c.yes r (c.state t x))) +
    RCLike.re (inner ℂ (c.no r (c.state t x)) (c.no r (c.state t x))) = _ at h
  simpa only [inner_self_eq_norm_sq] using h.trans (c.normalized t x)

/-- Distinct successful answers at the endpoints force a fixed-budget lower bound. -/
theorem Circuit.lower (c : Circuit I A H J R) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (X Y : Ω → I → A) (a b : Ω → R) (T : ℕ) (B : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) (hne : ∀ z, a z ≠ b z)
    (hx : ∀ z, c.Wins T (X z) (a z)) (hy : ∀ z, c.Wins T (Y z) (b z))
    (hc : ∀ t < T,
      meanCost w X Y (fun t z => c.state t (X z)) (fun t z => c.state t (Y z)) t ≤ B) :
    1 - 2*Real.sqrt 2/3 ≤ 2*(T:ℝ)*B := by
  refine fixed_budget w c.oracle X Y (fun t z => c.state t (X z))
    (fun t z => c.state t (Y z)) T B
    (fun z => c.yes (a z) (c.state T (X z))) (fun z => c.no (a z) (c.state T (X z)))
    (fun z => c.yes (a z) (c.state T (Y z))) (fun z => c.no (a z) (c.state T (Y z)))
    hw hs ?_ ?_ ?_ (fun z => c.readout_normalized T (X z) (a z))
    (fun z => c.readout_normalized T (Y z) (a z)) hx ?_ hc
  · intro z
    change (∑ i, inner ℂ (c.start i) (c.start i)).re = 1
    exact (selfOverlap_re c.start).trans c.start_norm
  · intro t _ z
    exact c.step_inner t _ _
  · intro z
    exact (c.readout_inner (a z) (c.state T (X z)) (c.state T (Y z))).symm
  · intro z
    have hex := c.exclusive (a z) (b z) (hne z) (c.state T (Y z)) (c.normalized T (Y z))
    have hwin : (2 : ℝ)/3 ≤ ‖c.yes (b z) (c.state T (Y z))‖^2 := hy z
    linarith

end PathPrinting.Adversary
