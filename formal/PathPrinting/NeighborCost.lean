module

public import PathPrinting.BallFees
public import PathPrinting.BallCalibration

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Schedule Slots

theorem Settings.Calibrated.tick_le {V : Type} [Fintype V] {G : SimpleGraph V}
    {x y : V} {b A H : ℕ} {α T : ℝ} {c : V → ℕ} {P : Settings} {r : P.Reading}
    (hr : P.Calibrated G c x y H T r) (h : P.Ready b A α) : (tick r.1 : ℝ) ≤ T := by
  have hj := tick_ge r.1
  have hb := (precisionStages_bounds (tick r.1) P.bits hj).1
  have hs : tick r.1 ≤ steps (tick r.1) P.bits := by
    rw [steps, Comparison.walk_steps]
    have hh : tick r.1 + 1 ≤ tick r.1 * (P.bits + 2) := by nlinarith
    omega
  have hs' : (tick r.1 : ℝ) ≤ steps (tick r.1) P.bits := by exact_mod_cast hs
  have hn : (1 : ℝ) ≤ P.shots := by exact_mod_cast h.count
  have hz : (0 : ℝ) ≤ steps (tick r.1) P.bits := by positivity
  exact hs'.trans ((by nlinarith : (steps (tick r.1) P.bits : ℝ) ≤
    P.shots * steps (tick r.1) P.bits).trans hr.2.2)

theorem Settings.Ready.mass_fee {V : Type} [Fintype V] {P : Settings}
    {b A : ℕ} {α : ℝ} (h : P.Ready b A α) (c : V → ℕ)
    {d : ℕ} (f : Span d → V → ℝ) (I : Span d) :
    Real.sqrt (OnePin.normSq (weight c) (f I)) ≤ P.fee b α c f I := by
  have hm : 0 ≤ OnePin.normSq (weight c) (f I) :=
    OnePin.norm_nonneg _ _ (weight_nonneg c)
  have hl : (1 : ℝ) ≤ I.len := by exact_mod_cast I.pos
  have hn : (1 : ℝ) ≤ P.shots := by exact_mod_cast h.count
  have hu := P.radius_one b α
  have ht := h.positive
  have ht' := h.upper
  have hdiv : 1 ≤ 4 * P.radius b α / P.θ := by
    apply (le_div_iff₀ ht).2
    nlinarith
  have hsqrt : 1 ≤ Real.sqrt (4 * P.radius b α / P.θ) := by
    simpa using Real.sqrt_le_sqrt hdiv
  have ha : (2 : ℝ) ≤ (P.bits : ℝ) + 2 := by
    have : (0 : ℝ) ≤ P.bits := Nat.cast_nonneg _
    linarith
  have hrate : 1 ≤ rate P.bits P.shots (P.radius b α) P.θ := by
    unfold rate
    have h1 : 1 ≤ 12 * ((P.bits : ℝ) + 2) := by linarith
    have h2 : 1 ≤ 12 * ((P.bits : ℝ) + 2) * Real.sqrt (4 * P.radius b α / P.θ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hsqrt)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h2)]
  have hroot : Real.sqrt (OnePin.normSq (weight c) (f I)) ≤
      Real.sqrt (I.len * OnePin.normSq (weight c) (f I)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  unfold Settings.fee allowance
  have hnon := Real.sqrt_nonneg (I.len * OnePin.normSq (weight c) (f I))
  nlinarith

theorem Settings.region {V : Type} [Fintype V] {G : SimpleGraph V}
    {s t x v : V} {p : G.Walk s t} {P : Settings} {b : ℕ} {α : ℝ}
    {f : Span p.length → V → ℝ} {I : Span p.length} (c : V → ℕ)
    (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f)
    (hx : near G (p.getVert I.left) (boundaryRadius b) x)
    (hv : near G x (4*minimumLength b α+6*boundaryRadius b) v) :
    (c v : ℝ) ≤ OnePin.normSq (weight c) (f I) := by
  have hn : near G (p.getVert I.left) (4*minimumLength b α+7*boundaryRadius b) v := by
    apply (hx.trans hv).mono
    omega
  simpa [weight] using (exploration_mass P hp (weight_nonneg c) hn)

end PathPrinting.Balls
