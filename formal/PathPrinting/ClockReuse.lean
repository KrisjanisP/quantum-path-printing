module

public import PathPrinting.Calibration

@[expose] public section

noncomputable section

namespace PathPrinting.ClockReuse

open scoped BigOperators
open PathPrinting

variable {V : Type*} [Fintype V]

def plus (G : SimpleGraph V) (c : V → ℝ) (x y : V) (H J : ℝ) (f : V → ℝ) : ℝ :=
  ((1-f x)^2 + (1-f y)^2 + (H/2) *
    (PathEnergy.energy G f + OnePin.clockTau J * OnePin.normSq c f))/2

def Ball (G : SimpleGraph V) (x v : V) (H : ℝ) : Prop :=
  ∃ p : G.Walk x v, p.IsPath ∧ (p.length : ℝ) ≤ H

lemma energy_mono (D G : SimpleGraph V) (f : V → ℝ) (hDG : D ≤ G) :
    PathEnergy.energy D f ≤ PathEnergy.energy G f := by
  classical
  unfold PathEnergy.energy
  apply Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hDG)
  intro e _ _
  exact PathEnergy.dropSq_nonneg f e

lemma clip_double_energy (G : SimpleGraph V) (f : V → ℝ) :
    PathEnergy.energy G (fun v => Calibration.clip (2*f v)) ≤ 4 * PathEnergy.energy G f := by
  classical
  unfold PathEnergy.energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with | _ a b =>
    simp only [PathEnergy.dropSq_mk]
    have h := Calibration.clip_sq_sub (2*f a) (2*f b)
    nlinarith

lemma clip_double_norm (c f : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    OnePin.normSq c (fun v => Calibration.clip (2*f v)) ≤ 4 * OnePin.normSq c f := by
  unfold OnePin.normSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have h := Calibration.clip_sq_sub (2*f v) 0
  simp only [Calibration.clip_zero, sub_zero] at h
  have h' : (Calibration.clip (2*f v))^2 ≤ 4*(f v)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left h' (hc v)
  nlinarith

/-- A small plus reading yields a clipped witness for the whole ball and all deletions. -/
theorem reuse (G : SimpleGraph V) (c : V → ℝ) (x y : V) (H J θ : ℝ) (f : V → ℝ)
    (hH : 0 < H) (hJ : 2 ≤ J) (hc : ∀ v, 0 ≤ c v)
    (hθ : θ ≤ 1/100) (hsmall : plus G c x y H J f ≤ θ) :
    ∃ q : V → ℝ, q = (fun v => Calibration.clip (2*f v)) ∧
      (∀ v, q v ∈ Set.Icc 0 1) ∧
      (∀ v, Ball G x v H → q v = 1) ∧
      PathEnergy.energy G q + OnePin.clockTau J * OnePin.normSq c q ≤ 16*θ/H ∧
      PathEnergy.energy G q ≤ 16*θ/H ∧
      OnePin.normSq c q ≤ 16*θ*J^2/H ∧
      (∀ (D : SimpleGraph V) (a b : V) (h : ℝ), D ≤ G → 0 < h → h ≤ H →
        Ball G x a H → Ball G x b H → plus D c a b h J q ≤ 4*θ) := by
  let q := fun v => Calibration.clip (2*f v)
  have ht : 0 ≤ OnePin.clockTau J := le_trans (by positivity) (OnePin.clock_tau_bounds hJ).1
  have he := PathEnergy.energy_nonneg G f
  have hn := OnePin.norm_nonneg c f hc
  have hb : 0 ≤ PathEnergy.energy G f + OnePin.clockTau J * OnePin.normSq c f := by positivity
  have hbudget : H * (PathEnergy.energy G f + OnePin.clockTau J * OnePin.normSq c f) ≤ 4*θ := by
    dsimp [plus] at hsmall
    nlinarith [sq_nonneg (1-f x), sq_nonneg (1-f y)]
  have hx : (17:ℝ)/20 ≤ f x := by
    dsimp [plus] at hsmall
    nlinarith [sq_nonneg (1-f y), mul_nonneg (le_of_lt hH) hb,
      sq_nonneg (f x - (17:ℝ)/20)]
  have heH : H * PathEnergy.energy G f ≤ 4*θ := by
    nlinarith [mul_nonneg (le_of_lt hH) (mul_nonneg ht hn)]
  have hball : ∀ v, Ball G x v H → q v = 1 := by
    intro v ⟨p, hp, hlen⟩
    have hd := PathEnergy.walk_bound G f p hp
    have hl := mul_le_mul_of_nonneg_right hlen he
    have hv : (1:ℝ)/2 ≤ f v := by
      nlinarith [sq_nonneg (f x - f v - (1:ℝ)/5)]
    dsimp [q, Calibration.clip]
    apply min_eq_left
    exact le_trans (show 1 ≤ 2*f v by linarith) (le_max_right _ _)
  have hqe := clip_double_energy G f
  have hqn := clip_double_norm c f hc
  have hqu : PathEnergy.energy G q + OnePin.clockTau J * OnePin.normSq c q ≤
      4 * (PathEnergy.energy G f + OnePin.clockTau J * OnePin.normSq c f) := by
    have hh := mul_le_mul_of_nonneg_left hqn ht
    dsimp [q]
    nlinarith
  have hqbudget : PathEnergy.energy G q + OnePin.clockTau J * OnePin.normSq c q ≤ 16*θ/H := by
    apply (le_div_iff₀ hH).2
    nlinarith [mul_nonneg (le_of_lt hH) (sub_nonneg.mpr hqu)]
  have hqe0 := PathEnergy.energy_nonneg G q
  have hqn0 := OnePin.norm_nonneg c q hc
  have hj2 : 0 < J^2 := by positivity
  have hτlow := (OnePin.clock_tau_bounds hJ).1
  have hqmass : OnePin.normSq c q ≤ 16*θ*J^2/H := by
    have hlow := mul_le_mul_of_nonneg_right hτlow hqn0
    have hb' : (1 / J^2) * OnePin.normSq c q ≤ 16*θ/H := by linarith
    have hb'' : OnePin.normSq c q / J^2 ≤ 16*θ/H := by convert hb' using 1; ring
    have hh := (div_le_iff₀ hj2).1 hb''
    apply (le_div_iff₀ hH).2
    have hmul := mul_le_mul_of_nonneg_left hh (le_of_lt hH)
    field_simp at hmul
    nlinarith
  refine ⟨q, rfl, (fun v => Calibration.clip_mem (2*f v)), hball, hqbudget, ?_, hqmass, ?_⟩
  · linarith [mul_nonneg ht hqn0]
  · intro D a b h hDG hh hhH ha hb
    have hd := energy_mono D G q hDG
    have hsum : PathEnergy.energy D q + OnePin.clockTau J * OnePin.normSq c q ≤ 16*θ/H := by linarith
    have hsum0 : 0 ≤ PathEnergy.energy D q + OnePin.clockTau J * OnePin.normSq c q :=
      add_nonneg (PathEnergy.energy_nonneg D q) (mul_nonneg ht hqn0)
    have hh' := mul_le_mul_of_nonneg_right hhH hsum0
    have hbud := (le_div_iff₀ hH).1 hqbudget
    dsimp [plus]
    rw [hball a ha, hball b hb]
    nlinarith

/-- Any function whose plus value is minimal among all functions inherits the bound. -/
theorem minimum_bound (G D : SimpleGraph V) (c : V → ℝ) (x y a b : V)
    (H J θ h : ℝ) (f g : V → ℝ) (hH : 0 < H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hθ : θ ≤ 1/100) (hsmall : plus G c x y H J f ≤ θ)
    (hDG : D ≤ G) (hh : 0 < h) (hhH : h ≤ H)
    (ha : Ball G x a H) (hb : Ball G x b H)
    (hmin : ∀ q, plus D c a b h J g ≤ plus D c a b h J q) :
    plus D c a b h J g ≤ 4*θ := by
  obtain ⟨q, _, _, _, _, _, _, hq⟩ := reuse G c x y H J θ f hH hJ hc hθ hsmall
  exact (hmin q).trans (hq D a b h hDG hh hhH ha hb)

end PathPrinting.ClockReuse
