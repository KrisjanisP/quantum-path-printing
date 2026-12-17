module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace PathPrinting.OnePin

open scoped BigOperators

variable {V : Type*} [Fintype V]

def mass (c : V → ℝ) : ℝ := ∑ v, c v

def normSq (c f : V → ℝ) : ℝ := ∑ v, c v * (f v)^2

def clockTau (J : ℝ) : ℝ := 1 / (J * (J - 1))

def reading (H τ : ℝ) (c : V → ℝ) (E : (V → ℝ) → ℝ) (x : V) (f : V → ℝ) : ℝ :=
  (1 - f x)^2 + H / 2 * (E f + τ * normSq c f)

def Minimizer (H τ : ℝ) (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x : V) (T : Set V) (f : V → ℝ) : Prop :=
  (∀ v ∈ T, f v = 0) ∧ ∀ g, (∀ v ∈ T, g v = 0) →
    reading H τ c E x f ≤ reading H τ c E x g

lemma clock_tau_identity {J : ℝ} (hJ : 2 ≤ J) :
    (1 - (1 - 1 / J))^2 / (1 - 1 / J) = clockTau J := by
  have h0 : J ≠ 0 := by linarith
  have h1 : J - 1 ≠ 0 := by linarith
  unfold clockTau
  field_simp; ring

lemma clock_tau_bounds {J : ℝ} (hJ : 2 ≤ J) :
    1 / J^2 ≤ clockTau J ∧ clockTau J ≤ 2 / J^2 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 0 < J - 1 := by linarith
  unfold clockTau
  constructor <;> apply (div_le_div_iff₀ (by positivity) (by positivity)).2 <;> nlinarith

lemma norm_nonneg (c f : V → ℝ) (hc : ∀ v, 0 ≤ c v) : 0 ≤ normSq c f := by
  apply Finset.sum_nonneg
  intro v hv
  exact mul_nonneg (hc v) (sq_nonneg _)

lemma norm_one (c : V → ℝ) : normSq c (fun _ => 1) = mass c := by
  simp [normSq, mass]

lemma indicator_upper {H J : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ) (x : V)
    (f : V → ℝ) (hJ : 2 ≤ J) (hH : 0 ≤ H) (hc : ∀ v, 0 ≤ c v)
    (hE1 : E (fun _ => 1) = 0) (hmin : Minimizer H (clockTau J) c E x ∅ f) :
    reading H (clockTau J) c E x f ≤ H * mass c / J^2 := by
  have hm : 0 ≤ mass c := Finset.sum_nonneg (fun v _ => hc v)
  have ht := (clock_tau_bounds hJ).2
  have hh : 0 ≤ H * mass c := mul_nonneg hH hm
  have hcomp := hmin.2 (fun _ => 1) (by simp)
  simp only [reading, hE1, norm_one, sub_self, zero_add] at hcomp
  have := mul_le_mul_of_nonneg_left ht hh
  dsimp [reading]
  norm_num at hcomp
  convert (le_trans hcomp (show H / 2 * (clockTau J * mass c) ≤ H * mass c / J^2 by
    convert (div_le_div_of_nonneg_right this (show (0:ℝ) ≤ 2 by norm_num)) using 1 <;> ring)) using 1

lemma small_reading_values {H J : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x : V) (f : V → ℝ) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hE : 0 ≤ E f)
    (hpath : ∀ y, (f x - f y)^2 ≤ H * E f)
    (hsmall : reading H (clockTau J) c E x f ≤ 1/64) :
    7/8 ≤ f x ∧ ∀ y, 1/2 ≤ f y := by
  have ht : 0 ≤ clockTau J := le_trans (by positivity) (clock_tau_bounds hJ).1
  have hn := norm_nonneg c f hc
  have hp : 0 ≤ H / 2 * (E f + clockTau J * normSq c f) := by positivity
  have hs : (1 - f x)^2 ≤ 1/64 := by
    dsimp [reading] at hsmall
    linarith
  have hx : 7/8 ≤ f x := by nlinarith [sq_nonneg (f x - (7/8 : ℝ))]
  refine ⟨hx, ?_⟩
  intro y
  have henergy : H * E f ≤ 1/32 := by
    dsimp [reading] at hsmall
    nlinarith [sq_nonneg (1 - f x), mul_nonneg ht hn]
  have hy := hpath y
  nlinarith [sq_nonneg (f x - f y - (3/8 : ℝ))]

lemma norm_lower (c f : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hf : ∀ v, 1/2 ≤ f v) : mass c / 4 ≤ normSq c f := by
  have h : ∀ v, c v / 4 ≤ c v * (f v)^2 := by
    intro v
    have := mul_nonneg (hc v) (show 0 ≤ (f v)^2 - 1/4 by nlinarith [hf v])
    nlinarith
  calc
    mass c / 4 = ∑ v, c v / 4 := by simp only [mass, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ normSq c f := Finset.sum_le_sum (fun v _ => h v)

lemma calibration_lower {H J : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x : V) (f : V → ℝ) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hE : 0 ≤ E f)
    (hpath : ∀ y, (f x - f y)^2 ≤ H * E f)
    (hsmall : reading H (clockTau J) c E x f ≤ 1/64) : H * mass c ≤ J^2 := by
  have hf := (small_reading_values c E x f hH hJ hc hE hpath hsmall).2
  have hn := norm_lower c f hc hf
  have ht := (clock_tau_bounds hJ).1
  have hJpos : 0 < J^2 := by positivity
  have ht0 : 0 ≤ clockTau J := le_trans (by positivity) ht
  have hm : 0 ≤ mass c := Finset.sum_nonneg (fun v _ => hc v)
  have hn0 := norm_nonneg c f hc
  have hmul := mul_le_mul hn ht (by positivity) hn0
  dsimp [reading] at hsmall
  have hbound : H * (mass c / 4 * (1 / J^2)) ≤ 1/32 := by
    nlinarith [sq_nonneg (1 - f x), mul_nonneg (by linarith : 0 ≤ H) hE]
  have : H * mass c ≤ J^2 / 8 := by
    have hb : (H * mass c / 4) / J^2 ≤ 1/32 := by
      convert hbound using 1; ring
    have hb2 := (div_le_iff₀ hJpos).1 hb
    nlinarith
  nlinarith

lemma target_gap {H τ : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x y : V) (f : V → ℝ) (hH : 0 ≤ H) (hτ : 0 ≤ τ)
    (hc : ∀ v, 0 ≤ c v) (hy : f y = 0)
    (hpath : (f x - f y)^2 ≤ H * E f) :
    1/3 ≤ reading H τ c E x f := by
  have hn := norm_nonneg c f hc
  dsimp [reading]
  rw [hy, sub_zero] at hpath
  nlinarith [sq_nonneg (f x - (2/3 : ℝ)), mul_nonneg (mul_nonneg hH hτ) hn]

/-- Accuracy at the first successful clock implies the small-reading hypothesis. -/
lemma accurate_stop {r estimate : ℝ} (hacc : |estimate - r| ≤ 1/512)
    (hstop : estimate ≤ 1/128) : r ≤ 1/64 := by
  have := (abs_le.mp hacc).1
  linarith

/-- The preceding estimate was above threshold, or the clock is the initial one. -/
lemma calibration_upper {H J : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x : V) (hH : 1 ≤ H) (hJ : 2 ≤ J) (hc : ∀ v, 0 ≤ c v)
    (hm : 1 ≤ mass c) (hE1 : E (fun _ => 1) = 0)
    (hprev : J = 2 ∨ ∃ f estimate, 2 ≤ J/2 ∧
      Minimizer H (clockTau (J/2)) c E x ∅ f ∧
      |estimate - reading H (clockTau (J/2)) c E x f| ≤ 1/512 ∧
      1/128 < estimate) : J^2 ≤ 1024 * H * mass c := by
  rcases hprev with hinit | ⟨f, estimate, hj, hmin, hacc, hfail⟩
  · subst J
    have := mul_le_mul hH hm (by norm_num) (by linarith)
    nlinarith
  · have hup := indicator_upper c E x f hj (by linarith) hc hE1 hmin
    have ha := (abs_le.mp hacc).2
    have hpos : 0 < (J/2)^2 := by positivity
    have hr : (3:ℝ)/512 < reading H (clockTau (J/2)) c E x f := by linarith
    have hb : (3:ℝ)/512 ≤ H * mass c / (J/2)^2 := le_trans (le_of_lt hr) hup
    have hmult := (le_div_iff₀ hpos).1 hb
    nlinarith

/-- With no target in this component, comparison with one at clock 4J gives the gap. -/
lemma absent_gap {H J : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x : V) (f : V → ℝ) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hE1 : E (fun _ => 1) = 0)
    (hvolume : H * mass c ≤ J^2)
    (hmin : Minimizer H (clockTau (4*J)) c E x ∅ f) :
    reading H (clockTau (4*J)) c E x f ≤ 1/16 := by
  have hu := indicator_upper c E x f (show 2 ≤ 4*J by linarith) (by linarith) hc hE1 hmin
  have hp : 0 < (4*J)^2 := by positivity
  apply le_trans hu
  apply (div_le_iff₀ hp).2
  nlinarith

/-- The measured stopping rule yields both sides of the volume calibration.
The current minimizer assumption records the delivered-reading contract; the proof
only needs its accurately estimated value, while the previous clock needs comparison. -/
theorem calibrated_volume {H J : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x : V) (f : V → ℝ) (estimate : ℝ) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hm : 1 ≤ mass c) (hE1 : E (fun _ => 1) = 0)
    (hEf : 0 ≤ E f) (hpath : ∀ y, (f x - f y)^2 ≤ H * E f)
    (_hmin : Minimizer H (clockTau J) c E x ∅ f)
    (hacc : |estimate - reading H (clockTau J) c E x f| ≤ 1/512)
    (hstop : estimate ≤ 1/128)
    (hprev : J = 2 ∨ ∃ g e, 2 ≤ J/2 ∧
      Minimizer H (clockTau (J/2)) c E x ∅ g ∧
      |e - reading H (clockTau (J/2)) c E x g| ≤ 1/512 ∧ 1/128 < e) :
    H * mass c ≤ J^2 ∧ J^2 ≤ 1024 * H * mass c ∧
      7/8 ≤ f x ∧ ∀ y, 1/2 ≤ f y := by
  have hs := accurate_stop hacc hstop
  exact ⟨calibration_lower c E x f hH hJ hc hEf hpath hs,
    calibration_upper c E x hH hJ hc hm hE1 hprev,
    small_reading_values c E x f hH hJ hc hEf hpath hs⟩

/-- A target in the component forces the reading of every feasible minimizer above 1/3. -/
theorem present_minimum_gap {H J : ℝ} (c : V → ℝ) (E : (V → ℝ) → ℝ)
    (x y : V) (T : Set V) (f : V → ℝ) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hy : y ∈ T)
    (hpath : (f x - f y)^2 ≤ H * E f)
    (hmin : Minimizer H (clockTau (4*J)) c E x T f) :
    1/3 ≤ reading H (clockTau (4*J)) c E x f := by
  apply target_gap c E x y f (by linarith) ?_ hc (hmin.1 y hy) hpath
  exact le_trans (by positivity) (clock_tau_bounds (show 2 ≤ 4*J by linarith)).1

end PathPrinting.OnePin
