module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

namespace PathPrinting.Reflection
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Projector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  map : H →ₗ[ℝ] H
  symmetric : ∀ x y, ⟪map x, y⟫ = ⟪x, map y⟫
  idem : ∀ x, map (map x) = map x

def reflect (P : Projector H) (x : H) : H := (2 : ℝ) • P.map x - x

def walk (P Q : Projector H) (x : H) : H := reflect P (x - (2 : ℝ) • Q.map x)

def objective (P : Projector H) (w r : H) (τ : ℝ) : ℝ :=
  ‖w - (2 : ℝ) • P.map r‖ ^ 2 + τ * ‖r‖ ^ 2

lemma projector_inner (P : Projector H) (x y : H) :
    ⟪P.map x, P.map y⟫ = ⟪x, P.map y⟫ := by
  rw [P.symmetric, P.idem]

lemma reflect_norm_sq (P : Projector H) (x : H) :
    ‖reflect P x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [reflect, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, projector_inner, real_inner_comm (P.map x) x]
  ring

lemma walk_norm_sq (P Q : Projector H) (x : H) :
    ‖walk P Q x‖ ^ 2 = ‖x‖ ^ 2 := by
  unfold walk
  rw [reflect_norm_sq]
  have h := reflect_norm_sq Q x
  have he : x - (2 : ℝ) • Q.map x = -(reflect Q x) := by
    simp only [reflect]
    module
  rw [he, norm_neg]
  exact h

lemma resolution_inner (P Q : Projector H) (w y : H) (z : ℝ)
    (hw : P.map w = w)
    (hy : y = (1-z) • w + z • walk P Q y)
    (v : H) (hv : Q.map v = v) :
    (1-z)^2 * ⟪v, Q.map y⟫ + 4*z*⟪P.map v, Q.map y⟫ =
      (1-z)*(1+z)*⟪v,w⟫ := by
  have h1 := congrArg (fun t : H => ⟪reflect P v, t⟫) hy
  have h2 := congrArg (fun t : H => ⟪P.map v, t⟫) hy
  have hpv := projector_inner P v y
  have hpq := projector_inner P v (Q.map y)
  have hvq := Q.symmetric v y
  have hvw := P.symmetric v w
  rw [hv] at hvq
  rw [hw] at hvw
  simp only [walk, reflect, map_sub, map_smul,
    inner_add_right, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left] at h1 h2
  simp only [hpv, hpq, hvq, hvw, ← P.symmetric v y, ← P.symmetric v (Q.map y)] at h1 h2
  have ha : 2*⟪P.map v,y⟫ = (1-z)*(⟪v,Q.map y⟫+⟪v,w⟫) := by nlinarith [h1]
  have hb : (1-z)*⟪P.map v,y⟫ = (1-z)*⟪v,w⟫-2*z*⟪P.map v,Q.map y⟫ := by nlinarith [h2]
  nlinarith [mul_assoc (1-z) 2 ⟪P.map v,y⟫, congrArg (fun t : ℝ => (1-z)*t) ha]


def witness (Q : Projector H) (z : ℝ) (y : H) : H :=
  (2*z / ((1-z)*(1+z))) • Q.map y

def penalty (z : ℝ) : ℝ := (1-z)^2 / z

lemma witness_fixed (Q : Projector H) (z : ℝ) (y : H) :
    Q.map (witness Q z y) = witness Q z y := by
  simp [witness, Q.idem]

lemma witness_normal (P Q : Projector H) (w y : H) (z : ℝ)
    (hz : 0 < z) (hz1 : z < 1) (hw : P.map w = w)
    (hy : y = (1-z) • w + z • walk P Q y)
    (v : H) (hv : Q.map v = v) :
    penalty z * ⟪v, witness Q z y⟫ + 4 * ⟪P.map v, witness Q z y⟫ = 2 * ⟪v, w⟫ := by
  have h := resolution_inner P Q w y z hw hy v hv
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hm : 1-z ≠ 0 := by linarith
  have hp : 1+z ≠ 0 := by linarith
  simp only [penalty, witness, real_inner_smul_right]
  field_simp
  nlinarith

/-- The normal equation yields an exact quadratic residual decomposition. -/
lemma objective_residual (P Q : Projector H) (w r s : H) (τ : ℝ)
    (hw : P.map w = w) (hr : Q.map r = r) (hs : Q.map s = s)
    (normal : ∀ v, Q.map v = v →
      τ * ⟪v, r⟫ + 4 * ⟪P.map v, r⟫ = 2 * ⟪v, w⟫) :
    objective P w s τ = objective P w r τ +
      (4 * ‖P.map (s-r)‖^2 + τ * ‖s-r‖^2) := by
  have hfixed : Q.map (s-r) = s-r := by simp [map_sub, hr, hs]
  have hn := normal (s-r) hfixed
  simp only [map_sub, inner_sub_left] at hn
  unfold objective
  simp only [← real_inner_self_eq_norm_sq, map_sub, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  have hp := projector_inner P s r
  have hps := projector_inner P s s
  have hpr := projector_inner P r r
  have hcross := P.symmetric s r
  have hcross2 := P.symmetric r s
  have hcomm1 := real_inner_comm (P.map s) w
  have hcomm2 := real_inner_comm (P.map r) w
  have hcomm3 := real_inner_comm s r
  have hcomm4 := real_inner_comm (P.map s) (P.map r)
  have hcomm5 := real_inner_comm (P.map r) s
  have hcomm6 := real_inner_comm (P.map r) w
  have hcomm7 := real_inner_comm (P.map r) r
  have hw1 := P.symmetric s w
  have hw2 := P.symmetric r w
  rw [hw] at hw1 hw2
  rw [hcomm3]
  nlinarith

lemma objective_minimum_of_normal (P Q : Projector H) (w r : H) (τ : ℝ)
    (hτ : 0 ≤ τ) (hw : P.map w = w) (hr : Q.map r = r)
    (normal : ∀ v, Q.map v = v →
      τ * ⟪v, r⟫ + 4 * ⟪P.map v, r⟫ = 2 * ⟪v, w⟫)
    (s : H) (hs : Q.map s = s) : objective P w r τ ≤ objective P w s τ := by
  rw [objective_residual P Q w r s τ hw hr hs normal]
  have := mul_nonneg hτ (sq_nonneg ‖s-r‖)
  nlinarith [sq_nonneg ‖P.map (s-r)‖]

lemma reading_identity (P Q : Projector H) (w y : H) (z : ℝ)
    (hz : 0 < z) (hz1 : z < 1) (hw : P.map w = w)
    (hy : y = (1-z) • w + z • walk P Q y) :
    ‖y‖^2 = ‖w‖^2 - 2*⟪w, witness Q z y⟫ := by
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hm : 1-z ≠ 0 := by linarith
  have hp : 1+z ≠ 0 := by linarith
  have hr : y - (1-z) • w = z • walk P Q y := by
    calc
      _ = ((1-z) • w + z • walk P Q y) - (1-z) • w := congrArg (fun t : H => t - (1-z) • w) hy
      _ = _ := by abel
  have hn := congrArg (fun t : H => ‖t‖^2) hr
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1-z), abs_of_pos hz, mul_pow, mul_pow, walk_norm_sq] at hn
  simp only [real_inner_smul_right] at hn
  rw [real_inner_comm w y] at hn
  have hc := congrArg (fun t : H => ⟪w, t⟫) hy
  have hsym := P.symmetric w y
  have hsymq := P.symmetric w (Q.map y)
  rw [hw] at hsym hsymq
  simp only [walk, reflect, map_sub, map_smul, inner_add_right, inner_sub_right,
    real_inner_smul_right] at hc
  rw [← hsym, ← hsymq] at hc
  rw [real_inner_self_eq_norm_sq] at hc
  simp only [witness, real_inner_smul_right]
  field_simp
  nlinarith [congrArg (fun t : ℝ => (1-z)*t) hc]

/-- The geometric reading is the minimum over the range of the second projector. -/
theorem reading_is_minimum (P Q : Projector H) (w y : H) (z : ℝ)
    (hz : 0 < z) (hz1 : z < 1) (hw : P.map w = w)
    (hy : y = (1-z) • w + z • walk P Q y) :
    Q.map (witness Q z y) = witness Q z y ∧
    objective P w (witness Q z y) (penalty z) = ‖y‖^2 ∧
    ∀ s, Q.map s = s → ‖y‖^2 ≤ objective P w s (penalty z) := by
  let r := witness Q z y
  have hr : Q.map r = r := witness_fixed Q z y
  have normal : ∀ v, Q.map v = v →
      penalty z * ⟪v, r⟫ + 4 * ⟪P.map v, r⟫ = 2 * ⟪v, w⟫ :=
    witness_normal P Q w y z hz hz1 hw hy
  have ht : 0 ≤ penalty z := by unfold penalty; positivity
  have hn := normal r hr
  have hp := projector_inner P r r
  have hc := real_inner_comm (P.map r) r
  have hw1 := P.symmetric r w
  rw [hw] at hw1
  have hw2 := real_inner_comm w (P.map r)
  have hw3 := real_inner_comm r w
  have hv := reading_identity P Q w y z hz hz1 hw hy
  have he : objective P w r (penalty z) = ‖y‖^2 := by
    unfold objective
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [hc] at hp
    change ‖y‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, r⟫ at hv
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hv
    nlinarith
  refine ⟨hr, he, ?_⟩
  intro s hs
  rw [← he]
  exact objective_minimum_of_normal P Q w r (penalty z) ht hw hr normal s hs

end PathPrinting.Reflection
