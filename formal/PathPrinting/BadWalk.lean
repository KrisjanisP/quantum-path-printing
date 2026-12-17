module

public import PathPrinting.Expander
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace PathPrinting.BadWalk
open scoped BigOperators RealInnerProductSpace

variable {S : Type*} [Fintype S] [Nonempty S]

local instance : DecidableEq S := Classical.decEq S

/-- The uniform unit vector in the state space. -/
def uniform : EuclideanSpace ℝ S := WithLp.toLp 2 (fun _ => 1 / Real.sqrt (Fintype.card S : ℝ))

def indicator (B : Finset S) : EuclideanSpace ℝ S := by
  classical
  exact WithLp.toLp 2 (fun x => if x ∈ B then 1 else 0)

def mask (B : Finset S) : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S := by
  classical
  refine { toFun := fun z => WithLp.toLp 2 (fun x => if x ∈ B then z x else 0)
           map_add' := ?_, map_smul' := ?_ }
  · intro x y; ext i; simp only [PiLp.add_apply]; split <;> simp_all
  · intro c x; ext i; simp only [PiLp.smul_apply]; split <;> simp_all

omit [Fintype S] [Nonempty S] in
@[simp] lemma mask_apply (B : Finset S) (z : EuclideanSpace ℝ S) (x : S) :
    mask B z x = if x ∈ B then z x else 0 := by
  classical
  rfl

def projector (B : Finset S) : Reflection.Projector (EuclideanSpace ℝ S) where
  map := mask B
  symmetric := by
    classical
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mask_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ B <;> simp [hi]
  idem := by
    classical
    intro x
    ext i
    by_cases hi : i ∈ B <;> simp [mask_apply, hi]

private lemma card_pos : 0 < (Fintype.card S : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := S)

lemma uniform_norm : ‖uniform (S := S)‖ = 1 := by
  have hn : 0 ≤ ‖uniform (S := S)‖ := norm_nonneg _
  have hs : Real.sqrt (Fintype.card S : ℝ) ^ 2 = Fintype.card S := Real.sq_sqrt (le_of_lt card_pos)
  have hne : Real.sqrt (Fintype.card S : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 card_pos)
  have he : ‖uniform (S := S)‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [uniform, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    nlinarith
  nlinarith

lemma projector_uniform_norm_sq (B : Finset S) :
    ‖(projector B).map uniform‖^2 = (B.card : ℝ) / Fintype.card S := by
  classical
  have hs : Real.sqrt (Fintype.card S : ℝ) ^ 2 = Fintype.card S := Real.sq_sqrt (le_of_lt card_pos)
  have hne : Real.sqrt (Fintype.card S : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 card_pos)
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [projector, mask_apply, uniform, ite_pow]
  simp only [zero_pow (by decide : 2 ≠ 0)]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp
  nlinarith

/-- The unnormalised bad-survival vector. No stochasticity is assumed in this definition. -/
def survival (B : Finset S) (T : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S) :
    List ℕ → EuclideanSpace ℝ S
  | [] => indicator B
  | d :: ds => mask B ((T^d) (survival B T ds))

omit [Nonempty S] in
lemma run_eq_survival (B : Finset S) (T : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S)
    (ds : List ℕ) :
    Expander.run (projector B) uniform (ds.map (fun d => T^d)) =
      (1 / Real.sqrt (Fintype.card S : ℝ)) • survival B T ds := by
  classical
  induction ds with
  | nil =>
    ext i
    simp [Expander.run, projector, survival, indicator, uniform, mask_apply]
  | cons d ds ih =>
    simp only [List.map_cons, Expander.run, survival, ih, map_smul]
    rfl

theorem survival_average (B : Finset S)
    (T : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S) (ds : List ℕ) :
    (∑ x, survival B T ds x) / Fintype.card S =
      ⟪uniform, Expander.run (projector B) uniform (ds.map (fun d => T^d))⟫ := by
  have hs : Real.sqrt (Fintype.card S : ℝ) ^ 2 = Fintype.card S := Real.sq_sqrt (le_of_lt card_pos)
  have hne : Real.sqrt (Fintype.card S : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 card_pos)
  rw [run_eq_survival, PiLp.inner_apply]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, uniform, PiLp.toLp_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hc : (Fintype.card S : ℝ) ≠ 0 := ne_of_gt card_pos
  field_simp
  rw [hs]

theorem survival_bound (B : Finset S)
    (T : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hT : Expander.Mixes T uniform ρ)
    (s₀ : ℕ) (ds : List ℕ) (hds : ∀ d ∈ ds, s₀ ≤ d) :
    (∑ x, survival B T ds x) / Fintype.card S ≤
      ((B.card : ℝ) / Fintype.card S) *
        (((B.card : ℝ) / Fintype.card S) + (1 - (B.card : ℝ) / Fintype.card S) * ρ^s₀)^ds.length := by
  have hr0 : 0 ≤ ρ^s₀ := pow_nonneg hρ _
  have hr1 : ρ^s₀ ≤ 1 := pow_le_one₀ hρ hρ1
  have hm : ∀ U ∈ ds.map (fun d => T^d), Expander.Mixes U uniform (ρ^s₀) := by
    intro U hU
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hU
    have ht := hT.pow hρ d
    have hp : ρ^d ≤ ρ^s₀ := pow_le_pow_of_le_one hρ hρ1 (hds d hd)
    exact ⟨ht.1, ht.2.1, fun x hx => (ht.2.2 x hx).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg x))⟩
  have hh := Expander.bad_sequence (projector B) uniform (ρ^s₀) uniform_norm hr0 hr1
    (ds.map (fun d => T^d)) hm
  rw [List.length_map, projector_uniform_norm_sq] at hh
  rw [survival_average]
  exact (le_abs_self _).trans hh

end PathPrinting.BadWalk
