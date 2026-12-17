module

public import PathPrinting.Flow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]
local instance : DecidableEq E := Classical.decEq E

/-- Duality forces current through the selected edges when the voltage energy
    on the complementary edges is sufficiently small. -/
theorem middle_current_bound {G : Net V E} {x y : V} {F : E → ℝ} (hF : UnitFlow G x y F)
    (S : Finset E) (u : V → ℝ) {ν : ℝ} (_hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hu : u x - u y = 1) (hub : ∀ v, 0 ≤ u v ∧ u v ≤ 1)
    (henergy : energy F * (∑ e ∈ Sᶜ, (grad G u e)^2) ≤ (1 - ν)^2) :
    ν ≤ ∑ e ∈ S, |F e| := by
  have hgrad (i : E) : |grad G u i| ≤ 1 := by
    have ht := hub (G.tail i)
    have hh := hub (G.head i)
    rw [abs_le]
    dsimp [grad]
    constructor <;> linarith
  have hs : (∑ e ∈ S, F e * grad G u e) ≤ ∑ e ∈ S, |F e| := by
    apply Finset.sum_le_sum
    intro i hi
    have hmul := le_abs_self (F i * grad G u i)
    rw [abs_mul] at hmul
    have hfg := mul_le_mul_of_nonneg_left (hgrad i) (abs_nonneg (F i))
    nlinarith
  have hnon : 0 ≤ ∑ e ∈ Sᶜ, (grad G u e)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpart : (∑ e ∈ Sᶜ, (F e)^2) ≤ energy F := by
    unfold energy
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sᶜ F (grad G u)
  have hcs' : (∑ e ∈ Sᶜ, F e * grad G u e)^2 ≤ (1 - ν)^2 := by
    calc
      _ ≤ (∑ e ∈ Sᶜ, (F e)^2) * (∑ e ∈ Sᶜ, (grad G u e)^2) := hcs
      _ ≤ energy F * (∑ e ∈ Sᶜ, (grad G u e)^2) := mul_le_mul_of_nonneg_right hpart hnon
      _ ≤ (1 - ν)^2 := henergy
  have hc : (∑ e ∈ Sᶜ, F e * grad G u e) ≤ 1 - ν := by
    nlinarith [sq_nonneg ((∑ e ∈ Sᶜ, F e * grad G u e) + (1 - ν))]
  have hsplit : (∑ e ∈ S, F e * grad G u e) +
      (∑ e ∈ Sᶜ, F e * grad G u e) = 1 := by
    rw [Finset.sum_add_sum_compl S]
    exact (hF u).trans hu
  linarith

omit [Fintype E] in
/-- A current lower bound on a finite set gives its quadratic energy bound. -/
theorem middle_set_energy {F : E → ℝ} (S : Finset E) {ν : ℝ}
    (hν : 0 ≤ ν) (hcurrent : ν ≤ ∑ e ∈ S, |F e|) :
    ν^2 ≤ (S.card : ℝ) * ∑ e ∈ S, (F e)^2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun e => |F e|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have habs : 0 ≤ ∑ e ∈ S, |F e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

/-- Disjoint selected sets with dual certificates contribute additive energy.
    The potentials and spacing/cardinality facts are supplied as hypotheses. -/
theorem middle_energy_disjoint {ι : Type*} {G : Net V E} {x y : V} {F : E → ℝ}
    (hF : UnitFlow G x y F) (K : Finset ι) (S : ι → Finset E)
    {ν A g ℓ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hA : 0 < A) (_hg : 0 < g)
    (hdisj : (↑K : Set ι).PairwiseDisjoint S)
    (hcard : ∀ k ∈ K, ((S k).card : ℝ) ≤ A^2)
    (hcount : ℓ / (8 * g) ≤ (K.card : ℝ))
    (hpot : ∀ k ∈ K, ∃ u : V → ℝ, u x - u y = 1 ∧
      (∀ v, 0 ≤ u v ∧ u v ≤ 1) ∧
      energy F * (∑ e ∈ (S k)ᶜ, (grad G u e)^2) ≤ (1 - ν)^2) :
    (ν^2 / (8 * g * A^2)) * ℓ ≤ ∑ e ∈ K.biUnion S, (F e)^2 ∧
    (ν^2 / (8 * g * A^2)) * ℓ ≤ energy F := by
  have hA2 : 0 < A^2 := sq_pos_of_pos hA
  have hsingle (k : ι) (hk : k ∈ K) : ν^2 / A^2 ≤ ∑ e ∈ S k, (F e)^2 := by
    obtain ⟨u, hu, hub, henergy⟩ := hpot k hk
    have hc := middle_current_bound hF (S k) u hν0 hν1 hu hub henergy
    have he := middle_set_energy (S k) hν0 hc
    have hsum : 0 ≤ ∑ e ∈ S k, (F e)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (div_le_iff₀ hA2).2
    calc
      ν^2 ≤ ((S k).card : ℝ) * ∑ e ∈ S k, (F e)^2 := he
      _ ≤ A^2 * ∑ e ∈ S k, (F e)^2 := mul_le_mul_of_nonneg_right (hcard k hk) hsum
      _ = (∑ e ∈ S k, (F e)^2) * A^2 := mul_comm _ _
  have hsum : (K.card : ℝ) * (ν^2 / A^2) ≤ ∑ e ∈ K.biUnion S, (F e)^2 := by
    rw [Finset.sum_biUnion hdisj]
    calc
      _ = ∑ _k ∈ K, ν^2 / A^2 := by simp
      _ ≤ _ := Finset.sum_le_sum hsingle
  have hr : 0 ≤ ν^2 / A^2 := div_nonneg (sq_nonneg ν) (le_of_lt hA2)
  have hcount' := mul_le_mul_of_nonneg_right hcount hr
  have hid : (ℓ / (8 * g)) * (ν^2 / A^2) = (ν^2 / (8 * g * A^2)) * ℓ := by
    ring
  rw [hid] at hcount'
  have hb : (ν^2 / (8 * g * A^2)) * ℓ ≤ ∑ e ∈ K.biUnion S, (F e)^2 := le_trans hcount' hsum
  refine ⟨hb, hb.trans ?_⟩
  unfold energy
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
