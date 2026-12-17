module

public import PathPrinting.MiddleEnergy
public import PathPrinting.Dirichlet
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]
local instance : DecidableEq E := Classical.decEq E

/-- The network obtained by retaining the edges outside S. -/
def restrictedNet (G : Net V E) (S : Finset E) : Net V {e : E // e ∉ S} where
  tail e := G.tail e.1
  head e := G.head e.1

/-- Extend a flow on the retained edges by zero. -/
def extendRestricted (S : Finset E) (f : {e : E // e ∉ S} → ℝ) (e : E) : ℝ :=
  if h : e ∉ S then f ⟨e, h⟩ else 0

lemma restricted_sum (S : Finset E) (a : E → ℝ) :
    (∑ e ∈ Sᶜ, a e) = ∑ e : {e : E // e ∉ S}, a e.1 := by
  apply Finset.sum_subtype
  simp

lemma extendRestricted_unitFlow {G : Net V E} {x y : V} {S : Finset E}
    {f : {e : E // e ∉ S} → ℝ} (hf : UnitFlow (restrictedNet G S) x y f) :
    UnitFlow G x y (extendRestricted S f) := by
  intro q
  have hs : (∑ e, extendRestricted S f e * grad G q e) =
      ∑ e ∈ Sᶜ, extendRestricted S f e * grad G q e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hi' : i ∈ S := by simpa using hi
    simp [extendRestricted, hi']
  rw [hs, restricted_sum]
  have heq : (∑ e : {e : E // e ∉ S}, extendRestricted S f e.1 * grad G q e.1) =
      ∑ e, f e * grad (restrictedNet G S) q e := by
    apply Finset.sum_congr rfl
    intro e _
    simp [extendRestricted, e.property, grad, restrictedNet]
  rw [heq]
  exact hf q

lemma extendRestricted_energy {S : Finset E} (f : {e : E // e ∉ S} → ℝ) :
    energy (extendRestricted S f) = energy f := by
  unfold energy
  have hs : (∑ e, (extendRestricted S f e)^2) =
      ∑ e ∈ Sᶜ, (extendRestricted S f e)^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hi' : i ∈ S := by simpa using hi
    simp [extendRestricted, hi']
  rw [hs, restricted_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [extendRestricted, e.property]

/-- A lower bound for all flows avoiding S yields a clipped unit voltage
    with complementary energy at most 1/R, also when deletion disconnects. -/
theorem deletion_voltage {G : Net V E} {x y : V} (hxy : x ≠ y)
    (S : Finset E) {R : ℝ} (hR : 0 < R)
    (hlower : ∀ z, UnitFlow G x y z → (∀ e ∈ S, z e = 0) → R ≤ energy z) :
    ∃ u : V → ℝ, u x - u y = 1 ∧ (∀ v, 0 ≤ u v ∧ u v ≤ 1) ∧
      (∑ e ∈ Sᶜ, (grad G u e)^2) ≤ 1 / R := by
  classical
  let H := restrictedNet G S
  have henergy (u : V → ℝ) : energy (grad H u) = ∑ e ∈ Sᶜ, (grad G u e)^2 := by
    unfold energy
    rw [restricted_sum]
    rfl
  by_cases hex : ∃ f, UnitFlow H x y f
  · obtain ⟨t, ht⟩ := hex
    obtain ⟨f, hf⟩ := exists_electric ht
    have hz : ∀ e ∈ S, extendRestricted S f e = 0 := by
      intro e he
      simp [extendRestricted, he]
    have hbound : R ≤ energy f := by
      have hh := hlower (extendRestricted S f) (extendRestricted_unitFlow hf.1) hz
      rwa [extendRestricted_energy] at hh
    obtain ⟨u, hux, huy, hub, huenergy, _⟩ := dirichlet_unit_clipped hf hxy
    refine ⟨u, by linarith, hub, ?_⟩
    rw [← henergy, huenergy]
    exact one_div_le_one_div_of_le hR hbound
  · obtain ⟨u, hux, huy, hub, huenergy⟩ := dirichlet_infeasible hex
    refine ⟨u, by linarith, hub, ?_⟩
    rw [← henergy, huenergy]
    positivity

/-- Deleted-network energy lower bounds imply the disjoint-set middle-energy
    bound. The geometric choice of sets and all deletion bounds are inputs. -/
theorem ball_middle_energy {ι : Type*} {G : Net V E} {x y : V} {F : E → ℝ}
    (hxy : x ≠ y) (hF : UnitFlow G x y F) (K : Finset ι) (S : ι → Finset E)
    {α ℓ A g : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) (hA : 0 < A) (hg : 0 < g)
    (hdisj : (↑K : Set ι).PairwiseDisjoint S)
    (hcard : ∀ k ∈ K, ((S k).card : ℝ) ≤ A^2)
    (hcount : ℓ / (8 * g) ≤ (K.card : ℝ))
    (hFbound : energy F ≤ (1 + α / 4) * ℓ)
    (hdelete : ∀ k ∈ K, ∀ z, UnitFlow G x y z → (∀ e ∈ S k, z e = 0) →
      (1 + α / 2) * ℓ ≤ energy z) :
    let ν := 1 - Real.sqrt ((1 + α / 4) / (1 + α / 2))
    (ν^2 / (8 * g * A^2)) * ℓ ≤ ∑ e ∈ K.biUnion S, (F e)^2 ∧
    (ν^2 / (8 * g * A^2)) * ℓ ≤ energy F := by
  let r : ℝ := (1 + α / 4) / (1 + α / 2)
  let ν : ℝ := 1 - Real.sqrt r
  have hnum : 0 < 1 + α / 4 := by linarith
  have hden : 0 < 1 + α / 2 := by linarith
  have hr0 : 0 ≤ r := div_nonneg (le_of_lt hnum) (le_of_lt hden)
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_one hden).2
    linarith
  have hsqrt0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt r ≤ 1 := by
    nlinarith [Real.sq_sqrt hr0]
  have hν0 : 0 ≤ ν := by dsimp [ν]; linarith
  have hν1 : ν ≤ 1 := by dsimp [ν]; linarith
  have hR : 0 < (1 + α / 2) * ℓ := mul_pos hden hℓ
  have hsq : (1 - ν)^2 = r := by
    dsimp [ν]
    simpa using Real.sq_sqrt hr0
  have hratio : ((1 + α / 4) * ℓ) * (1 / ((1 + α / 2) * ℓ)) = r := by
    dsimp [r]
    field_simp
  have hpot : ∀ k ∈ K, ∃ u : V → ℝ, u x - u y = 1 ∧
      (∀ v, 0 ≤ u v ∧ u v ≤ 1) ∧
      energy F * (∑ e ∈ (S k)ᶜ, (grad G u e)^2) ≤ (1 - ν)^2 := by
    intro k hk
    obtain ⟨u, hu, hub, huenergy⟩ := deletion_voltage hxy (S k) hR (hdelete k hk)
    refine ⟨u, hu, hub, ?_⟩
    have he0 := energy_nonneg F
    have hcomp : 0 ≤ ∑ e ∈ (S k)ᶜ, (grad G u e)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ ≤ ((1 + α / 4) * ℓ) * (1 / ((1 + α / 2) * ℓ)) :=
        mul_le_mul hFbound huenergy hcomp (le_of_lt (mul_pos hnum hℓ))
      _ = r := hratio
      _ = (1 - ν)^2 := hsq.symm
  exact middle_energy_disjoint hF K S hν0 hν1 hA hg hdisj hcard hcount hpot
