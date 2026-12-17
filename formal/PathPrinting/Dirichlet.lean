module

public import PathPrinting.Voltage
public import PathPrinting.Existence
public import PathPrinting.Clipping

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

/-- Every voltage drop obeys the flow-voltage Cauchy bound. -/
lemma voltage_cauchy {G : Net V E} {x y : V} {f : E → ℝ}
    (hf : UnitFlow G x y f) (v : V → ℝ) :
    (v x - v y)^2 ≤ energy f * energy (grad G v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (grad G v)
  change (∑ i, f i * grad G v i)^2 ≤ energy f * energy (grad G v) at h
  rw [hf v] at h
  exact h

/-- The rescaled electric potential attains the minimum at any real drop. -/
theorem dirichlet_minimum {G : Net V E} {x y : V} {f : E → ℝ}
    (hf : Electric G x y f) (hxy : x ≠ y) (T : ℝ) :
    ∃ u : V → ℝ, u x = T ∧ u y = 0 ∧
      energy (grad G u) = T^2 / energy f ∧
      ∀ v : V → ℝ, v x - v y = T → T^2 / energy f ≤ energy (grad G v) := by
  obtain ⟨p, hp⟩ := hf.2
  have hR : 0 < energy f := energy_pos hf.1 hxy
  have hdrop : p x - p y = energy f := by
    exact potential_diff_eq_energy hf.1 (fun i => Or.inr (congrFun hp i))
  let u : V → ℝ := fun v => (T / energy f) * (p v - p y)
  have hgrad : grad G u = fun i => (T / energy f) * f i := by
    funext i
    rw [congrFun hp i]
    dsimp [grad, u]
    ring
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · dsimp [u]
    rw [hdrop]
    field_simp
  · simp [u]
  · rw [hgrad]
    unfold energy
    simp only [mul_pow, ← Finset.mul_sum]
    have hr : energy f ≠ 0 := ne_of_gt hR
    change (T / energy f)^2 * energy f = T^2 / energy f
    field_simp
  · intro v hv
    apply (div_le_iff₀ hR).2
    have hc := voltage_cauchy hf.1 v
    rw [hv] at hc
    nlinarith

/-- The unit-voltage minimizer can be chosen in the interval [0,1]. -/
theorem dirichlet_unit_clipped {G : Net V E} {x y : V} {f : E → ℝ}
    (hf : Electric G x y f) (hxy : x ≠ y) :
    ∃ u : V → ℝ, u x = 1 ∧ u y = 0 ∧ (∀ v, 0 ≤ u v ∧ u v ≤ 1) ∧
      energy (grad G u) = 1 / energy f ∧
      ∀ v : V → ℝ, v x - v y = 1 → 1 / energy f ≤ energy (grad G v) := by
  obtain ⟨p, hp⟩ := hf.2
  obtain ⟨q, hq, hbounds, hqx, hqy⟩ := exists_clipped_potential hf.1 hp
  have hR : 0 < energy f := energy_pos hf.1 hxy
  have hpdrop : p x - p y = energy f :=
    potential_diff_eq_energy hf.1 (fun i => Or.inr (congrFun hp i))
  let u : V → ℝ := fun v => (q v - p y) / energy f
  have hgrad : grad G u = fun i => f i / energy f := by
    funext i
    rw [congrFun hq i]
    dsimp [grad, u]
    ring
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [u]; rw [hqx, hpdrop]; exact div_self (ne_of_gt hR)
  · simp [u, hqy]
  · intro v
    dsimp [u]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hbounds v).1) (le_of_lt hR)
    · apply (div_le_one hR).2
      linarith [(hbounds v).2]
  · rw [hgrad]
    change (∑ i, (f i / energy f)^2) = 1 / energy f
    simp only [div_eq_mul_inv, mul_pow, ← Finset.sum_mul]
    change energy f * (energy f)⁻¹ ^ 2 = 1 * (energy f)⁻¹
    have hr : energy f ≠ 0 := ne_of_gt hR
    field_simp
  · intro v hv
    have hc := voltage_cauchy hf.1 v
    rw [hv] at hc
    apply (div_le_iff₀ hR).2
    nlinarith

/-- Infeasible unit demand admits a bounded unit-voltage zero-energy separator. -/
theorem dirichlet_infeasible {G : Net V E} {x y : V}
    (hn : ¬ ∃ f, UnitFlow G x y f) :
    ∃ u : V → ℝ, u x = 1 ∧ u y = 0 ∧ (∀ v, 0 ≤ u v ∧ u v ≤ 1) ∧
      energy (grad G u) = 0 := by
  obtain ⟨r, hrx, hry, hrbound, hrgrad⟩ := exists_separator_of_no_unitFlow hn
  let u : V → ℝ := fun v => (r v + 1) / 2
  have hg : grad G u = 0 := by
    funext i
    have h := congrFun hrgrad i
    dsimp [grad] at h
    simp only [Pi.zero_apply] at h ⊢
    dsimp [u, grad]
    linarith
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · simp [u, hrx]
  · simp [u, hry]
  · intro v
    have h := abs_le.mp (hrbound v)
    dsimp [u]
    constructor <;> linarith
  · rw [hg]
    simp [energy]

/-- Pythagoras for a masked electric flow against any competitor supported
    on the same available edges. -/
lemma masked_residual {G : Net V E} {x y : V} {A : Set E} {f g : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (hfA : ∀ i, i ∉ A → f i = 0)
    (hp : ∀ i, i ∈ A → f i = grad G p i)
    (hg : UnitFlow G x y g) (hgA : ∀ i, i ∉ A → g i = 0) :
    energy g = energy f + energy (fun i => g i - f i) := by
  classical
  have hcross : ∑ i, (g i - f i) * f i = 0 := by
    have heq : ∑ i, (g i - f i) * f i = ∑ i, (g i - f i) * grad G p i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · rw [hp i hi]
      · rw [hfA i hi, hgA i hi]
        ring
    rw [heq]
    simp only [sub_mul, Finset.sum_sub_distrib, hg p, hf p, sub_self]
  unfold energy
  rw [← Finset.sum_add_distrib]
  have heq : ∑ i, (g i ^ 2 - (f i ^ 2 + (g i - f i) ^ 2)) = 0 := by
    calc
      _ = 2 * ∑ i, (g i - f i) * f i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hcross]; ring
  rw [Finset.sum_sub_distrib] at heq
  linarith

/-- Restricting available edges cannot reduce electric energy; the restricted
    competitor need only be feasible, not itself electric. -/
theorem masked_energy_mono {G : Net V E} {x y : V} {A B : Set E}
    {f g : E → ℝ} {p : V → ℝ} (hBA : B ⊆ A)
    (hf : UnitFlow G x y f) (hfA : ∀ i, i ∉ A → f i = 0)
    (hp : ∀ i, i ∈ A → f i = grad G p i)
    (hg : UnitFlow G x y g) (hgB : ∀ i, i ∉ B → g i = 0) :
    energy f ≤ energy g := by
  have hgA : ∀ i, i ∉ A → g i = 0 := fun i hi => hgB i (fun hb => hi (hBA hb))
  have h := masked_residual hf hfA hp hg hgA
  have hn := energy_nonneg (fun i => g i - f i)
  linarith

/-- A unit flow supported on a simple path has energy at most the path's
    edge count; hence its electric energy is at most that count. -/
theorem electric_energy_le_ternary_support {G : Net V E} {x y : V} {f t : E → ℝ}
    (hf : Electric G x y f) (ht : UnitFlow G x y t) (S : Finset E)
    (hs : ∀ i, i ∉ S → t i = 0)
    (htval : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) :
    energy f ≤ (S.card : ℝ) := by
  classical
  have hr := residual_identity hf ht
  have hn := energy_nonneg (fun i => t i - f i)
  have htenergy : energy t ≤ (S.card : ℝ) := by
    have hsum : energy t = ∑ i ∈ S, (t i)^2 := by
      unfold energy
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [hs i hi]
    rw [hsum]
    calc
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rcases htval i with h | h | h <;> rw [h] <;> norm_num
      _ = _ := by simp
  linarith

/-- Deleting an edge cannot reduce the energy of an electric unit flow,
    whenever a unit flow avoiding that edge exists. -/
theorem electric_energy_le_avoiding {G : Net V E} {x y : V} {e : E} {f g : E → ℝ}
    (hf : Electric G x y f) (hg : UnitFlow G x y g) (_hge : g e = 0) :
    energy f ≤ energy g := by
  have h := residual_identity hf hg
  have hn := energy_nonneg (fun i => g i - f i)
  linarith
