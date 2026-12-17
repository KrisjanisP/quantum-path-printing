module

public import PathPrinting.Ideal
public import PathPrinting.Slots
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
noncomputable section

namespace PathPrinting.Slots
open scoped BigOperators RealInnerProductSpace

variable {V A E D : Type} [Fintype V] [Fintype A] [Fintype E] [Fintype D]

def Layout.maskedPotentials (T : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {f | ∀ v ∈ T, f v = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg v hv; simp [hf v hv, hg v hv]
  smul_mem' := by intro a f hf v hv; simp [hf v hv]

def Layout.vertexSpace (L : Layout V A E D) (h α : ℝ) (T : Set V) :
    Submodule ℝ (Space A E D) := (Layout.maskedPotentials T).map (L.lift h α)

omit [Fintype V] [Fintype A] [Fintype E] [Fintype D] in
lemma Layout.mem_vertexSpace (L : Layout V A E D) (h α : ℝ) (T : Set V)
    (r : Space A E D) : r ∈ L.vertexSpace h α T ↔
    ∃ f : V → ℝ, (∀ v ∈ T, f v = 0) ∧ L.lift h α f = r := Iff.rfl

def Layout.vertexProjector (L : Layout V A E D) (h α : ℝ) (T : Set V) :
    Reflection.Projector (Space A E D) := Reflection.projectOnto (L.vertexSpace h α T)

omit [Fintype V] in
lemma Layout.vertex_fixed (L : Layout V A E D) (h α : ℝ) (T : Set V)
    (r : Space A E D) : (L.vertexProjector h α T).map r = r ↔
    ∃ f : V → ℝ, (∀ v ∈ T, f v = 0) ∧ L.lift h α f = r := by
  rw [vertexProjector, Reflection.projectOnto_fixed, L.mem_vertexSpace]

/-- The normalized slot vector supported on the slots owned by `v`. -/
def Layout.column (L : Layout V A E D) (c : V → ℝ) (h : ℝ) (v : V) : Space A E D := by
  classical
  exact WithLp.toLp 2 (fun i => if L.owner i = v then
    (if L.isAux i then 1 / Real.sqrt (2*c v*h) else 1 / Real.sqrt (2*c v)) else 0)

omit [Fintype V] [Fintype A] [Fintype E] [Fintype D] in
lemma Layout.lift_single [DecidableEq V] (L : Layout V A E D) (c : V → ℝ) (h α : ℝ) (v : V)
    (hh : 0 < h) (hc : 0 < c v) :
    L.lift h α (fun u => if u = v then 1 else 0) =
      (α * Real.sqrt (h*c v/2)) • L.column c h v := by
  classical
  have h1 : 0 < h*c v/2 := by positivity
  have h2 : 0 < 2*c v*h := by positivity
  have h3 : 0 < 2*c v := by positivity
  have ha := Real.sq_sqrt (le_of_lt h1)
  have hb := Real.sq_sqrt (le_of_lt h2)
  have hd := Real.sq_sqrt (le_of_lt h3)
  have he := Real.sq_sqrt (le_of_lt hh)
  have ha0 := Real.sqrt_nonneg (h*c v/2)
  have hb0 := Real.sqrt_pos.2 h2
  have hd0 := Real.sqrt_pos.2 h3
  have he0 := Real.sqrt_nonneg h
  have hab : 2 * Real.sqrt (h*c v/2) = Real.sqrt (2*c v*h) := by
    nlinarith
  have had : 2 * Real.sqrt (h*c v/2) = Real.sqrt h * Real.sqrt (2*c v) := by
    have hs : (Real.sqrt h * Real.sqrt (2*c v))^2 = (2 * Real.sqrt (h*c v/2))^2 := by
      rw [mul_pow, he, hd, mul_pow, ha]; ring
    nlinarith [mul_nonneg he0 (le_of_lt hd0)]
  ext i
  simp only [Layout.lift, LinearMap.coe_mk, AddHom.coe_mk, column,
    WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
  by_cases ho : L.owner i = v
  · simp only [ho, ite_true, mul_one]
    by_cases hs : L.isAux i = true
    · simp only [hs, ite_true]
      have hn : Real.sqrt (2*c v*h) ≠ 0 := ne_of_gt hb0
      have heq : Real.sqrt (h*c v/2) = Real.sqrt (2*c v*h) / 2 := by linarith
      rw [heq]
      field_simp
    · simp only [hs, Bool.false_eq_true, ite_false]
      have hn : Real.sqrt (2*c v) ≠ 0 := ne_of_gt hd0
      have heq : Real.sqrt (h*c v/2) = Real.sqrt h * Real.sqrt (2*c v) / 2 := by linarith
      rw [heq]
      field_simp
  · simp [ho]

lemma Layout.column_norm_sq (L : Layout V A E D) (c : V → ℝ) (h : ℝ) (v : V)
    (hv : L.Valid c h) (hh : 0 < h) (hc : 0 < c v) : ‖L.column c h v‖^2 = 1 := by
  classical
  have hl := L.lift_single c h 1 v hh hc
  have hn := L.lift_norm_sq c h 1 hv (le_of_lt hh) (fun u => if u = v then 1 else 0)
  have hs : (∑ u : V, c u * (if u = v then (1 : ℝ) else 0)^2) = c v := by simp
  rw [hs] at hn
  rw [hl, norm_smul, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ h*c v/2)] at hn
  simp only [one_mul, one_pow] at hn
  nlinarith [mul_pos hh hc]

omit [Fintype V] in
lemma Layout.column_inner_zero (L : Layout V A E D) (c : V → ℝ) (h : ℝ)
    (v u : V) (hne : v ≠ u) : ⟪L.column c h v, L.column c h u⟫ = 0 := by
  classical
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hv : L.owner i = v
  · simp [column, hv, hne]
  · simp [column, hv]

lemma Layout.columns_orthonormal (L : Layout V A E D) (c : V → ℝ) (h : ℝ)
    (hv : L.Valid c h) (hh : 0 < h) (hc : ∀ v, 0 < c v) :
    Orthonormal ℝ (L.column c h) := by
  classical
  rw [orthonormal_iff_ite]
  intro v u
  by_cases he : v = u
  · subst u
    simp [L.column_norm_sq c h v hv hh (hc v)]
  · simp [he, L.column_inner_zero c h v u he]

omit [Fintype V] in
lemma Layout.vertexProjector_column_fixed (L : Layout V A E D) (c : V → ℝ)
    (h α : ℝ) (T : Set V) (v : V) (hh : 0 < h) (hc : 0 < c v)
    (hα : α ≠ 0) (hv : v ∉ T) :
    (L.vertexProjector h α T).map (L.column c h v) = L.column c h v := by
  classical
  apply (L.vertex_fixed h α T _).2
  let k := α * Real.sqrt (h*c v/2)
  have hk : k ≠ 0 := mul_ne_zero hα (ne_of_gt (Real.sqrt_pos.2 (by positivity)))
  refine ⟨k⁻¹ • (fun u => if u = v then (1 : ℝ) else 0), ?_, ?_⟩
  · intro u hu
    have huv : u ≠ v := by intro he; subst u; exact hv hu
    simp [huv]
  · rw [map_smul, L.lift_single c h α v hh hc]
    change k⁻¹ • (k • L.column c h v) = _
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul]

omit [Fintype V] in
lemma Layout.column_inner_masked_lift (L : Layout V A E D) (c : V → ℝ)
    (h α : ℝ) (T : Set V) (v : V) (hv : v ∈ T) (f : V → ℝ)
    (hf : ∀ u ∈ T, f u = 0) : ⟪L.lift h α f, L.column c h v⟫ = 0 := by
  classical
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases ho : L.owner i = v
  · simp [Layout.lift, ho, hf v hv]
  · simp [Layout.column, ho]

omit [Fintype V] in
lemma Layout.vertexProjector_column_masked (L : Layout V A E D) (c : V → ℝ)
    (h α : ℝ) (T : Set V) (v : V) (hv : v ∈ T) :
    (L.vertexProjector h α T).map (L.column c h v) = 0 := by
  change (L.vertexSpace h α T).starProjection (L.column c h v) = 0
  rw [Submodule.starProjection_apply_eq_zero_iff]
  intro x hx
  obtain ⟨f, hf, rfl⟩ := (L.mem_vertexSpace h α T x).1 hx
  exact L.column_inner_masked_lift c h α T v hv f hf

omit [Fintype A] [Fintype E] [Fintype D] in
lemma Layout.lift_column_sum (L : Layout V A E D) (c : V → ℝ)
    (h α : ℝ) (hh : 0 < h) (hc : ∀ v, 0 < c v) (f : V → ℝ) :
    L.lift h α f = ∑ v, (f v * (α * Real.sqrt (h*c v/2))) • L.column c h v := by
  classical
  have hf : f = ∑ v : V, f v • (fun u => if u = v then (1 : ℝ) else 0) := by
    funext u
    simp
  conv_lhs => rw [hf]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_smul, L.lift_single c h α v hh (hc v), smul_smul]

lemma Layout.vertexSpace_eq_span (L : Layout V A E D) (c : V → ℝ)
    (h α : ℝ) (T : Set V) (hh : 0 < h) (hc : ∀ v, 0 < c v)
    (hα : α ≠ 0) :
    L.vertexSpace h α T = Submodule.span ℝ (L.column c h '' Tᶜ) := by
  classical
  apply le_antisymm
  · intro r hr
    obtain ⟨f, hf, rfl⟩ := (L.mem_vertexSpace h α T r).1 hr
    rw [L.lift_column_sum c h α hh hc f]
    apply Submodule.sum_mem
    intro v hv
    by_cases hm : v ∈ T
    · simp [hf v hm]
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨v, hm, rfl⟩
  · apply Submodule.span_le.2
    rintro _ ⟨v, hv, rfl⟩
    apply (L.mem_vertexSpace h α T _).2
    exact (L.vertex_fixed h α T _).1
      (L.vertexProjector_column_fixed c h α T v hh (hc v) hα hv)

end PathPrinting.Slots
