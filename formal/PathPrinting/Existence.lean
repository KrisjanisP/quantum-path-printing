module

public import PathPrinting.Flow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

/-- Gradients restricted to an arbitrary set of available edges. -/
def maskedGrad (G : Net V E) (A : Set E) : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E := by
  classical
  refine {
    toFun := fun p => WithLp.toLp 2 (fun i => if i ∈ A then grad G p i else 0)
    map_add' := ?_
    map_smul' := ?_ }
  · intro p q
    ext i
    simp only [PiLp.add_apply, Pi.add_apply, grad]
    split_ifs <;> ring
  · intro c p
    ext i
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, grad]
    split_ifs <;> ring

/-- A feasible flow supported on A has a unit-flow representative that is a
    gradient on A and zero elsewhere. No finiteness of V is needed. -/
theorem exists_masked_electric {G : Net V E} {x y : V} (A : Set E)
    {t : E → ℝ} (ht : UnitFlow G x y t) (htA : ∀ i, i ∉ A → t i = 0) :
    ∃ f : E → ℝ, UnitFlow G x y f ∧ (∀ i, i ∉ A → f i = 0) ∧
      ∃ p : V → ℝ, ∀ i, i ∈ A → f i = grad G p i := by
  classical
  let K := (maskedGrad G A).range
  let u : EuclideanSpace ℝ E := WithLp.toLp 2 t
  let w : K := K.orthogonalProjectionOnto u
  obtain ⟨p, hp⟩ := w.property
  let f : E → ℝ := fun i => (w : EuclideanSpace ℝ E) i
  have hw : ∀ i, f i = if i ∈ A then grad G p i else 0 := by
    intro i
    have := congrArg (fun z : EuclideanSpace ℝ E => z i) hp
    simpa [f, maskedGrad] using this.symm
  refine ⟨f, ?_, ?_, p, ?_⟩
  · intro q
    have hinner := K.inner_orthogonalProjectionOnto_eq_of_mem_right
      (⟨maskedGrad G A q, ⟨q, rfl⟩⟩ : K) u
    have hs : (∑ i, f i * (if i ∈ A then grad G q i else 0)) =
        ∑ i, t i * (if i ∈ A then grad G q i else 0) := by
      change inner ℝ (w : EuclideanSpace ℝ E) (maskedGrad G A q) =
        inner ℝ u (maskedGrad G A q) at hinner
      have hm (i : E) : (maskedGrad G A q) i =
          if i ∈ A then grad G q i else 0 := by
        rfl
      simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        hm, PiLp.toLp_apply, f, u, mul_comm] using hinner
    have hfmask : ∑ i, f i * (if i ∈ A then grad G q i else 0) =
        ∑ i, f i * grad G q i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp [hi]
      · simp [hi, hw i]
    have htmask : ∑ i, t i * (if i ∈ A then grad G q i else 0) =
        ∑ i, t i * grad G q i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp [hi]
      · simp [hi, htA i hi]
    rw [hfmask, htmask, ht q] at hs
    exact hs
  · intro i hi
    simp [hw i, hi]
  · intro i hi
    simp [hw i, hi]

/-- Feasibility implies the existence of an electric unit flow. -/
theorem exists_electric {G : Net V E} {x y : V} {t : E → ℝ}
    (ht : UnitFlow G x y t) : ∃ f, Electric G x y f := by
  obtain ⟨f, hf, _, p, hp⟩ := exists_masked_electric (G := G) (Set.univ : Set E) ht
    (by intro i hi; exact (hi (Set.mem_univ i)).elim)
  refine ⟨f, hf, p, ?_⟩
  funext i
  exact hp i (Set.mem_univ i)

/-- Feasibility avoiding one edge implies an electric flow on all other edges. -/
theorem exists_electric_deleted {G : Net V E} {x y : V} {t : E → ℝ} (e : E)
    (ht : UnitFlow G x y t) (hte : t e = 0) :
    ∃ f, UnitFlow G x y f ∧ f e = 0 ∧
      ∃ p, ∀ i, i ≠ e → f i = grad G p i := by
  classical
  let A : Set E := {i | i ≠ e}
  have htA : ∀ i, i ∉ A → t i = 0 := by
    intro i hi
    have : i = e := by simpa [A] using hi
    simpa [this] using hte
  obtain ⟨f, hf, hz, p, hp⟩ := exists_masked_electric A ht htA
  refine ⟨f, hf, hz e (by simp [A]), p, ?_⟩
  intro i hi
  exact hp i hi
