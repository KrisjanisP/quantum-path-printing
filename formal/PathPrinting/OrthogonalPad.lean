module

public import PathPrinting.BornPad

@[expose] public section
noncomputable section
namespace PathPrinting

variable {I B : Type}

def padVector (e : I ↪ B) (v : I → ℝ) : B → ℝ :=
  Function.extend e v (fun _ => 0)

def padMap (e : I ↪ B) (L : (I → ℝ) →ₗ[ℝ] (I → ℝ)) :
    (B → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun x := Function.extend e (L (x ∘ e)) x
  map_add' x y := by
    ext b
    by_cases hb : ∃ i, e i = b
    · obtain ⟨i, rfl⟩ := hb
      simp only [e.injective.extend_apply, Pi.add_apply]
      have : (x + y) ∘ e = (x ∘ e) + (y ∘ e) := rfl
      rw [this, map_add]
      rfl
    · simp [Function.extend_apply' _ _ _ hb]
  map_smul' c x := by
    ext b
    by_cases hb : ∃ i, e i = b
    · obtain ⟨i, rfl⟩ := hb
      simp only [e.injective.extend_apply, Pi.smul_apply]
      have : (c • x) ∘ e = c • (x ∘ e) := rfl
      rw [this, map_smul]
      rfl
    · simp [Function.extend_apply' _ _ _ hb]

theorem padMap_apply (e : I ↪ B) (L : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (x : B → ℝ) (i : I) : padMap e L x (e i) = L (x ∘ e) i :=
  e.injective.extend_apply _ _ _

theorem padMap_off (e : I ↪ B) (L : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (x : B → ℝ) (b : B) (hb : ¬∃ i, e i = b) : padMap e L x b = x b :=
  Function.extend_apply' _ _ _ hb

theorem padMap_vector (e : I ↪ B) (L : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (v : I → ℝ) : padMap e L (padVector e v) = padVector e (L v) := by
  have hv : padVector e v ∘ e = v := by
    funext i
    change Function.extend e v (fun _ => 0) (e i) = v i
    exact e.injective.extend_apply _ _ _
  funext b
  by_cases hb : ∃ i, e i = b
  · obtain ⟨i, rfl⟩ := hb
    rw [padMap_apply, hv]
    exact (e.injective.extend_apply _ _ _).symm
  · rw [padMap_off e L _ b hb]
    simp [padVector, Function.extend_apply' _ _ _ hb]

variable [Fintype I] [Fintype B]

theorem padMap_energy (e : I ↪ B) (L : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (h : ∀ v, (∑ i, (L v i)^2) = ∑ i, (v i)^2)
    (x : B → ℝ) : (∑ b, (padMap e L x b)^2) = ∑ b, (x b)^2 := by
  classical
  have hs : (∑ i, ((padMap e L x (e i))^2 - (x (e i))^2)) =
      ∑ b, ((padMap e L x b)^2 - (x b)^2) := by
    apply Fintype.sum_of_injective e e.injective
    · intro b hb
      rw [padMap_off e L x b hb]
      simp
    · intro i
      rfl
  have hz : (∑ b, ((padMap e L x b)^2 - (x b)^2)) = 0 := by
    rw [← hs, Finset.sum_sub_distrib]
    simp only [padMap_apply]
    exact sub_eq_zero.mpr (h (x ∘ e))
  rw [Finset.sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

theorem padVector_energy (e : I ↪ B) (v : I → ℝ) :
    (∑ b, (padVector e v b)^2) = ∑ i, (v i)^2 := by
  classical
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro b hb
    simp [padVector, Function.extend_apply' _ _ _ hb]
  · intro i
    rw [padVector, e.injective.extend_apply]

end PathPrinting
