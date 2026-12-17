module

public import PathPrinting.Evolving
public import PathPrinting.WireImage

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Comparison

variable {I J : Type} [Fintype I] [Fintype J]

def place (e : I ↪ J) : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J where
  toFun := fun x => WithLp.toLp 2 (Ripple.inject e x.ofLp)
  map_add' x y := by
    ext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [Ripple.inject_apply]
    · simp [Ripple.inject_outside e _ j hj]
  map_smul' c x := by
    ext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [Ripple.inject_apply]
    · simp [Ripple.inject_outside e _ j hj]

def Tracks (e : I ↪ J) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (W : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) (v : EuclideanSpace ℝ I) :=
  (∀ x, W (place e x) = place e (U x)) ∨ (U v = v ∧ W = 1)

theorem Tracks.run {e : I ↪ J} {U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I}
    {W : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J} {v : EuclideanSpace ℝ I}
    (h : Tracks e U W v) (b k : ℕ) (z : ℝ) (f : Fin k → Bool)
    (j : Fin (2^b)) :
    Comparison.run b z W (hadamard b) k blank f j (place e v) =
      place e (Comparison.run b z U (hadamard b) k blank f j v) := by
  rcases h with h | ⟨hv, rfl⟩
  · let R := fun x y => y = place e x
    have he : Evolves R U W := {
      zero := by simp [R]
      add := by
        intro x y x' y' h h'
        simp only [R] at h h' ⊢
        rw [h, h', map_add]
      smul := by
        intro c x y h
        simp only [R] at h ⊢
        rw [h, map_smul]
      step := by
        intro x y hxy
        simp only [R] at hxy ⊢
        rw [hxy, h] }
    exact he.blank_run b k z rfl f j
  · let R := fun x y => y = place e x ∧ U x = x
    have he : Evolves R U 1 := {
      zero := by simp [R]
      add := by
        intro x y x' y' h h'
        simp only [R] at h h' ⊢
        constructor
        · rw [h.1, h'.1, map_add]
        · rw [map_add, h.2, h'.2]
      smul := by
        intro c x y h
        simp only [R] at h ⊢
        constructor
        · rw [h.1, map_smul]
        · rw [map_smul, h.2]
      step := by
        intro x y h
        simp only [R] at h ⊢
        simp [h.1, h.2] }
    exact (he.blank_run b k z ⟨rfl, hv⟩ f j).1

end PathPrinting.Physical
