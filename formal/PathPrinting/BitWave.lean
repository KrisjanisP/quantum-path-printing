module

public import PathPrinting.BitBoot
public import PathPrinting.ResolventLift

@[expose] public section
noncomputable section
namespace PathPrinting.Bits

open Comparison Slots
variable {b k : ℕ} {I B H : Type} [Fintype I] [Fintype B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every list of output thresholds gives an isometry, even if the
arithmetic program is incorrect. -/
theorem Chain.energy_eq (p : Chain b k) (U : H →L[ℝ] H) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (m : Memory b) (x : Wave b k H) : energy (p.evolve U m x) = energy x := by
  induction p generalizing m with
  | nil => rfl
  | next q p ih =>
    rw [Chain.evolve,stack_energy,LinearMap.comp_apply,ih,branch_energy _ _ _ _ hu]

variable (d : Driver b k) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
  (hu : ∀ v, ‖U v‖ = ‖v‖) (m : Memory b) (e : Ancillas b k × I ↪ B)

def Driver.realMap : (Ancillas b k × I → ℝ) →ₗ[ℝ] (Ancillas b k × I → ℝ) :=
  (amplitudes b k I).conj (d.evolve U m)

include hu in
theorem Driver.realMap_energy (v : Ancillas b k × I → ℝ) :
    (∑ i, (d.realMap U m v i)^2) = ∑ i, (v i)^2 := by
  simp only [realMap,Driver.evolve,LinearEquiv.conj_apply_apply]
  rw [amplitudes_energy,Chain.energy_eq _ _ hu,← amplitudes_energy,
    LinearEquiv.apply_symm_apply]

def Driver.unitary (hu : ∀ v, ‖U v‖ = ‖v‖) (m : Memory b) (e : Ancillas b k × I ↪ B) :
    EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  complexLift (padMap e (d.realMap U m)) (padMap_energy e _ (d.realMap_energy U hu m))

theorem Driver.Valid.unitary_eq {d : Driver b k} {s : ClockIn b} (h : d.Valid s)
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (m : Memory b) (e : Ancillas b k × I ↪ B) :
    d.unitary U hu m e = paddedCircuit e (1-1/(s.val:ℝ)) U hu := by
  have hr : d.realMap U m = registerMap b k (1-1/(s.val:ℝ)) U := by
    rw [realMap,registerMap,h.evolve_eq]
  unfold Driver.unitary paddedCircuit
  congr 2

end PathPrinting.Bits
