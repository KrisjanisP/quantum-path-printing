module

public import PathPrinting.ComplexLift
public import PathPrinting.OrthogonalPad
public import PathPrinting.UnitaryReadout
public import PathPrinting.ReadingBasis

@[expose] public section
noncomputable section
namespace PathPrinting

variable {B X : Type} [Fintype B] {μ : PMF X}

def Measures (U : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (v : EuclideanSpace ℂ B) (r : B → X) (μ : PMF X) : Prop :=
  ‖v‖ = 1 ∧ ∀ x, μ x = ENNReal.ofReal
    (by classical exact ∑ i, if (r i) = x then ‖U v i‖^2 else 0)

theorem BornOn.measures {v : B → ℝ} {r : B → X} (h : BornOn v r μ)
    {U : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B} {x : EuclideanSpace ℂ B}
    (he : U x = realKet v) : Measures U x r μ := by
  constructor
  · rw [← U.norm_map x, he]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [EuclideanSpace.norm_sq_eq,realKet_sq,one_pow]
    exact h.1
  · intro y
    rw [he,h.2 y]
    simp only [realKet_sq]

namespace Forest.WalkReadout
open scoped GraphFlow
variable {V : Type} [Fintype V] (L : WalkReadout V X) (J : ℕ)
  (e : L.Basis J ↪ B)

/-- Evolve on the encoded subspace and leave the complement fixed. -/
def unitary : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  complexLift (padMap e (L.evolve J)) (padMap_energy e _ (L.evolve_energy J))

def ket : EuclideanSpace ℂ B := realKet (padVector e (L.initial J))

theorem unitary_off (x : EuclideanSpace ℂ B) (i : B) (hi : ¬∃ r, e r = i) :
    L.unitary J e x i = x i := by
  change Complex.mk (padMap e (L.evolve J) (fun j => (x j).re) i)
    (padMap e (L.evolve J) (fun j => (x j).im) i) = x i
  rw [padMap_off e _ _ i hi,padMap_off e _ _ i hi]

theorem unitary_ket :
    L.unitary J e (L.ket J e) = realKet (padAmplitude e (L.state J)) := by
  rw [unitary,ket,complexLift_real,padMap_vector,evolve_initial]
  rfl

/-- The symbolic readout, encoded on a single d-qubit register. The
input is the specified one- or two-pin state with all ancillas blank. -/
def OnQubits (d : ℕ) (μ : PMF X) (w : ℕ) : Prop :=
  ∃ e : L.Basis J ↪ (Fin d → Bool),
    Measures (L.unitary J e) (L.ket J e) (padRead e (L.read J) L.null) μ ∧
      w = 2^(Slots.precisionStages J L.prec)-1

theorem OnBits.qubits {L : WalkReadout V X} {J d w : ℕ} (h : L.OnBits J d μ w) :
    L.OnQubits J d μ w := by
  obtain ⟨e,he,hw⟩ := h
  exact ⟨e,he.measures (L.unitary_ket J e),hw⟩

end Forest.WalkReadout
end PathPrinting
