module

public import PathPrinting.WaveAmplitudes
public import PathPrinting.WalkReadout

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.WalkReadout

open Slots Comparison
open scoped GraphFlow
variable {V X : Type} [Fintype V] (L : WalkReadout V X) (J : ℕ)

def walk : EuclideanSpace ℝ L.Slot →L[ℝ] EuclideanSpace ℝ L.Slot :=
  Reflection.walkCLM (edgeProjector L.A L.G.edgeSet L.Spares)
    (L.layout.vertexProjector L.h L.α L.target)

theorem walk_norm (v : EuclideanSpace ℝ L.Slot) : ‖L.walk v‖ = ‖v‖ := by
  rw [walk, Reflection.walkCLM_apply, Reflection.walk_norm]

def initial : L.Basis J → ℝ :=
  input (precisionBits J L.prec) (precisionStages J L.prec)
    (start L.G.edgeSet L.Spares L.α L.s)

theorem initial_apply (r : L.Basis J) : L.initial J r =
    if r.1 = zeroAncillas _ _ then start L.G.edgeSet L.Spares L.α L.s r.2 else 0 :=
  input_apply _ _

def evolve : (L.Basis J → ℝ) →ₗ[ℝ] (L.Basis J → ℝ) :=
  registerMap (precisionBits J L.prec) (precisionStages J L.prec) (1-1/J) L.walk

theorem evolve_energy (v : L.Basis J → ℝ) :
    (∑ i, (L.evolve J v i)^2) = ∑ i, (v i)^2 :=
  registerMap_energy _ _ _ _ L.walk_norm v

theorem evolve_initial :
    L.evolve J (L.initial J) = fun r => L.state J r.1 r.2 := by
  funext r
  exact registerMap_input _ _ (1-1/J) L.walk (start L.G.edgeSet L.Spares L.α L.s) r

end PathPrinting.Forest.WalkReadout
