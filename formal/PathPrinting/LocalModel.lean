module

public import PathPrinting.LocalStage

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred

/-- Local steps, writes, queries and halts. A live control either has
a local instrument, or issues one query and transfers to `after`.
`none` as a control means permanent halt. An instruction receives no
access to the stream or to the vector of amplitudes as classical data. -/
structure Machine (I A H B C V : Type) [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  init : Option C
  start : Bank I H
  normalized : ‖start‖ = 1
  instruction : C → Option (Stage (Bank I H) B C V)
  query : C → A → H ≃ₗᵢ[ℂ] H
  after : C → Option C
  pad : B

namespace Machine
variable {I A H B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : Machine I A H B C V)

abbrev Reward (I H C V : Type) := Option C × List V → Bank I H → ℝ

def fetch (o : I → A) (c : C) (v : Bank I H) : Bank I H :=
  WithLp.toLp 2 fun i => m.query c (o i) (v i)

/-- Run at most j consecutive local instructions up to the next query
or halt. With no fuel, pass the current state to the boundary payoff. -/
def gap : ℕ → Reward I H C V → Reward I H C V
  | 0, f => f
  | j+1, f => fun z v =>
    match z.1.bind m.instruction with
    | none => f z v
    | some g => g.eval z.2 v (gap j f)

theorem gap_zero (j : ℕ) {f : Reward I H C V} (hf : ∀ z, f z 0 = 0)
    (z : Option C × List V) : m.gap j f z 0 = 0 := by
  induction j generalizing z with
  | zero => exact hf z
  | succ j ih =>
    simp only [gap]
    split
    · exact hf z
    · simp [Stage.eval,ih]

end Machine
end PathPrinting.Deferred
