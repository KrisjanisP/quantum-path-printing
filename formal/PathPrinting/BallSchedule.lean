module

public import PathPrinting.BallCalls
public import PathPrinting.LocalProbe

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality Schedule

/-- Parameters supplied before the terminals or any interval are selected.
`levels` caps the resistance search and `clocks` the plus-state search. -/
structure Settings where
  exponent : ℕ
  levels : ℕ
  clocks : ℕ
  bits : ℕ
  shots : ℕ
  draws : ℕ
  θ : ℝ
  η : ℝ
  δ : ℝ

namespace Settings
variable (P : Settings)

def γ := (1/2:ℝ)^P.exponent
def radius (b : ℕ) (α : ℝ) :=
  512/P.γ + (4*(minimumLength b α : ℝ)+7*boundaryRadius b) + 1
def height (j : ℕ) : ℕ := 2^(2+j+P.exponent)

def batchRisk := (Fintype.card (Index P.clocks):ℝ)*P.η
def selectionRisk := P.δ + P.draws*(3*P.η)
def risk := ((P.levels:ℝ)+1)*P.batchRisk + (P.batchRisk+P.selectionRisk)
def factor := ((P.levels:ℝ)+1) + (1+4*(P.draws:ℝ))

theorem pos : 0 < P.γ := by unfold γ; positivity

theorem height_eq (j : ℕ) : (P.height j : ℝ) = 4*(2:ℝ)^j/P.γ := by
  unfold height γ
  push_cast
  simp only [pow_add,one_div,inv_pow,div_inv_eq_mul]
  ring

structure Ready (b A : ℕ) (α : ℝ) : Prop where
  small : P.γ ≤ threshold b A α
  tol : Tolerance α P.γ (5*P.θ)
  bias : 4*Real.sqrt P.θ + P.θ/8 ≤ P.γ^2/10000
  positive : 0 < P.θ
  upper : P.θ ≤ 1/100
  prec : 2/(2:ℝ)^P.bits ≤ P.θ/8
  count : 0 < P.shots
  error : 0 < P.η
  log : Real.log (2/P.η) ≤ 2*(P.shots:ℝ)*(P.θ/8)^2
  miss : 0 < P.δ
  trials : trialCount P.γ P.δ ≤ P.draws

variable {P} {b A : ℕ} {α : ℝ}

theorem Ready.nonneg (h : P.Ready b A α) : 0 ≤ P.risk := by
  have := h.error
  have := h.miss
  unfold risk batchRisk selectionRisk
  positivity

theorem Ready.batch (h : P.Ready b A α) : 0 ≤ P.batchRisk := by
  have := h.error
  unfold batchRisk
  positivity

theorem Ready.selection (h : P.Ready b A α) : 0 ≤ P.selectionRisk := by
  have := h.error
  have := h.miss
  unfold selectionRisk
  positivity

end Settings
end PathPrinting.Balls
