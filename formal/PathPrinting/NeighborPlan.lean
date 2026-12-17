module

public import PathPrinting.NeighborPick
public import PathPrinting.NeighborTail
public import PathPrinting.BallUniform

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality Confidence

namespace Settings

/-- Sum of the preliminary and both possible branch bounds. This is
the number of opportunities to declare absence incorrectly at a node. -/
def calls (P : Settings) (b A : ℕ) (α : ℝ) :=
  searches A (quickRadius b α) +
    ((A:ℝ)^2*tailCalls A (baseRadius b α) + surveyCalls b A P.draws)

def multiplier (P : Settings) (r b A : ℕ) (α : ℝ) :=
  1 + P.calls b A α * (10*r)

def nodeRisk (P : Settings) (r b A : ℕ) (α : ℝ) :=
  P.risk + P.calls b A α * (3/4:ℝ)^r

theorem calls_nonneg (P : Settings) (b A : ℕ) (α : ℝ) : 0 ≤ P.calls b A α := by
  have := searches_nonneg A (quickRadius b α)
  have := tailCalls_nonneg A (baseRadius b α)
  have := surveyCalls_nonneg b A P.draws
  unfold calls
  positivity

theorem mult_nonneg (P : Settings) (r b A : ℕ) (α : ℝ) : 0 ≤ P.multiplier r b A α := by
  have := P.calls_nonneg b A α
  unfold multiplier
  positivity

theorem Ready.nodeRisk_nonneg {P : Settings} {b A : ℕ} {α : ℝ}
    (h : P.Ready b A α) (r : ℕ) : 0 ≤ P.nodeRisk r b A α :=
  add_nonneg h.nonneg (mul_nonneg (P.calls_nonneg _ _ _) (by positivity))

def repetitions (P : Settings) (b A : ℕ) (α : ℝ) (N : ℕ) (δ : ℝ) :=
  repeats (1/4) ((δ/2)/(1+(P.heightCap N:ℝ)*(2*N*P.calls b A α)))

theorem overall {P : Settings} {b A N : ℕ} {α δ : ℝ} (hd : 0 < δ)
    (h : (P.heightCap N:ℝ)*(2*N*P.risk) ≤ δ/2) :
    let r := P.repetitions b A α N δ
    (P.heightCap N:ℝ)*(2*N*P.nodeRisk r b A α) ≤ δ := by
  intro r
  let C := (P.heightCap N:ℝ)*(2*N*P.calls b A α)
  have hc := P.calls_nonneg b A α
  have hC : 0 ≤ C := by unfold C; positivity
  have he : (3/4:ℝ)^r ≤ (δ/2)/(1+C) := by
    rw [show (3:ℝ)/4 = 1-1/4 by norm_num]
    exact decay (by norm_num) (by norm_num) (by positivity) le_rfl
  have hh := (le_div_iff₀ (by positivity : 0 < 1+C)).mp he
  have hr : 0 ≤ (3/4:ℝ)^r := by positivity
  unfold C at hh
  unfold nodeRisk
  linarith

end Settings
end PathPrinting.Balls
