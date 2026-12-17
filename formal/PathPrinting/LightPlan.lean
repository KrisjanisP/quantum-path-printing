module

public import PathPrinting.LightTune
public import PathPrinting.LightCounts

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Balls Schedule

/-- Largest radius multiplier needed by any good main reading. -/
def Rules.reach (R : Rules) := 16384/R.γ^2

theorem Rules.Fit.reach {R : Rules} (h : R.Fit) : 4 ≤ R.reach := by
  have := h.gamma
  unfold Rules.reach
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [h.unit]

/-- One plan for all intervals, scale outcomes and calibrated clock
indices. The batch stores the maximum exponent until the scan returns. -/
structure Kit where
  P : Settings
  b : Batch
  δ : ℝ
  s : ℝ

namespace Kit
variable (A : Kit)

def batch (k : ℕ) : Batch := {A.b with K := k}
def heightCap (k : ℕ) : ℕ := 2^(10+k+A.P.exponent)
def dial {V : Type} (c : V → ℕ) (k : ℕ) (i : Fin (A.P.clocks+1)) : Dial V :=
  ⟨A.P,c,i,k+1,A.P.exponent⟩

def risk (k : ℕ) :=
  ((k:ℝ)+2+2*A.b.count)*A.δ + A.b.count*((k:ℝ)+5)*A.P.η

/-- M bounds source-component capacity. The two risk equations split the
confidence budget between concentration and inaccurate probe readings. -/
structure Fits (R : Rules) (M ε : ℝ) : Prop where
  fixed : R.Fixed
  dyadic : R.γ = (1/2:ℝ)^A.P.exponent
  levels : 2*A.b.n ≤ 2^A.P.levels
  ceiling : A.b.K = 4+A.P.levels+A.P.exponent
  precise : Precision A.P
  noise : R.Calm A.b.K A.b.n A.s
  angle : A.P.θ ≤ A.s
  draw : 4*Real.sqrt A.P.θ+A.P.θ/8 ≤ A.s
  error : A.P.η ≤ A.s
  tail : R.tail A.b.m ≤ A.s
  clock : 4*R.reach*(A.b.n*M)/A.P.θ ≤ (Calibration.clock A.P.clocks)^2
  positive : 0 < A.δ
  count : 1 ≤ R.q*A.b.count
  batch_log : Real.log (4/A.δ) ≤ 2*(A.b.count:ℝ)*(R.q/16)^2
  repeats : 0 < A.b.repeats
  run_log : Real.log (2/A.δ) ≤ 2*(A.b.repeats:ℝ)*(R.rate/4)^2
  trials : ((A.b.K:ℝ)+2+2*A.b.count)*A.δ ≤ ε/2
  probes : ((A.P.levels:ℝ)+2)*A.P.batchRisk + A.b.count*((A.b.K:ℝ)+5)*A.P.η ≤ ε/2

variable {A} {R : Rules} {ε M : ℝ} {k : ℕ}

theorem Fits.total (h : A.Fits R M ε) :
    ((A.P.levels:ℝ)+1)*A.P.batchRisk + (A.P.batchRisk + A.risk A.b.K) ≤ ε := by
  unfold risk
  linarith only [h.trials,h.probes]

theorem Fits.risk_nonneg (h : A.Fits R M ε) (k : ℕ) : 0 ≤ A.risk k := by
  have := h.positive
  have := h.precise.risk
  unfold risk
  positivity

theorem Fits.risk_le {V : Type} (h : A.Fits R M ε) (hk : k ≤ A.b.K)
    (c : V → ℕ) (i : Fin (A.P.clocks+1)) :
    (A.dial c k i).lightRisk (A.batch k) A.δ ≤ A.risk A.b.K := by
  have hd := h.positive
  have he := h.precise.risk
  calc
    _ = A.risk k := by simp only [Dial.lightRisk,Dial.allowance,dial,batch,risk]; ring
    _ ≤ _ := by unfold risk; gcongr

end Kit
end PathPrinting.Electrical
