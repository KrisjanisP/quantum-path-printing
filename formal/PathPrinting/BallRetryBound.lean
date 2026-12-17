module

public import PathPrinting.BallLogBudget
public import PathPrinting.NeighborPlan

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Base

variable {X : Base} {P : Settings} {b A N : ℕ} {α δ M : ℝ}

theorem draws_bound (hs : P.Planned b α N M δ) (hg : X.Cost P.γ⁻¹ 6)
    (hd : 0 < δ) (hl : X.Cost (-Real.log δ) 24) : X.Cost P.draws 40 := by
  have h2 := X.const (x := 2) (by norm_num) (by norm_num)
  have hl' := hl.split_risk (h2.log (by norm_num)) hd (by norm_num)
  have hi : X.Cost (P.γ^2/512)⁻¹ 13 := by
    rw [inv_div,div_eq_mul_inv,← inv_pow]
    exact (X.const (by norm_num) (by norm_num)).mul (hg.pow 2)
  rw [hs.draws]
  exact (hl'.repeats hi).raise (by decide)

theorem repetitions_bound (ha : X.Cost (P.calls b A α) 55)
    (hh : X.Cost (P.heightCap N) 20) (hd : 0 < δ)
    (hl : X.Cost (-Real.log δ) 1) (hn : X.Cost (Real.log ((N:ℝ)+1)) 1) :
    X.Cost (P.repetitions b A α N δ) 90 := by
  have h2 := X.const (x := 2) (by norm_num) (by norm_num)
  have hv := hl.split_risk (h2.log (by norm_num)) hd (by norm_num)
  have ht := ((hh.mul h2).mul ha).log_fanout hn
  have hc := ha.nonneg
  have hz := hv.split_risk ht (by positivity) (by positivity)
  have hi := X.const (x := (1/4)⁻¹) (by norm_num) (by norm_num)
  rw [Settings.repetitions,show (P.heightCap N:ℝ)*(2*N*P.calls b A α) =
    P.heightCap N*2*P.calls b A α*N by ring]
  exact (hz.repeats hi).raise (by decide)

end PathPrinting.Balls.Base
