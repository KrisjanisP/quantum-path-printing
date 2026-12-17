module

public import PathPrinting.BallLogBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Base
open Schedule

variable {X : Base} {P : Settings} {b N : ℕ} {α M δ : ℝ}

theorem testCount_bound (hl : X.Cost P.levels 4) (hk : X.Cost P.clocks 48)
    (hd : X.Cost P.draws 40) : X.Cost P.testCount 57 := by
  have h2 := X.const (x := 2) (by norm_num) (by norm_num)
  have h3 := X.const (x := 3) (by norm_num) (by norm_num)
  have hc : X.Cost (Fintype.card (Index P.clocks)) 50 := by
    simp only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact (hk.add X.unit).mul h2
  exact (X.unit.add ((hl.add h2).mul hc)).add (h3.mul hd)

theorem shots_bound (hs : P.Planned b α N M δ) (hd : 0 < δ)
    (he : X.Cost (-Real.log δ) 24) (ht : X.Cost P.θ⁻¹ 32)
    (hc : X.Cost P.testCount 57) : X.Cost P.shots 150 := by
  have h2 := X.const (x := 2) (by norm_num) (by norm_num)
  have h8 := X.const (x := 8) (by norm_num) (by norm_num)
  have h1 : 1 ≤ P.testCount := by
    unfold Settings.testCount
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hp : 0 < 2*P.testCount := by linarith
  have ha := he.split_risk ((h2.mul hc).log (by linarith)) hd hp
  have hlog : X.Cost (Real.log (2/P.η)) 60 := by
    rw [hs.error,Real.log_div (by norm_num) (by positivity),sub_eq_neg_add]
    exact ha.add (h2.log (by norm_num))
  have hi : X.Cost (2*(P.θ/8)^2)⁻¹ 67 := by
    rw [mul_inv,← inv_pow,inv_div,div_eq_mul_inv]
    exact (X.const (by norm_num) (by norm_num)).mul ((h8.mul ht).pow 2)
  rw [hs.shots,Nat.cast_add,Nat.cast_one,div_eq_mul_inv (Real.log _)]
  exact (X.unit.add (hlog.mul hi).ceil).raise (by decide)

end PathPrinting.Balls.Base
