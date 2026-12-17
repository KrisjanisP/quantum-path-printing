module

public import PathPrinting.BallMajorant
public import PathPrinting.NeighborPad

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality

variable {X : Base} {P : Settings} {b A N : ℕ} {α δ : ℝ}

theorem Base.coefficient_bound
    (hγ : X.Cost P.γ⁻¹ 6) (hθ : X.Cost P.θ⁻¹ 32)
    (hr : X.Cost (P.radius b α) 9) (hl : X.Cost P.levels 4)
    (hb : X.Cost P.bits 40) (hd : X.Cost P.draws 40)
    (hs : X.Cost P.shots 150) (hh : X.Cost (P.heightCap N) 20)
    (hn : X.Cost (Nat.log 2 N) 1) : X.Cost (P.coefficient b α N) 400 := by
  have c2 : X.Cost (2 : ℝ) 1 := X.const (by norm_num) (by norm_num)
  have c4 : X.Cost (4 : ℝ) 1 := X.const (by norm_num) (by norm_num)
  have c12 : X.Cost (12 : ℝ) 1 := X.const (by norm_num) (by norm_num)
  have c2602 : X.Cost (2602 : ℝ) 1 := X.const (by norm_num) (by norm_num)
  have hrate : X.Cost (rate P.bits P.shots (P.radius b α) P.θ) 240 := by
    have h := hs.mul ((c12.mul (hb.add c2)).mul ((c4.mul hr).mul hθ).root)
    apply (h.raise (by norm_num)).mono
    · unfold rate
      positivity
    · unfold rate
      simp only [div_eq_mul_inv]
      exact le_of_eq (by ring)
  have hover : X.Cost (overlap N (P.radius b α) (P.θ/4) P.γ) 65 := by
    have h := (hn.add X.unit).mul (((c2602.mul hr).mul (c4.mul hθ)).mul (hγ.pow 2))
    apply (h.raise (by norm_num)).mono
    · unfold overlap
      have := hr.nonneg
      have := hθ.nonneg
      have := hγ.nonneg
      simp only [div_eq_mul_inv, mul_inv_rev]
      positivity
    · unfold overlap
      simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
      exact le_of_eq (by ring)
  have hfactor : X.Cost P.factor 45 := by
    have h := (hl.add X.unit).add (X.unit.add (c4.mul hd))
    exact (h.raise (by norm_num))
  have h := (((hh.pow 2).mul hfactor).mul hrate).mul hover.root
  exact (h.raise (by norm_num))

theorem Base.slotRate_bound (hc : X.Cost (P.coefficient b α N) 400)
    (ha : X.Cost (P.calls b A α) 55)
    (hr : X.Cost (P.repetitions b A α N δ) 90) :
    X.Cost (P.slotRate b A α N δ) 550 := by
  have c10 : X.Cost (10 : ℝ) 1 := X.const (by norm_num) (by norm_num)
  have h := (X.unit.add (ha.mul (c10.mul hr))).mul hc
  exact h.raise (by norm_num)

end PathPrinting.Balls
