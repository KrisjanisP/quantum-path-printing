module

public import PathPrinting.OuterRates

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Thin.Grid Inspection Balls

theorem tariff_le {w h U X : ℕ} {P : Settings} (hx : 1048576 ≤ X) (hh : h ≤ X)
    (hb : FitsPow X (Sheet.spanCap w h) 16) (hl : FitsPow X (Sheet.lengthFactor w h) 20)
    (hm : FitsPow X (Sheet.multiplier w h U) 128) (hi : RatePow X (1/P.θ) 32)
    (hp : FitsPow X P.bits 34) (hs : FitsPow X P.shots 72) :
    RatePow X (Sheet.tariff w h U P) 340 := by
  have hx₂ : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hconst (k : ℕ) (hk : k ≤ X) : RatePow X (k:ℝ) 1 :=
    (FitsPow.one hk).cast
  have hheight : RatePow X (h:ℝ) 1 := hconst h hh
  have htwo : RatePow X (2:ℝ) 1 := RatePow.one (by norm_num) hx₂
  have hone : RatePow X (1:ℝ) 1 := RatePow.one (by norm_num) (by linarith)
  have htwelve : RatePow X (12:ℝ) 1 := by
    exact_mod_cast (hconst 12 (by omega))
  have hsixteen : RatePow X (16:ℝ) 1 := by
    exact_mod_cast (hconst 16 (by omega))
  let M : ℝ := Sheet.multiplier w h U*(16*Sheet.lengthFactor w h/P.θ)
  have hM : RatePow X M 181 := by
    dsimp only [M]
    rw [div_eq_mul_inv, ← one_div]
    exact hm.cast.mul ((hsixteen.mul hl.cast).mul hi)
  have heffort : RatePow X (effort P M) 289 := by
    unfold effort
    exact hs.cast.mul ((htwelve.mul (hp.cast.add htwo hx₂)).mul (hM.sqrt hx₂))
  have hspan : RatePow X ((5*Sheet.spanCap w h : ℕ):ℝ) 17 :=
    ((FitsPow.one (by omega : 5 ≤ X)).mul hb).cast
  have hdepth : RatePow X (((h+h+h : ℕ):ℝ)+1) 4 := by
    simp only [Nat.cast_add]
    exact (((hheight.add hheight hx₂).add hheight hx₂).add hone hx₂)
  have hrow : RatePow X (rowCharge (5*Sheet.spanCap w h) (h+h+h) (effort P M)) 330 := by
    unfold rowCharge
    have hd := hdepth.mul heffort
    exact (hspan.mul ((hspan.mul hd).add hd hx₂)).pad hx₂ (by decide)
  unfold Sheet.tariff
  exact (hheight.mul hrow).pad hx₂ (by decide)

end PathPrinting.Blocks.Outer
