module

public import PathPrinting.OuterClock
public import PathPrinting.OuterRates

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b U X : ℕ} {D : ℝ} {P : Settings}

theorem unit_le (hx : 1048576 ≤ X) (hD : RatePow X D 132)
    (hi : RatePow X (1/P.θ) 32) (hp : FitsPow X P.bits 34) (hs : FitsPow X P.shots 72) :
    RatePow X (unitPrice P D) 280 := by
  have hr : (1048576:ℝ) ≤ X := by exact_mod_cast hx
  have sm (r : ℝ) (hr' : 0 ≤ r) (hu : r ≤ 1048576) := RatePow.one hr' (hu.trans hr)
  have h : (2:ℝ) ≤ X := by linarith
  have hu := ((((sm 4 (by norm_num) (by norm_num)).mul hD).mul hi).sqrt h)
  rw [← mul_div_assoc,mul_one] at hu
  have hm := (sm 12 (by norm_num) (by norm_num)).mul
    (hp.cast.add (sm 2 (by norm_num) (by norm_num)) h)
  exact (hs.cast.mul (hm.mul hu)).pad h (by decide)

theorem cost_le (hx : 1048576 ≤ X) (hw : w+1 ≤ X) (hb : bits b ≤ X)
    (hD : RatePow X D 132) (hu : RatePow X (unitPrice P D) 280)
    (hc : FitsPow X (grid n w 1 b).calls 80) (ht : RatePow X (Sheet.tariff w (bits b) U P) 340) :
    RatePow X (cutPrice n w b D P + Portal.price w (bits b) U D P) 500 := by
  have hh : 2 ≤ X := by omega
  have h : (2:ℝ) ≤ X := by exact_mod_cast hh
  have sm (j : ℕ) (hj : j ≤ 1048576) := FitsPow.one (hj.trans hx)
  have hw' := FitsPow.one hw
  have hb' := FitsPow.one hb
  have hd : RatePow X ((b:ℝ)+1) 1 := by
    have h' : b+1 ≤ X := by unfold bits at hb; omega
    simpa only [Nat.cast_add,Nat.cast_one] using (FitsPow.one h').cast
  have hbnd := (((sm 1038336 (by decide)).mul hw').mul (hb'.pow 2)).cast
  have trial := hu.add (hb'.cast.mul (hbnd.add (hc.cast.mul hu) h)) h
  have cut : RatePow X (cutPrice n w b D P) 370 := ((hd.mul hu).add trial h).pad h (by decide)
  have ha := ht.mul (hD.sqrt h)
  have hwid : FitsPow X (Portal.width w) 2 := by
    rw [show Portal.width w = 2*(w+1) by unfold Portal.width; omega]
    exact (sm 2 (by decide)).mul hw'
  have test := ((hw'.mul hwid).mul hwid).cast
  have tape := ((sm 348 (by decide)).mul (hb'.pow 2)).cast
  have align := hu.add ((hb'.cast.mul (tape.add hu h)).add ha h) h
  have mid : RatePow X (Portal.price w (bits b) U D P) 490 :=
    (hu.add ((test.mul align).add (hwid.cast.mul ha) h) h).pad h (by decide)
  exact (cut.add mid h).pad h (by decide)

theorem locality_le (hx : 1048576 ≤ X) (hw : w+1 ≤ X) (hb : bits b ≤ X) (hn : n ≤ 2^b)
    (hD : RatePow X D 132) (hi : RatePow X (1/P.θ) 32) :
    RatePow X (overlap n D (P.θ/16) (1/((w:ℝ)+1))) 180 := by
  have hr : (1048576:ℝ) ≤ X := by exact_mod_cast hx
  have sm (r : ℝ) (hr' : 0 ≤ r) (hu : r ≤ 1048576) := RatePow.one hr' (hu.trans hr)
  have h : (2:ℝ) ≤ X := by linarith
  have hl : Nat.log 2 n + 1 ≤ X := by
    have := (Nat.log_le_clog 2 n).trans (Nat.clog_le_of_le_pow hn)
    unfold bits at hb
    omega
  have hl' : RatePow X ((Nat.log 2 n:ℝ)+1) 1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (FitsPow.one hl).cast
  have hw' : RatePow X ((w:ℝ)+1) 1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (FitsPow.one hw).cast
  have h₁ := (sm 2602 (by norm_num) (by norm_num)).mul hD
  have h₂ := (sm 16 (by norm_num) (by norm_num)).mul hi
  unfold overlap
  rw [div_eq_mul_inv _ (P.θ/16*_ : ℝ),mul_inv,inv_div,← inv_pow,one_div,inv_inv,
    show 16/P.θ = 16*(1/P.θ) by ring,pow_two]
  exact (hl'.mul (h₁.mul (h₂.mul (hw'.mul hw')))).pad h (by decide)

theorem budget_le (hx : 1048576 ≤ X) (hw : w+1 ≤ X) (hb : bits b ≤ X)
    (hc : RatePow X (cutPrice n w b D P + Portal.price w (bits b) U D P) 500)
    (ho : RatePow X (overlap n D (P.θ/16) (1/((w:ℝ)+1))) 180) :
    coefficient n w b U D P ≤ (X:ℝ)^1024 := by
  have hb' : b+1 ≤ X := by unfold bits at hb; omega
  have h : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hl : FitsPow X (levels w b) 3 :=
    ((FitsPow.one (by omega : 4 ≤ X)).mul (FitsPow.one hw)).mul (FitsPow.one hb')
  exact ((hl.cast.mul (hc.mul (ho.sqrt h))).pad h (by decide : 3+(500+180) ≤ 1024)).2

end PathPrinting.Blocks.Outer
