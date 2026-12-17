module

public import PathPrinting.OuterPoly

@[expose] public section
namespace PathPrinting.Blocks.Outer
open Thin.Grid

/-- Polynomial certificates for the public precision denominator and radius. -/
theorem rays (n w b : ℕ) :
    FitsPow (base w b) (denom n w b) 32 ∧ FitsPow (base w b) (reach n w b) 128 := by
  let c := grid n w 1 b
  let X := base w b
  have hx := (base_bounds w b).1
  have hsmall (k : ℕ) (hk : k ≤ 1048576) : FitsPow X k 1 :=
    FitsPow.one (hk.trans hx)
  have htwo : 2 ≤ X := (show 2 ≤ 1048576 by decide).trans hx
  have hw : FitsPow X (w+1) 1 := FitsPow.one (base_bounds w b).2.1
  have hw₃ : FitsPow X (3*w+1) 2 :=
    (show 3*w+1 ≤ 3*(w+1) by omega).trans ((hsmall 3 (by decide)).mul hw)
  have hw₅ : FitsPow X (5*w+3) 2 :=
    (show 5*w+3 ≤ 5*(w+1) by omega).trans ((hsmall 5 (by decide)).mul hw)
  obtain ⟨hc, _, hA⟩ := basic n w b
  change FitsPow X c.cap 1 at hc
  change FitsPow X c.A 7 at hA
  have hf : FitsPow X c.factor 22 := by
    change FitsPow X (Thin.up (1+c.cap*((c.A*64+4)*(3*w+1)*c.A))) 22
    have h := (hA.mul (hsmall 64 (by decide))).add (hsmall 4 (by decide)) htwo
    have h' := ((hsmall 1 (by decide)).add (hc.mul ((h.mul hw₃).mul hA)) htwo).up htwo
    exact h'.pad htwo (by decide)
  have hdenom : FitsPow X (denom n w b) 25 := by
    change FitsPow X (12800*(w+1)^2*c.factor) 25
    have h := ((hsmall 12800 (by decide)).mul (hw.pow 2)).mul hf
    exact h
  have hL : FitsPow X c.L 22 := by
    change FitsPow X (c.factor*1) 22
    simpa only [Nat.mul_one] using hf
  have hK : FitsPow X c.K 26 := by
    change FitsPow X (Thin.up ((w+1)*256)*c.L) 26
    exact (((hw.mul (hsmall 256 (by decide))).up htwo).mul hL).pad htwo (by decide)
  have hB : FitsPow X c.B 25 := by
    change FitsPow X (c.A+16*(w+1)*c.factor) 25
    have h := hA.add (((hsmall 16 (by decide)).mul hw).mul hf) htwo
    exact h
  have hV : FitsPow X c.V 29 := by
    change FitsPow X (32*((5*w+3)*c.B)) 29
    exact ((hsmall 32 (by decide)).mul (hw₅.mul hB)).pad htwo (by decide)
  have hY : FitsPow X c.Y 33 := by
    change FitsPow X ((2*(32*1))*(2*c.V)) 33
    have h := ((hsmall 2 (by decide)).mul ((hsmall 32 (by decide)).mul
      (hsmall 1 (by decide)))).mul ((hsmall 2 (by decide)).mul hV)
    exact h
  have hl := (hsmall 2 (by decide)).mul hc
  have hlimit {d j : ℕ} (hd : FitsPow X d j) :
      FitsPow X (Thin.limit (2*c.cap) c.a w c.Y d) (2+(max 40 (1+j)+1+2+7)) := by
    change FitsPow X ((2*c.cap)*((c.A*c.Y+4*d)*(3*w+1)*c.A)) _
    have h := (hA.mul hY).add ((hsmall 4 (by decide)).mul hd) htwo
    have hs := hl.mul ((h.mul hw₃).mul hA)
    exact hs
  have hR : FitsPow X c.R 52 := by
    change FitsPow X (Thin.limit (2*c.cap) c.a w c.Y ((w+1)*(2*c.K))) 52
    have h := hlimit (hw.mul ((hsmall 2 (by decide)).mul hK))
    exact h
  have hH : FitsPow X c.H 68 := by
    change FitsPow X (Thin.up (c.R+Thin.limit (2*c.cap) c.a w c.Y (c.L+c.R))) 68
    have h := (hR.add (hlimit (hL.add hR htwo)) htwo).up htwo
    exact h
  have hradius : FitsPow X c.radius 70 := by
    change FitsPow X (128*c.L+c.K+(c.L+c.L+c.R+c.H)) 70
    have h := (((hsmall 128 (by decide)).mul hL).add hK htwo).add
      (((hL.add hL htwo).add hR htwo).add hH htwo) htwo
    exact h
  refine ⟨hdenom.pad htwo (by decide), ?_⟩
  change FitsPow X (Thin.up (2*c.radius)) 128
  exact (((hsmall 2 (by decide)).mul hradius).up htwo).pad htwo (by decide)

end PathPrinting.Blocks.Outer
