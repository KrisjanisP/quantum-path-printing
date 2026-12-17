module

public import PathPrinting.OuterPoly

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Thin.Grid

private theorem fees_le {X D N w : ℕ} (hX : 5 ≤ X) (hD : FitsPow X D 3)
    (hN : FitsPow X N 19) (hw : FitsPow X (w+1) 1) :
    FitsPow X (Kruskal.frontFee D N + 2*Kruskal.sideFee D N w) 80 := by
  have hX₂ : 2 ≤ X := le_trans (by decide : 2 ≤ 5) hX
  have h1 : FitsPow X 1 1 := FitsPow.one (le_trans (by decide : 1 ≤ 5) hX)
  have h2 : FitsPow X 2 1 := FitsPow.one hX₂
  have h3 : FitsPow X 3 1 := FitsPow.one (le_trans (by decide : 3 ≤ 5) hX)
  have h5 : FitsPow X 5 1 := FitsPow.one hX
  have hD1 : FitsPow X (D+1) 4 := (hD.add h1 hX₂).pad hX₂ (by decide)
  have hpivot : FitsPow X (3*(3*N)*(D+1)) 25 :=
    (h3.mul (h3.mul hN)).mul hD1
  have hfee : FitsPow X (Kruskal.fee D N) 47 := by
    change FitsPow X (N*((D+1)+2*(3*(3*N)*(D+1))) + 3*(3*N)*(D+1)) 47
    exact ((hN.mul (hD1.add (h2.mul hpivot) hX₂)).add hpivot hX₂).pad hX₂ (by decide)
  have hside : FitsPow X (Kruskal.sideFee D N w) 49 := by
    change FitsPow X ((w+1)*(2+Kruskal.fee D N)) 49
    exact (hw.mul (h2.add hfee hX₂)).pad hX₂ (by decide)
  have hfront : FitsPow X (Kruskal.frontFee D N) 24 := by
    change FitsPow X (1+N*(D+5)) 24
    exact (h1.add (hN.mul (hD.add h5 hX₂)) hX₂).pad hX₂ (by decide)
  exact (hfront.add (h2.mul hside) hX₂).pad hX₂ (by decide)

theorem calls_le {n w b : ℕ} (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) :
    FitsPow (base w b) (grid n w 1 b).calls 80 := by
  let c := grid n w 1 b
  let p := c.plan c.cap c.cap
  let X := base w b
  obtain ⟨hbase, hwX, hbX⟩ := base_bounds w b
  have hX : 5 ≤ X := le_trans (by decide : 5 ≤ 1048576) hbase
  have hX₂ : 2 ≤ X := le_trans (by decide : 2 ≤ 5) hX
  have h2 : FitsPow X 2 1 := FitsPow.one hX₂
  have h3 : FitsPow X 3 1 := FitsPow.one (le_trans (by decide : 3 ≤ 5) hX)
  have h5 : FitsPow X 5 1 := FitsPow.one hX
  have hwidth : FitsPow X (w+1) 1 := FitsPow.one hwX
  have hwidth' : FitsPow X (3*w+1) 2 := by
    change 3*w+1 ≤ X^2
    exact (show 3*w+1 ≤ 3*(w+1) by omega).trans (h3.mul hwidth)
  have hcap_pos : 0 < c.cap := by
    change 0 < 2^(steps w+1)*(32*bits b)
    unfold bits
    positivity
  have hm : p.m ≤ bits b := by
    change Nat.clog 2 (2*c.cap+1) ≤ bits b
    exact Nat.clog_le_of_le_pow ((show 2*c.cap+1 ≤ 64*c.cap by omega).trans
      (grid_size hw n 1))
  have hd : p.d ≤ b := Nat.clog_le_of_le_pow hn
  have hb : b ≤ bits b := by unfold bits; omega
  have hm' : FitsPow X p.m 1 := FitsPow.one (hm.trans hbX)
  have hd' : FitsPow X p.d 1 := FitsPow.one (hd.trans (hb.trans hbX))
  obtain ⟨hc, ha, hA⟩ := basic n w b
  have hN : FitsPow X p.N 19 := by
    change FitsPow X ((2*c.cap)*(2*c.a*(3*w+1)*(5*c.A))) 19
    exact ((h2.mul hc).mul (((h2.mul ha).mul hwidth').mul (h5.mul hA))).pad hX₂ (by decide)
  let D := p.m+p.d+p.d
  have hmd : FitsPow X (p.m+p.d) 2 :=
    (hm'.add hd' hX₂).pad hX₂ (by decide)
  have hD : FitsPow X D 3 := by
    change FitsPow X (p.m+p.d+p.d) 3
    exact (hmd.add hd' hX₂).pad hX₂ (by decide)
  change FitsPow X (Kruskal.frontFee D p.N + 2*Kruskal.sideFee D p.N w) 80
  exact fees_le hX hD hN hwidth

end PathPrinting.Blocks.Outer
