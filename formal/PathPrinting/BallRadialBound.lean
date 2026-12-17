module

public import PathPrinting.BallMajorant
public import PathPrinting.NeighborPlan

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality

variable {X : Base} {P : Settings} {b A : ℕ} {α : ℝ}

theorem Base.gamma_bound (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α)
    (ha' : α ≤ 1) (hg : threshold b A α < 2*P.γ)
    (hN : X.Cost A 1) (hinv : X.Cost α⁻¹ 1) : X.Cost P.γ⁻¹ 6 := by
  have hAp : (0:ℝ) < A := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < b) hA)
  have hl := threshold_lower hb hA ha ha'
  have hx : α^2/(20000*(A:ℝ)^3) ≤ P.γ := by
    have he : α^2/(10000*(A:ℝ)^3) = 2*(α^2/(20000*(A:ℝ)^3)) := by ring
    rw [he] at hl
    linarith
  have hp : 0 < α^2/(20000*(A:ℝ)^3) := by positivity
  have hi := inv_le_inv₀ P.pos hp |>.2 hx
  have he : (α^2/(20000*(A:ℝ)^3))⁻¹ = 20000*(A:ℝ)^3*(α⁻¹)^2 := by
    field_simp
  rw [he] at hi
  have hc := ((X.const (x := 20000) (by norm_num) (by norm_num)).mul (hN.pow 3)).mul (hinv.pow 2)
  exact hc.mono (le_of_lt (inv_pos.mpr P.pos)) hi

theorem Base.radial_bound (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α)
    (ha' : α ≤ 1) (hN : X.Cost A 1) (hinv : X.Cost α⁻¹ 1) :
    X.Cost ((4*minimumLength b α+7*boundaryRadius b : ℕ):ℝ) 4 := by
  have hb' : (b:ℝ) ≤ A := by exact_mod_cast hA
  have cb : X.Cost (b:ℝ) 1 := hN.mono (by positivity) hb'
  have hc := (((X.const (x := 10000) (by norm_num) (by norm_num)).mul cb).mul hinv).ceil
  apply hc.mono (by positivity)
  have hs := search_radius hb ha ha' (show α ≤ 2*α by linarith)
  have hs' : ((4*minimumLength b α+7*boundaryRadius b : ℕ):ℝ) ≤ (volumeRadius b α:ℝ) := by exact_mod_cast hs
  simpa [volumeRadius, div_eq_mul_inv] using hs'

theorem Base.radius_bound (hγ : X.Cost P.γ⁻¹ 6)
    (hr : X.Cost ((4*minimumLength b α+7*boundaryRadius b : ℕ):ℝ) 4) :
    X.Cost (P.radius b α) 9 := by
  have hc := (X.const (x := 512) (by norm_num) (by norm_num)).mul hγ
  have hs := (hc.add hr).add X.unit
  convert hs using 1 <;> simp [Settings.radius, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul]

private theorem search_cost (hN : X.Cost A 1) {R : ℕ} (hR : X.Cost (R:ℝ) 4) :
    X.Cost (searches A R) 7 := by
  have hs := hN.add X.unit
  have hc := hR.mul (hN.mul hs)
  simpa [searches] using hc

theorem Base.calls_bound (hN : X.Cost A 1)
    (hr : X.Cost ((4*minimumLength b α+7*boundaryRadius b : ℕ):ℝ) 4)
    (hd : X.Cost P.draws 40) : X.Cost (P.calls b A α) 55 := by
  let R := 4*minimumLength b α+7*boundaryRadius b
  have cr {r : ℕ} (h : r ≤ R) : X.Cost (r:ℝ) 4 :=
    hr.mono (by positivity) (by exact_mod_cast h)
  have hquick : quickRadius b α ≤ R := by dsimp [R, quickRadius]; omega
  have hbase : baseRadius b α ≤ R := by dsimp [R, baseRadius]; omega
  have hcore : coreRadius b ≤ R := by
    dsimp [R, coreRadius, boundaryRadius]; omega
  have hboundary : 4*boundaryRadius b ≤ R := by dsimp [R]; omega
  have cq := search_cost hN (cr hquick)
  have cs := search_cost hN (cr hbase)
  have cc := search_cost hN (cr hcore)
  have cb := search_cost hN (cr hboundary)
  have ct : X.Cost (tailCalls A (baseRadius b α)) 12 := by
    have hc := (cr hbase).mul (X.unit.add cs)
    exact hc.mono (tailCalls_nonneg _ _) (tailCalls_le _ _)
  have htail := (hN.pow 2).mul ct
  have hcheck : X.Cost (checkCalls b A) 8 := by
    simpa [checkCalls] using cb.add cc
  have hsurvey : X.Cost (surveyCalls b A P.draws) 49 := by
    simpa [surveyCalls] using (hd.mul hcheck).add cc
  have hall := cq.add (htail.add hsurvey)
  exact hall.raise (by norm_num)

end PathPrinting.Balls
