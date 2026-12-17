module

public import PathPrinting.BandClock

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest Electrical
open scoped GraphFlow

/-- A single two-pin profile controls both calibration accuracy and the work
at the first accepted clock. -/
theorem reading {V : Type} [Fintype V] {G D : SimpleGraph V} {c : V → ℕ}
    {P : Settings} {H : ℕ} {x y : V} {f : V → ℝ} {M : ℝ}
    (h : Precision P) (hc : Capacity G c) (hd : D ≤ G) (hh : 1 ≤ H)
    (hx : f x = 1) (hy : f y = 1) (he : PathEnergy.energy D f ≤ P.θ/(4*H))
    (hm : 1 ≤ M) (hmass : 4*(H:ℝ)*OnePin.normSq (weight c) f ≤ P.θ*M)
    (hcap : M ≤ (Calibration.clock P.clocks)^2) :
    Meets (P.calibrate D c x y H) (fun r => Accurate D x y H (2*P.θ) r.2)
      ((P.shots:ℝ)*(12*((P.bits:ℝ)+2)*Real.sqrt M)) P.batchRisk := by
  let A := pair D c x y H
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  have hv := hc.valid hd x y hh
  have hor := Search.net_ok D
  have hmass_clock (j : ℕ) (hj : M ≤ (Calibration.clock j)^2) :
      4*(H:ℝ)*OnePin.normSq (weight c) f ≤ P.θ*(Calibration.clock j)^2 :=
    hmass.trans (mul_le_mul_of_nonneg_left hj h.pos.le)
  unfold Meets Confidence.miss Settings.calibrate
  rw [finiteLaw_event]
  simp only [estimate_pad]
  apply Confidence.batch_spec (A.probeP P.clocks P.bits H) (A.probeQ P.clocks H)
    (A.probeP_mem P.clocks P.bits H) (P.θ/8) (P.θ/8) P.η P.shots
    h.count (div_nonneg h.pos.le (by norm_num)) h.risk
    (A.probe_bias P.clocks P.bits H P.θ h.bits) h.log
    (fun est => Accurate D x y H (2*P.θ) (P.report est).1.2 ∧
      ((P.report est).2:ℝ) ≤ (P.shots:ℝ)*(12*((P.bits:ℝ)+2)*Real.sqrt M))
  intro est hacc
  have ha (j : Index P.clocks) : |est j - A.probeQ P.clocks H j| ≤ P.θ/4 :=
    (hacc j).trans (by linarith)
  obtain ⟨i,hi,_,hF,hdis,_⟩ :=
    A.probe_success P.clocks P.bits (weight c) f H P.θ est hH h.pos
      (weight_nonneg c) hv hor hx hy he (hmass_clock P.clocks hcap) ha
  have hstop (j : Fin (P.clocks+1)) (hj : M ≤ (Calibration.clock j)^2) :
      est (j,false) ≤ P.θ/2 := by
    have hs := A.profile_quarter (weight c) f H (Calibration.clock j) P.θ hH
      (Calibration.clock_ge_two j) (weight_nonneg c) hv hor hx hy h.pos
      he (hmass_clock j hj)
    have hu := (abs_le.mp (ha (j,false))).2
    simp only [Slots.Layout.probeQ, Slots.probeSign, Bool.false_eq_true, ite_false] at hu
    linarith
  simp only [Settings.report, hi, Option.getD_some]
  refine ⟨⟨?_,hdis⟩, first_cost est (P.θ/2) i hi M hm hstop P.bits P.shots⟩
  intro r hr
  by_cases hxy : D.Reachable x y
  · obtain ⟨w,hw,_⟩ := hxy.exists_path_of_dist
    obtain ⟨F,hflow,_⟩ := exists_electric_le_path D A.G hor w hw
    have hres := electric_resistance A.G hor hr.2.1.distinct hflow
    have hR : r = Flow.energy F := le_antisymm (hres.2.2 _ hr.2.1) (hr.2.2 _ hres.2.1)
    rw [hR]
    exact hF F hflow
  · exact (not_lt_of_ge (hr.2.2 _ (resistanceGE_unreachable hxy
      (by linarith [hr.1] : 0 < r+1))) (by linarith)).elim

end PathPrinting.Blocks.Inspection
