module

public import PathPrinting.BudgetClock
public import PathPrinting.BallTree

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open SimpleGraph Slots Schedule Balls Forest Paid Confidence
open GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s x y : V}
  {c : V → ℕ} {L d : ℕ} {U : ℝ} {P : Settings}

def rate (P : Settings) : ℝ :=
  (P.shots:ℝ)*(6*((P.bits:ℝ)+2))/Real.sqrt P.θ

def measureClock (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (L : ℕ) :=
  (P.calibrate G c x y L).send (fun z => Real.sqrt P.θ * Calibration.clock z.1)

theorem work_rate (hp : Precision P) (i : ℕ) :
    (work P.bits 1 P.shots i:ℝ) ≤ rate P*(Real.sqrt P.θ * Calibration.clock i) := by
  have hw : (work P.bits 1 P.shots i:ℝ) ≤
      (P.shots:ℝ)*(2*(2+1)*((P.bits:ℝ)+2)*tick i) := by
    exact_mod_cast work_le P.bits 1 P.shots i (by norm_num)
  rw [tick_cast] at hw
  apply hw.trans
  have ht := Real.sqrt_pos.mpr hp.pos
  unfold rate
  field_simp
  exact le_of_eq (by ring)

def Calibrated (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (L : ℕ)
    (z : Fin (P.clocks+1) × ℝ) (t : ℝ) :=
  Tuned G x y c L P z.1 t ∧ Accurate G x y L (2*P.θ) z.2 ∧
  t ≤ rate P*(Real.sqrt P.θ * Calibration.clock z.1) ∧
  ∃ est, first est (P.θ/2) = some z.1 ∧
    ∀ j, |est j - (pair G c x y L).probeQ P.clocks L j| ≤ P.θ/4

/-- The first accepting index, the counter and the reported signal
come from the same experiment. Only original component mass is capped. -/
theorem calibrate_ok (hp : Precision P) (hc : Capacity G c)
    (hx : G.Reachable s x) (hy : G.Reachable s y)
    (hL : 1 ≤ L)
    (hcap : 4*L*OnePin.mass (cut G s (weight c)) ≤ P.θ*(Calibration.clock P.clocks)^2) :
    Ensures (P.calibrate G c x y L) (Calibrated P G c x y L) P.batchRisk := by
  let A := pair G c x y L
  let f := cut G s (fun _ => (1:ℝ))
  have hE : PathEnergy.energy G f = 0 := localEnergy_one G s
  have hM : OnePin.normSq (weight c) f = OnePin.mass (cut G s (weight c)) := by
    simpa [f,OnePin.norm_one] using cut_norm G s (weight c) (fun _ => 1)
  unfold Ensures miss Settings.calibrate
  rw [finiteLaw_event]
  simp only [estimate_pad,Set.mem_ofPred_eq]
  apply batch_spec (A.probeP P.clocks P.bits L) (A.probeQ P.clocks L)
    (A.probeP_mem _ _ _) (P.θ/8) (P.θ/8) P.η P.shots hp.count
    (by have := hp.pos; positivity) hp.risk (A.probe_bias _ _ _ _ hp.bits) hp.log
    (fun e => Calibrated P G c x y L (P.report e).1 (P.report e).2)
  intro est hacc
  have ha (j : Index P.clocks) : |est j - A.probeQ P.clocks L j| ≤ P.θ/4 :=
    (hacc j).trans (by linarith)
  have hfx : f x = 1 := by simp [f,cut,hx]
  have hfy : f y = 1 := by simp [f,cut,hy]
  obtain ⟨i,hi,hplus,hF,hd,_⟩ := A.probe_success P.clocks P.bits (weight c) f L P.θ est
    (by exact_mod_cast hL) hp.pos (weight_nonneg _)
    (hc.valid le_rfl _ _ hL) (Search.net_ok G) hfx hfy
    (by rw [hE]; have := hp.pos; positivity) (by rw [hM]; exact hcap) ha
  simp only [Settings.report,hi,Option.getD_some]
  refine ⟨⟨hp,hc,hL,by rw [tick_cast]; exact hplus,?_⟩,⟨?_,hd⟩,work_rate hp i,est,hi,ha⟩
  · exact_mod_cast (show P.shots*steps (tick i) P.bits ≤ work P.bits 1 P.shots i by
      simp only [work,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · intro r hr
    obtain ⟨w,hw,_⟩ := (hx.symm.trans hy).exists_path_of_dist
    obtain ⟨F,hflow,_⟩ := exists_electric_le_path G A.G (Search.net_ok G) w hw
    have he := electric_resistance A.G (Search.net_ok G) hr.2.1.distinct hflow
    have hR : r = Flow.energy F := le_antisymm (he.2.2 _ hr.2.1) (hr.2.2 _ he.2.1)
    rw [hR]
    exact hF F hflow

theorem measureClock_ok (hp : Precision P) (hc : Capacity G c)
    (hx : G.Reachable s x) (hy : G.Reachable s y)
    (hd : 0 < d) (hl : d ≤ L) (hu : (L:ℝ) ≤ U*d)
    (hcap : 4*L*OnePin.mass (cut G s (weight c)) ≤ P.θ*(Calibration.clock P.clocks)^2) :
    Ensures (measureClock P G c x y L)
      (fun X t => Meter G (weight c) x y d U P.θ X ∧ t ≤ rate P * X) P.batchRisk := by
  apply (calibrate_ok hp hc hx hy (hd.trans_le hl) hcap).send
  rintro z t ⟨hz,_,ht,est,hi,ha⟩
  exact ⟨measured_meter hc hd hl hu hp hi ha (by rw [← tick_cast]; exact hz.plus),ht⟩

end PathPrinting.Electrical.Ten
