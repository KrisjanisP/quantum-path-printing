module

public import PathPrinting.BallCalibration
public import PathPrinting.BallSignal

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open SimpleGraph GraphFlow Slots Forest Schedule Paid
open scoped GraphFlow

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {b A H : ℕ} {α T : ℝ} {c : V → ℕ} {P : Settings} {r : P.Reading}

def shared (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1)) : Probe V :=
  fun D u v => (pair D c u v H).estimateAt i P.bits P.shots H

theorem Calibrated.room (hr : P.Calibrated G c x y (16*H) T r)
    (h : P.Ready b A α) (hc : Capacity G c) (hH : 1 ≤ H) :
    Room G x (weight c) H (tick r.1) := by
  have hv := hc.valid le_rfl x y (show 1 ≤ 16*H by omega)
  have he := hr.1
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv he
  have hj : (2:ℝ) ≤ tick r.1 := by exact_mod_cast tick_ge _
  obtain ⟨f,_,hf⟩ := (pair G c x y (16*H)).twoState_plus_minimum _ _ _
    (by positivity) hj hv (Search.net_ok G)
  exact room_of_plus (weight_nonneg _) (by exact_mod_cast hH) hj h.upper
    (y := y) (f := f) (hf.symm.trans_le he)

theorem Calibrated.reuse (hr : P.Calibrated G c x y (16*H) T r)
    (h : P.Ready b A α) (hc : Capacity G c) (hH : 1 ≤ H)
    (hd : D ≤ G) (hu : ClockReuse.Ball G x u (16*(H:ℝ)))
    (hv : ClockReuse.Ball G x v (16*(H:ℝ))) :
    ‖(pair D c u v H).twoState H (tick r.1) 1‖^2 ≤ 4*P.θ := by
  have hl := hc.valid le_rfl x y (show 1 ≤ 16*H by omega)
  have he := hr.1
  rw [Nat.cast_mul,Nat.cast_ofNat] at hl he
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  exact (pair G c x y (16*H)).twoState_reuse (pair D c u v H) (weight c)
    (16*H) (tick r.1) P.θ H (by positivity) (by exact_mod_cast tick_ge _)
    (weight_nonneg _) h.upper hl (hc.valid hd _ _ hH) (Search.net_ok G)
    (Search.net_ok D) he hd hh (by linarith) hu hv

/-- Every fixed-clock estimate is charged, but only the estimates
between eligible pins have a numerical obligation. -/
theorem Calibrated.probed (hr : P.Calibrated G c x y (16*H) T r)
    (h : P.Ready b A α) (hc : Capacity G c) (hH : 1 ≤ H) :
    Probed (P.shared c H r.1) G x H (5*P.θ) T P.η := by
  intro D hd u v
  have hs := (pair D c u v H).estimateAt_spec r.1 P.bits P.shots (Search.net_ok D)
    (hc.valid hd u v hH) (weight_nonneg c) (by exact_mod_cast hH)
    h.positive h.prec h.count h.error h.log
  exact hs.weaken (fun _ ha hu hv => ha (hr.reuse h hc hH hd hu hv)) hr.2.2 le_rfl

theorem Calibrated.draw_error (hr : P.Calibrated G c x y (16*H) T r)
    (h : P.Ready b A α) (hc : Capacity G c) (hH : 1 ≤ H)
    (hy : ClockReuse.Ball G x y (16*(H:ℝ))) :
    2*‖(pair G c x y H).twoState H (tick r.1) 1‖ + 2/(2:ℝ)^P.bits ≤ P.γ^2/10000 := by
  have hx : ClockReuse.Ball G x x (16*(H:ℝ)) :=
    clockBall_iff.mpr ⟨.rfl,by simp⟩
  have hs := hr.reuse h hc hH le_rfl hx hy
  have hn : ‖(pair G c x y H).twoState H (tick r.1) 1‖ ≤ 2*Real.sqrt P.θ := by
    nlinarith [Real.sq_sqrt h.positive.le,Real.sqrt_nonneg P.θ]
  linarith [h.prec,h.bias]

end PathPrinting.Balls.Settings
