module

public import PathPrinting.NeighborPick
public import PathPrinting.NeighborCost
public import PathPrinting.BallSurvey

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Schedule Forest Paid Confidence
open scoped GraphFlow

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {b A H i j : ℕ} {α T : ℝ} {c : V → ℕ} {P : Settings} {B : Bank V c}

local instance {E : Type} : MeasurableSpace (Option E) := ⊤

def Settings.probeSlots (P : Settings) (B : Bank V c) (r : ℕ) (G : SimpleGraph V)
    (b A : ℕ) (x y : V) (H : ℕ) (l : Fin (P.clocks+1)) : Paid (Finset V) :=
  let law := (pair G c x y H).edgeDraw (tick l) P.bits (tick_ge _) H
  surveySlots B r G x y b A P.γ (tick l) (Search.net G).tail (P.shared c H l)
    (chargedRow law.toMeasure P.draws (steps (tick l) P.bits))

theorem Window.probeSlots (W : Window p b A α i j x y)
    (S : Scale P.γ ((j-i : ℕ):ℝ) H) (h : P.Ready b A α) (hc : Capacity G c)
    (hB : CoversGraph B G) (r : ℕ)
    {q : P.Reading} (hq : P.Calibrated G c x y (16*H) T q) :
    Meets (P.probeSlots B r G b A x y H q.1) (Divider p b A i j (fraction P.γ))
      (4*P.draws*T + surveyCalls b A P.draws*(10*r*T))
      (P.selectionRisk + surveyCalls b A P.draws*(3/4:ℝ)^r) := by
  have hpos := W.length_pos.trans_le S.lower
  have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
  obtain ⟨hy,hd⟩ := W.clock_end S.lower
  have hball : ClockReuse.Ball G x y (16*(H:ℝ)) := clockBall_iff.mpr ⟨hy,by linarith⟩
  have he := hq.draw_error h hc hH hball
  have hs := Window.samples (pair G c x y H) (Search.net_ok G) W S h.small
    (tick q.1) P.bits (tick_ge _) (hc.valid le_rfl _ _ hH) (weight_nonneg c)
    he h.miss h.trials (steps (tick q.1) P.bits)
  have hh := W.surveySlots S hB r h.small h.tol (hq.room h hc hH) (end_mem G)
    (hq.probed h hc hH) (by positivity) (hq.tick_le h) h.error.le hs
  have hn : (1:ℝ) ≤ P.shots := by exact_mod_cast h.count
  have hb : (steps (tick q.1) P.bits:ℝ) ≤ T :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hn).trans hq.2.2
  have hbill := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) P.draws)
  exact hh.weaken (fun _ f => f) (by linarith) (by unfold Settings.selectionRisk; linarith)

end PathPrinting.Balls
