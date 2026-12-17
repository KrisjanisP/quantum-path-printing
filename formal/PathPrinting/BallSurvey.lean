module

public import PathPrinting.BallStep

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Schedule Forest Paid Confidence
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {b A H i j : ℕ} {α T : ℝ} {c : V → ℕ} {P : Settings}

local instance {E : Type} : MeasurableSpace (Option E) := ⊤

def Settings.surveyAt (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ)
    (x y : V) (H : ℕ) (l : Fin (P.clocks+1)) : Paid (Finset V) :=
  let law := (pair G c x y H).edgeDraw (tick l) P.bits (tick_ge _) H
  survey G x y b A P.γ (tick l) (weight c) (Search.net G).tail (P.shared c H l)
    (chargedRow law.toMeasure P.draws (steps (tick l) P.bits))

/-- One shared clock drives both sampling and all the conditional
measurements, including those on disconnected deleted graphs. -/
theorem Window.surveyAt (W : Window p b A α i j x y)
    (S : Scale P.γ ((j-i : ℕ):ℝ) H) (h : P.Ready b A α) (hc : Capacity G c)
    {r : P.Reading} (hr : P.Calibrated G c x y (16*H) T r) :
    Meets (P.surveyAt G c b A x y H r.1) (Divider p b A i j (fraction P.γ))
      (4*P.draws*T) P.selectionRisk := by
  have hpos := W.length_pos.trans_le S.lower
  have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
  obtain ⟨hy,hd⟩ := W.clock_end S.lower
  have hball : ClockReuse.Ball G x y (16*(H:ℝ)) := clockBall_iff.mpr ⟨hy,by linarith⟩
  have ht := hr.2.2
  have ht' : 0 ≤ T := (by positivity : 0 ≤ (P.shots:ℝ)*steps (tick r.1) P.bits).trans ht
  have he := hr.draw_error h hc hH hball
  have hs := Window.samples (pair G c x y H) (Search.net_ok G) W S h.small
    (tick r.1) P.bits (tick_ge _) (hc.valid le_rfl _ _ hH) (weight_nonneg c)
    he h.miss h.trials (steps (tick r.1) P.bits)
  have hh := W.survey S h.small h.tol (hr.room h hc hH) (end_mem G)
    (hr.probed h hc hH) ht' h.error.le hs
  have hn : (1:ℝ) ≤ P.shots := by exact_mod_cast h.count
  have hb : (steps (tick r.1) P.bits:ℝ) ≤ T :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hn).trans ht
  have hbill := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) P.draws)
  exact hh.weaken (fun _ h => h) (by linarith) le_rfl

end PathPrinting.Balls
