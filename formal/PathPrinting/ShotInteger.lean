module

public import PathPrinting.ShotShift
public import PathPrinting.ShotCount
public import PathPrinting.ShotSurvey

@[expose] public section
namespace PathPrinting
open Balls Electrical Paid

structure Balls.Settings.ClockRule (P : Settings) where
  cut : Fin (P.shots+1)
  ok : P.Cutoff cut

/-- The installed comparison uses the shifted word. The analytic value of
theta is used only to prove that the comparison agrees with the scan. -/
def Electrical.Ten.clockRule (R : Rules) (g n : ℕ) (i : Fin 10) :
    ((driver R g n).P i).ClockRule where
  cut := ⟨(clockCutWord n i).toNat,by rw [clockCutWord_val]; exact (clockCut n i).isLt⟩
  ok := by
    intro a
    change a.val ≤ (clockCutWord n i).toNat ↔ _
    rw [clockCutWord_val]
    exact clockCut_iff R g n i a

noncomputable section
namespace Balls.Settings

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} {w : Bounds} {d k : ℕ}
  (P : Settings) (S : Socket G I) (room : w.Room P) (hk : 0 < k)
  (c : V → ℕ) (x y : V) (rule : P.ClockRule)

def indexJob {q : ℕ} (hq : q ≤ 5*w.N) :
    Job (stock S c w) d k 0 ((P.calibrate G c x y (2^q)).send Prod.fst) :=
  ((P.countedJob c x y S room hk hq rule.cut).map Prod.fst).same (by
    rw [← P.countClock_eq G c x y _ _ rule.ok,send_send]
    rfl)

/-- The preliminary search consumes the selected minus count directly.
There is a fresh calibration at each tested height. -/
def seekCounts (n j : ℕ) (h : j+n ≤ 5*w.N+1) :
    Job (stock S c w) d k 0
      (seek (fun i => (P.calibrate G c x y (2^i)).send Prod.snd) n j) := by
  induction n generalizing j with
  | zero => exact Job.pure _
  | succ n ih =>
    rw [seek,← P.countClock_eq G c x y _ rule.cut rule.ok,send_send,seq_send]
    apply (P.countedJob c x y S room hk (by omega : j ≤ 5*w.N) rule.cut).seq (b := 0)
    intro a
    have he : (Board.half a.2 = true) ↔ (1:ℝ)/2 ≤ (P.reportCount a).2 := by
      rw [Board.half_eq,decide_eq_true_eq]
      rfl
    by_cases ha : Board.half a.2 = true
    · rw [ite_eq_left (he.mp ha)]
      exact Job.pure _
    · rw [ite_eq_right (mt he.mpr ha)]
      exact ih (j+1) (by omega)

include room hk rule in
theorem seekCounts_law (n j : ℕ) (h : j+n ≤ 5*w.N+1) (u e : ℕ) (hu : u ≤ e) :
    ((P.seekCounts S room hk c x y rule n j h (d := d)).code.run u e).law =
      (stretch k (seek (fun i => (P.calibrate G c x y (2^i)).send Prod.snd) n j)).timeout (e-u) :=
  Job.run_law _ u e hu

end Balls.Settings
end
end PathPrinting
