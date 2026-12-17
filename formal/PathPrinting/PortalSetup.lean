module

public import PathPrinting.PortalShell
public import PathPrinting.PortalCost

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

def dial {V : Type} (P : Settings) (d : V → ℕ) (i : Fin (P.clocks+1)) : Dial V :=
  ⟨P,d,i,0,0⟩

abbrev Stage (c : Sheet) (n : ℕ) (P : Settings) :=
  Option (Fin (P.clocks+1) × Desk (Fin n) (c.Seed n))

variable {c : Sheet} {n : ℕ} [NeZero n] (s : c.Station n) (P : Settings)
    (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) (x y a b : Fin n)

/-- Calibrate once on the parent pins, even if the middle is short.
The numerical reading is discarded; only the clock index is kept. -/
def program : Scribe (Fin n) (Stage c n P)
  | none => (P.calibrate G d x y (radius c)).send fun z =>
      .inr (none,some (z.1,.boot a b))
  | some (i,t) => (step s (dial P d i) G t).send (Scribe.liftTick (fun u => some (i,u)))

def solve := (program s P d G x y a b).run (ticks c n+1) none

theorem solve_eq :
    solve s P d G x y a b =
      (P.calibrate G d x y (radius c)).seq fun z => print s (dial P d z.1) G a b := by
  rw [solve,Scribe.run_succ,program,seq_send]
  congr 1
  funext z
  rw [Scribe.respond_none]
  exact Scribe.lift_run (step := step s (dial P d z.1) G)
    (step' := program s P d G x y a b) (fun u => some (z.1,u)) (fun _ => rfl) _ _

def cap (c : Sheet) (P : Settings) (d : Fin n → ℕ) :=
  ceiling P + hard c (dial P d (Fin.last P.clocks))

omit [NeZero n] in
theorem hard_le (c : Sheet) (i : Fin (P.clocks+1)) :
    hard c (dial P d i) ≤ hard c (dial P d (Fin.last P.clocks)) := by
  have hl : i.val ≤ (Fin.last P.clocks).val := Nat.le_of_lt_succ i.isLt
  unfold hard Sheet.inspectCap Dial.stride dial
  dsimp only
  have ht : Schedule.tick i ≤ Schedule.tick (Fin.last P.clocks) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hl)
  unfold Schedule.steps
  gcongr <;> exact Nat.clog_mono_right 2 (Nat.mul_le_mul_right _ ht)

theorem solve_runs (hb : BinaryHeight c.H) :
    Builds (Shot G d) (solve s P d G x y a b) ∧ Bound (solve s P d G x y a b) (cap c P d) := by
  have ht : Builds (Shot G d) (P.calibrate G d x y (radius c)) := by
    obtain ⟨i,hi⟩ := radius_binary c
    rw [hi]
    exact Shot.calibrate ..
  rw [solve_eq,cap]
  exact ⟨ht.seq fun z => (runs s (dial P d z.1) G hb a b).1,
    (calibration_bound P G d x y (radius c)).seq fun z =>
      (runs s (dial P d z.1) G hb a b).2.weaken (hard_le P d c z.1)⟩

end PathPrinting.Blocks.Portal
