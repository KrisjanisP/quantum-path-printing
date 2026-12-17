module

public import PathPrinting.BallReadMenu
public import PathPrinting.BallTickets
public import PathPrinting.BallOrder
public import PathPrinting.DemandLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Schedule Confidence MeasureTheory
open scoped GraphFlow

variable {V : Type} [Fintype V] {Q : Pricing} (P : Settings)

abbrev coin (D : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ) (i : Index P.clocks) :=
  ProbabilityTheory.bernoulliMeasure true false
    ⟨(pair D c x y H).probeP P.clocks P.bits H i,
      (pair D c x y H).probeP_mem P.clocks P.bits H i⟩

/-- The finite table is a coupling only. Each row actually requested
can be paid for and generated one Boolean at a time. -/
theorem calibrate_builds (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ)
    (h : ∀ i, Q Bool (P.coin G c x y H i).toPMF (steps (tick i.1) P.bits)) :
    Builds Q (P.calibrate G c x y H) := by
  let _ : Fintype P.readMenu.Index := inferInstanceAs (Fintype (Index P.clocks))
  let L := pair G c x y H
  let v : (Index P.clocks → Fin P.shots → Bool) → Index P.clocks → ℝ :=
    fun d => estimate P.shots (padSlots false d)
  have he := expose_rows (P := Bundled Q) P.readMenu v
    (L.probeP P.clocks P.bits H) (L.probeP_mem _ _ _) (fun _ x => meanOf x)
    (fun _ _ => rfl) (fun i => Builds.mean (P.coin G c x y H i) (h i) P.shots)
  exact (P.report_tree.demand he).expand

end PathPrinting.Balls.Settings

namespace PathPrinting.Builds
open Balls
variable {Q : Pricing}

theorem seek_below {read : ℕ → Paid ℝ} (n j : ℕ)
    (h : ∀ i, j ≤ i → i < j+n → Builds Q (read i)) :
    Builds Q (Balls.seek read n j) := by
  induction n generalizing j with
  | zero => exact ret Q _
  | succ n ih =>
    rw [Balls.seek]
    apply (h j le_rfl (by omega)).seq
    intro a
    split
    · exact ret Q _
    · exact ih (j+1) (fun i hlo hhi => h i (by omega) (by omega))

theorem seek {read : ℕ → Paid ℝ} (h : ∀ i, Builds Q (read i)) (n j : ℕ) :
    Builds Q (Balls.seek read n j) :=
  seek_below n j (fun i _ _ => h i)

end PathPrinting.Builds
