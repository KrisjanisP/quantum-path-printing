module

public import PathPrinting.BallReadRows
public import PathPrinting.SingleLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Schedule Confidence MeasureTheory
open scoped GraphFlow

variable {V : Type} [Fintype V] (P : Settings)

def sheet (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ) :
    PMF (Index P.clocks → Fin P.shots → Bool) :=
  let L := pair G c x y H
  ((batch (L.probeP P.clocks P.bits H) (L.probeP_mem _ _ _)).map (takeSlots P.shots)).toPMF

def viewRows (d : Index P.clocks → Fin P.shots → Bool) : Index P.clocks → ℝ :=
  estimate P.shots (padSlots false d)

private theorem sheet_resample (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ)
    (i : Index P.clocks) :
    (iidRow (P.coin G c x y H i) P.shots).bind
      (fun row => (P.sheet G c x y H).map (fun d => Function.update d i row)) =
      P.sheet G c x y H := by
  apply resample _ _ (fun d => d i)
  · intros; simp
  · intros; simp
  · intro row d
    unfold sheet batch
    rw [rows_prob, rows_prob]
    convert factor_swap (fun j => iidRow (P.coin G c x y H j) P.shots) i d row using 5 <;> rfl

theorem sheet_fresh (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ)
    (i : P.readMenu.Index) :
    Fresh (fun _ _ _ => True) P.readMenu (P.sheet G c x y H) P.viewRows i := by
  refine ⟨_, _, fun row d => Function.update d (i : Index P.clocks) row, meanOf,
    trivial, P.sheet_resample G c x y H i, ?_, ?_⟩
  · intro row d
    exact congrArg meanOf (Function.update_self (α := Index P.clocks) i row d)
  · intro j hj row d
    exact congrArg meanOf (Function.update_of_ne (α := Index P.clocks) hj row d)

theorem sheet_marginal (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ)
    (i : P.readMenu.Index) :
    Dialogue.marginal P.readMenu (P.sheet G c x y H) P.viewRows i =
      (iidRow (P.coin G c x y H i) P.shots).map meanOf := by
  apply Dialogue.marginal_eq (P.sheet_resample G c x y H i)
  intro row d
  exact congrArg meanOf (Function.update_self (α := Index P.clocks) i row d)

theorem calibrate_sheet (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ) :
    P.calibrate G c x y H = (P.sheet G c x y H).map (fun d => P.report (P.viewRows d)) :=
  rfl

end PathPrinting.Balls.Settings
