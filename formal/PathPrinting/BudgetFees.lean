module

public import PathPrinting.ContestSuccess
public import PathPrinting.BudgetGrant

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit

theorem inspect_nonneg (A : Kit) {T : ℝ} (ht : 0 ≤ T) : 0 ≤ A.inspectPrice T := by
  unfold inspectPrice screenPrice price Dial.rowTime Dial.lightTime Batch.time
  positivity

def multiplier (A : Kit) (fee : ℝ) := A.inspectPrice (Ten.rate A.P) + fee

theorem multiplier_nonneg (A : Kit) {fee : ℝ} (h : 0 ≤ fee) :
    0 ≤ A.multiplier fee := by
  exact add_nonneg (A.inspect_nonneg (Ten.rate_nonneg A.P)) h

theorem inspect_linear (A : Kit) {X fee : ℝ} (hx : 1 ≤ X) (hf : 0 ≤ fee) :
    A.inspectPrice (Ten.rate A.P * X) + fee ≤ A.multiplier fee * X := by
  have ha (t : ℝ) : A.inspectPrice (t*X) =
      A.inspectPrice t * X - A.inspectPrice 0 * (X-1) := by
    unfold inspectPrice screenPrice price Dial.rowTime Dial.lightTime Batch.time
    ring
  have hz := A.inspect_nonneg (T := 0) le_rfl
  have h1 : 0 ≤ A.inspectPrice 0 * (X-1) := mul_nonneg hz (by linarith)
  have h2 : 0 ≤ fee * (X-1) := mul_nonneg hf (by linarith)
  rw [ha]
  unfold multiplier
  nlinarith

def nested (A : Kit) (P : Fin 10 → Balls.Settings) (B : ℝ) :=
  Ten.overhead P + A.b.count*((B+4)+(B+4))

theorem nested_nonneg (A : Kit) (P : Fin 10 → Balls.Settings) {B : ℝ} (h : 0 ≤ B) :
    0 ≤ A.nested P B := by
  unfold nested
  have hp := Ten.overhead_nonneg P
  positivity

theorem race_linear (A : Kit) (P : Fin 10 → Balls.Settings) (T Y B : ℝ) :
    A.racePrice T (Ten.overhead P * Y) ((B+4)*Y) =
      A.inspectPrice T + A.nested P B * Y := by
  unfold racePrice nested
  ring

end PathPrinting.Electrical.Kit
