module

public import PathPrinting.BranchMass

@[expose] public section
namespace PathPrinting.Deferred
variable {B X : Type} [Fintype B] {t : ℕ}

/-- Sum a fresh selective measurement after folding the old histories.
No injectivity is needed for either the reported values or the states. -/
theorem log_bind (d : PMF (Log B t)) (e : PMF (Log B (t+1)))
    (k : Log B t → PMF B) (report : Log B t → B → X)
    (mass : ∀ l : Log B (t+1), e l = d (older l) * k (older l) (l 0)) :
    d.bind (fun l => (k l).map (report l)) =
      e.map (fun l => report (older l) (l 0)) := by
  classical
  apply PMF.ext
  intro x
  simp only [PMF.bind_apply,PMF.map_apply,tsum_fintype,Finset.mul_sum,mass]
  have h := log_sum (fun (l : Log B t) b =>
    if x = report l b then d l * k l b else 0)
  rw [h]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> simp

theorem log_start (d : PMF B) (e : PMF (Log B 0)) (report : B → X)
    (mass : ∀ l, e l = d (l 0)) :
    d.map report = e.map (fun l => report (l 0)) := by
  classical
  apply PMF.ext
  intro x
  simp only [PMF.map_apply,tsum_fintype,mass]
  exact (log_zero (fun b => if x = report b then d b else 0)).symm

end PathPrinting.Deferred
