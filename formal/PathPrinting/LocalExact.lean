module

public import PathPrinting.LocalRounds

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred
variable {I A H B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]

/-- Inspect the terminal control together with the emitted string.
The control test distinguishes actual halting from a coincidentally
correct prefix on a timeout. -/
def Press.terminal (p : Press I A H B C V) (t : ℕ) (o : I → A) : PMF (Option C × List V) :=
  (p.run o t).map Prod.fst

theorem Press.terminal_eq (p : Press I A H B C V) (t : ℕ) (o : I → A) (w : List V) :
    (p.terminal t o (none,w)).toReal =
      ∑ b, p.back o w t (p.beginAt b) (p.prepare b) := by
  classical
  rw [← log_zero (fun b => p.back o w t (p.beginAt b) (p.prepare b))]
  change _ = ∑ l : Log B 0, p.back o w t (p.record l) (p.branch o 0 l)
  rw [p.sum_back o w t 0,Nat.zero_add,terminal,p.run_eq,PMF.map_comp]
  change (((p.weights o t).map p.record) (none,w)).toReal = _
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : p.record l = (none,w)
    · simp [leaf,h,p.weights_apply]
    · simp [leaf,h,Ne.symm h]
  · intro l _
    split
    · exact (p.weights o t).apply_ne_top l
    · simp

theorem Machine.halt_eq (m : Machine I A H B C V) (j T : ℕ) (o : I → A) (w : List V) :
    m.success j o w T = ((m.press j).terminal T o (none,w)).toReal := by
  rw [m.success_eq,Press.terminal_eq]

end PathPrinting.Deferred
