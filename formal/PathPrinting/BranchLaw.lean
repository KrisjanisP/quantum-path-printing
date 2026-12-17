module

public import PathPrinting.BranchOnline
public import PathPrinting.BranchProgram

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)

/-- Success tests the string actually present at the limit. In particular,
stopped branches retain all earlier writes. -/
def Wins (T : ℕ) (o : I → A) (w : List V) : Prop :=
  (2:ℝ)/3 ≤ ((p.stream T o) w).toReal

variable [FiniteDimensional ℂ H]

/-- Exact output law, simultaneously for every oracle and output, for
the circuit chosen before either one. -/
theorem defer (T : ℕ) (o : I → A) (w : List V) :
    ‖(p.circuit T).yes w ((p.circuit T).state T o)‖^2 = ((p.stream T o) w).toReal := by
  classical
  rw [p.stream_eq,p.accepts,p.output_prob]

theorem wins_eq (T : ℕ) : (p.circuit T).Wins T = p.Wins T := by
  funext o w
  rw [Adversary.Circuit.Wins,Wins,p.defer]

end PathPrinting.Deferred.Press
