module

public import PathPrinting.LocalRange
public import PathPrinting.LocalExact
public import PathPrinting.TestIndex

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Machine
open Filter Topology
variable {I A H B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : Machine I A H B C V)
    (T : ℕ) (o : I → A) (w : List V)

theorem bounded : BddAbove (Set.range fun j => m.success j o w T) := by
  refine ⟨1,?_⟩
  rintro _ ⟨j,rfl⟩
  change m.success j o w T ≤ 1
  rw [m.halt_eq]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one

theorem tends : Tendsto (fun j => m.success j o w T) atTop (𝓝 (m.probability T o w)) :=
  tendsto_atTop_ciSup (m.success_mono o w T) (m.bounded T o w)

/-- Finite approximations may only reach 2/3 in the limit. Timeouts
can add mass to a projected stream but cannot erase a successful halt. -/
theorem simulate (h : m.Wins T o w) :
    Approaches (fun j => (m.press j).stream T) o w := by
  intro a ha
  filter_upwards [(m.tends T o w).eventually (Ioi_mem_nhds (ha.trans_le h))] with j hj
  exact (le_of_lt hj).trans (m.success_le j o w T)

end PathPrinting.Deferred.Machine
