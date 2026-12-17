module

public import PathPrinting.FreshClock
public import PathPrinting.HitImage

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Clerk
open Filter Topology
variable {I A C V : Type} (p : Clerk I A C V) (T : ℕ) (o : I → A) (w : List V)

def probability : ℝ :=
  sSup (Set.range fun j => (p.run j T o p.start [] (some w)).toReal)

theorem tends :
    Tendsto (fun j => (p.run j T o p.start [] (some w)).toReal) atTop (𝓝 (p.probability T o w)) := by
  apply tendsto_atTop_ciSup
  · intro i j h
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (p.run_mono T o p.start [] w h)
  · refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one

theorem achieved (h : 2/3 ≤ p.probability T o w) :
    Toss.Approves (fun j => p.compile j T) o w := p.simulate T o w h

end PathPrinting.Hidden.Clerk
