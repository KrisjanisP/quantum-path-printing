module

public import PathPrinting.Uniform

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open ProbabilityTheory MeasureTheory

/-- Uniform counting probability, without a measurable-space parameter. -/
def chance {A : Type} [Fintype A] (S : Set A) : ℝ :=
  let _ : MeasurableSpace A := ⊤
  (uniformOn (Set.univ : Set A)).real S

lemma chance_eq {A : Type} [Fintype A] [Nonempty A] (S : Set A) :
    chance S = (S.toFinite.toFinset.card:ℝ) / Fintype.card A := by
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  rw [chance,Measure.real,uniformOn_univ,Measure.count_apply_finite S S.toFinite,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]

end PathPrinting.SeedWalk
