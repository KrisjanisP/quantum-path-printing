module

public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace PathPrinting.SeedWalk

variable {L : ℕ}

def selected (s : Finset (Fin L)) : Fin L → Bool := fun i => decide (i ∈ s)

theorem selected_count (s : Finset (Fin L)) :
    (List.ofFn (selected s)).count true = s.card := by
  rw [List.count_ofFn]
  simp [selected]

end PathPrinting.SeedWalk
