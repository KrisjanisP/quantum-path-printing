module

public import PathPrinting.FlagEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Slots

variable {V A E D : Type} [Fintype A] [Fintype E] [Fintype D]

abbrev Ancillas (b k : ℕ) := (Fin k → Bool) × Fin (2^b)

def zeroAncillas (b k : ℕ) : Ancillas b k := (fun _ => false, 0)

/-- Every output of the comparison and flag registers, before readout.
Each value is the vector of amplitudes on the slot register. -/
def Layout.fullState (L : Layout V A E D) (b k : ℕ) (h α z : ℝ)
    (T : Set V) (s : A → ℝ) (r : Ancillas b k) : Space A E D :=
  Comparison.run b z (Reflection.walkCLM (edgeProjector A E D) (L.vertexProjector h α T))
    (Comparison.hadamard b) k Comparison.blank r.1 r.2 (start E D α s)

theorem Layout.fullState_zero (L : Layout V A E D) (b k : ℕ) (h α z : ℝ)
    (T : Set V) (s : A → ℝ) :
    L.fullState b k h α z T s (zeroAncillas b k) = L.finiteState b k h α z T s := rfl

theorem Layout.fullState_energy (L : Layout V A E D) (b k : ℕ) (h α z : ℝ)
    (T : Set V) (s : A → ℝ) :
    (∑ r, ‖L.fullState b k h α z T s r‖^2) = α^2 * ∑ a, (s a)^2 := by
  rw [Fintype.sum_prod_type, ← start_norm_sq (E := E) (D := D)]
  exact Comparison.blank_energy b k z _ (fun v => by
    rw [Reflection.walkCLM_apply,Reflection.walk_norm]) _

theorem Layout.fullState_one (L : Layout V Unit E D) (b k : ℕ) (h z : ℝ)
    (T : Set V) : (∑ r, ‖L.fullState b k h 1 z T (fun _ => 1) r‖^2) = 1 := by
  rw [Layout.fullState_energy]
  simp

theorem Layout.fullState_two (L : Layout V Bool E D) (b k : ℕ) (h z s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    (∑ r, ‖L.fullState b k h scale z ∅ (signs s) r‖^2) = 1 := by
  rw [Layout.fullState_energy]
  rcases hs with rfl | rfl <;> norm_num [scale_sq,Fintype.sum_bool,signs]

end PathPrinting.Slots
