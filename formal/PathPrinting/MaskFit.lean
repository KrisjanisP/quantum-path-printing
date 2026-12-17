module

public import PathPrinting.MaskReady
public import PathPrinting.MaskPower
public import PathPrinting.MaskSize

@[expose] public section
namespace PathPrinting.Blocks.Thin.Grid
open Electrical

variable {b n w J : ℕ}

theorem grid_fit (hw : w+1 ≤ 2^b) (hj : J ≤ 2^b) (hb : BinaryHeight J) (n : ℕ) :
    (grid n w J b).Fits := by
  have hpos : 0 < J := by obtain ⟨i,rfl⟩ := hb; positivity
  have hcap := grid_size hw n J
  have hsl := grid_slack n w J b
  refine ⟨hpos,hb,(steps_width w).1,Nat.le_add_right _ _,?_,?_,?_⟩
  · exact le_trans (by omega) hsl.1
  · change 32*J ≤ 2^(32*bits b)
    apply (Nat.mul_le_mul_left 32 hj).trans
    rw [show 32 = 2^5 by decide,← pow_add]
    exact pow_le_pow_right₀ (by decide) (by unfold bits; omega)
  · exact fresh_le (h := bits b) (by unfold bits; omega) (grid_input hw)
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans hcap)
      (hsl.2.trans hcap) (grid_time b)

theorem grid_tape (hw : w+1 ≤ 2^b) (hn : n ≤ 2^b) (s : (grid n w J b).Station) :
    tape s ≤ 1038336*(w+1)*(bits b)^2 :=
  s.chosen.bits (C := 32) s.sized rfl (grid_input hn) (grid_width hw _ _) le_rfl le_rfl

end PathPrinting.Blocks.Thin.Grid
