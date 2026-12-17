module

public import PathPrinting.TriadTurn

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin.Grid

theorem gates_le {l h w : ℕ} (hh : 1 ≤ h) (hl : l ≤ 3072*(w+1)*h) :
    gates l h (2000000*h^4) ≤ 120000000000*(w+1)*h^5 := by
  have h₁ : h ≤ h^5 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hh (by decide : 1 ≤ 5))
  have h₂ : h^2 ≤ h^5 := pow_le_pow_right₀ hh (by decide)
  have hw : h^5 ≤ (w+1)*h^5 := Nat.le_mul_of_pos_left _ (by omega)
  calc
    gates l h (2000000*h^4) ≤ gates (3072*(w+1)*h) h (2000000*h^4) := by
      unfold gates panelCost
      gcongr
    _ = 98304000000*(w+1)*h^5+73728*(w+1)*h^2+36*h+16 := by
      unfold gates panelCost
      ring
    _ ≤ 98304000000*(w+1)*h^5+73728*(w+1)*h^5+36*((w+1)*h^5)+16*((w+1)*h^5) := by
      have h₀ := (hh.trans h₁).trans hw
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) _)
          (Nat.mul_le_mul_left _ (h₁.trans hw)))
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 16 h₀)
    _ = 98304073780*((w+1)*h^5) := by ring
    _ ≤ 120000000000*((w+1)*h^5) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem grid_layers {n w J b : ℕ} (s : (grid n w J b).Station) :
    s.j+s.l ≤ 3072*(w+1)*bits b := by
  have hcap : (grid n w J b).cap ≤ 24*(w+1)*2*(32*bits b) := by
    change 2^(steps w+1)*(32*bits b) ≤ _
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (steps_width w).2)
  calc
    s.j+s.l ≤ (grid n w J b).cap+(grid n w J b).cap :=
      Nat.add_le_add s.chosen.first s.chosen.more
    _ ≤ 24*(w+1)*2*(32*bits b)+24*(w+1)*2*(32*bits b) := Nat.add_le_add hcap hcap
    _ = _ := by ring

end PathPrinting.Blocks.Triad
