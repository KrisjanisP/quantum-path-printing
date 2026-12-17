module

public import PathPrinting.PayPower

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

/-- Depends on the fixed rules, not on the graph order or confidence. -/
def frameFactor (R : Rules) : ℕ := 2 * (⌈1 / margin R.q R.γ⌉₊ + 1)

theorem Ten.Public.frame_depth {R : Rules} {g n : ℕ} {β α : ℝ}
    (h : Ten.Public R g n β α) :
    2 * (driver R g n).depth ≤ frameFactor R * Ten.size n := by
  obtain ⟨hl, hs, _, _⟩ := Ten.logs h.order
  change 2 * Prefix.levels R n ≤ _
  unfold Prefix.levels frameFactor
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_succ _) (hl.trans hs))

end PathPrinting.Electrical
