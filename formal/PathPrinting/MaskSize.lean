module

public import PathPrinting.MaskBits

@[expose] public section
namespace PathPrinting.Blocks.Thin.Grid

/-- b can include additional confidence bits. The two tape lengths
are bounded before choosing the accuracy of the mask. -/
def bits (b : ℕ) := 2*b+40

abbrev grid (n w J b : ℕ) : Grid where
  n := n
  w := w
  J := J
  d := steps w
  g := steps w+1+Nat.clog 2 (32*(32*bits b))
  t := 32*bits b
  T := 32*bits b

theorem up_le {m : ℕ} (hm : 1 ≤ m) : up m ≤ 2*m := by
  rcases hm.eq_or_lt with he|hl
  · rw [← he,up,Nat.clog_of_right_le_one (by decide)]
    decide
  have hp := Nat.clog_pos (b := 2) (by decide) hl
  have hu := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hl
  unfold up
  rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
  omega

variable {b n w J : ℕ}

theorem grid_slack (n w J b : ℕ) :
    32*(grid n w J b).cap ≤ 2^(grid n w J b).g ∧
      2^(grid n w J b).g ≤ 64*(grid n w J b).cap := by
  let t := 32*bits b
  have ht : 0 < 32*t := by unfold t bits; positivity
  change 32*(2^(steps w+1)*t) ≤ 2^(steps w+1+Nat.clog 2 (32*t)) ∧
    2^(steps w+1+Nat.clog 2 (32*t)) ≤ 64*(2^(steps w+1)*t)
  rw [pow_add _ (steps w+1)]
  have lo := Nat.mul_le_mul_left (2^(steps w+1)) (le_up (32*t))
  have hi := Nat.mul_le_mul_left (2^(steps w+1)) (up_le ht)
  unfold up at lo hi
  constructor <;> linarith

theorem grid_size (hw : w+1 ≤ 2^b) (n J : ℕ) : 64*(grid n w J b).cap ≤ 2^bits b := by
  have ht : bits b ≤ 40*2^b := by
    have := Nat.lt_two_pow_self (n := b)
    unfold bits
    omega
  have hd := (steps_width w).2.trans (Nat.mul_le_mul_left 24 hw)
  change 64*(2^(steps w+1)*(32*bits b)) ≤ 2^(2*b+40)
  rw [pow_succ, two_mul b,pow_add _ (b+b),pow_add]
  calc
    _ ≤ 64*(24*2^b*2*(32*(40*2^b))) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem grid_width (hw : w+1 ≤ 2^b) (n J : ℕ) : (grid n w J b).g ≤ bits b := by
  by_contra! h
  exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) h).not_ge
    ((grid_slack n w J b).2.trans (grid_size hw _ _))

theorem grid_time (b : ℕ) : 32*bits b+1 ≤ 2^bits b := by
  have h := grid_size (b := b) (w := 0)
    (by simpa using (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := b))) 1 1
  have hu : 32*bits b ≤ (grid 1 0 1 b).cap := Nat.le_mul_of_pos_left _ (by positivity)
  have hh : 0 < bits b := by unfold bits; omega
  omega

theorem grid_input (hx : n ≤ 2^b) : n ≤ 2^bits b :=
  hx.trans (pow_le_pow_right₀ (by decide) (by unfold bits; omega))

end PathPrinting.Blocks.Thin.Grid
