module

public import PathPrinting.TableTimerBits

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

def counterFactor (b k : ℕ) (α a C : ℝ) :=
  timerFactor k α a C + 1 + (widthLog (9+3*tickRate b α+4) + timerFactor k α a C + 1)

theorem widthLog_le {d i : ℕ} (h : d ≤ 2^i) : widthLog d ≤ i+1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have : 0 < 2^i := by positivity
  omega

theorem cycle_bits {b k L d : ℕ} {α a C : ℝ} (hl : 1 ≤ L)
    (hd : d ≤ 2^(timerFactor k α a C*L)) :
    widthLog d + widthLog (cycleFuel b α d) ≤ counterFactor b k α a C*L := by
  let r := 3*tickRate b α + 4
  let t := timerFactor k α a C
  have hi : cycleFuel b α d ≤ 2^(widthLog (9+r) + t*L) := by
    rw [cycleFuel_eq,pow_add]
    have h : 9+r ≤ 2^widthLog (9+r) :=
      (Nat.le_succ _).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    have he : 1 ≤ 2^(t*L) := Nat.one_le_pow _ _ (by decide)
    change 9+r*d ≤ (9+r)*2^(t*L)
    change d ≤ 2^(t*L) at hd
    nlinarith
  refine (Nat.add_le_add (widthLog_le hd) (widthLog_le hi)).trans ?_
  unfold counterFactor
  rw [show 9+3*tickRate b α+4 = 9+r by dsimp [r]; omega]
  have := Nat.le_mul_of_pos_right (widthLog (9+r)) hl
  dsimp only [t]
  nlinarith

end PathPrinting.Balls
