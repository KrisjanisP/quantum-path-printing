module

public import PathPrinting.WholeRoot
public import PathPrinting.FrameBound

@[expose] public section
namespace PathPrinting.Electrical
open Ten

/-- Use the square of the multiplier inside the integer root. Rounding
the volume root before multiplying would give a different timeout. -/
def wholeLimit (n K M : ℕ) : ℕ :=
  let a := (size n)^800*2
  exchange n * (1+ceilRoot (a^2*(K*M)))

def limitWord (n K M : ℕ) : BitVec (830*size n) :=
  BitVec.ofNat _ (wholeLimit n K M)

theorem wholeLimit_eq (n K M : ℕ) : wholeLimit n K M = ceiling n K M := by
  unfold wholeLimit ceiling quote tariff
  dsimp only
  rw [scaledRoot_eq]
  push_cast
  norm_num

variable {R : Rules} {g n K M : ℕ} {β α : ℝ} (h : Public R g n β α)
include h

theorem Ten.Public.whole_timer (K M : ℕ) : wholeLimit n K M = timer R g n K M :=
  (wholeLimit_eq n K M).trans (h.timer_eq_ceiling K M).symm

theorem Ten.Public.limitWord_val (hk : K ≤ n) (hm : M ≤ 2*n^2) :
    (limitWord n K M).toNat = timer R g n K M := by
  rw [limitWord,BitVec.toNat_ofNat,h.whole_timer]
  exact Nat.mod_eq_of_lt (h.timer_bound hk (by exact_mod_cast hm))

end PathPrinting.Electrical
