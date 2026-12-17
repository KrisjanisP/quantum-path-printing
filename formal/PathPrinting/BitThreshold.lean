module

public import PathPrinting.BitClock

@[expose] public section
namespace PathPrinting.Bits

theorem Net.finish (b i : ℕ) :
    Net 6 (roundDepth b) [power b i] [threshold b i] := by
  let w := width b
  let x := power b i
  let a : Word (ClockIn b) w := fun _ => base b
  let n : Word (ClockIn b) w := fun s => x s <<< b
  let d : Word (ClockIn b) w := fun s => a s + x s
  have h₀ : Net 6 1 [x] [a,x,n] :=
    .layer (by simp) (by simp) (.cons (.const _) (.cons (.copy (by simp))
      (.cons (Emit.left (x := x) (by simp) b) .nil)))
  have h₁ : Net 6 (w+2) [a,x,n] [d,n] :=
    ((Net.add (width_pos b) a x).frame [n]).widen (by simp)
  have h₂ : Net 6 1 [d,n] [n,d] := .layer (by simp) (by simp) (.copy (by simp))
  exact (((h₀.seq h₁).seq h₂).seq
    (Net.quotient (width_pos b) n d (denom_pos b i))).more (by
      dsimp [w,roundDepth]; nlinarith)

theorem Net.thresholds (b i : ℕ) :
    Net 6 ((i+2)*roundDepth b) [clock b] [threshold b i] := by
  rw [Nat.succ_mul (i+1)]
  exact (Net.powers b i).seq (Net.finish b i)

def stageDepth (b i : ℕ) := (i+2)*roundDepth b+2

/-- The first layer will duplicate the clock. The last layer exposes
only that clock and the numerator. -/
theorem Net.stage (b i : ℕ) :
    Net 7 ((i+2)*roundDepth b+1) [clock b,clock b] [clock b,threshold b i] := by
  let x := clock b
  let y := threshold b i
  have h₁ : Net 7 ((i+2)*roundDepth b) [x,x] [y,x] := (Net.thresholds b i).frame [x]
  have h₂ : Net 7 1 [y,x] [x,y] := .layer (by simp) (by simp) (.copy (by simp))
  exact h₁.seq h₂

end PathPrinting.Bits
