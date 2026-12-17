module

public import PathPrinting.BitTimes
public import PathPrinting.BitQuotient
public import PathPrinting.BitValue

@[expose] public section
namespace PathPrinting.Bits

def roundDepth (b : ℕ) := (width b+6)^2

theorem Net.initial (b : ℕ) : Net 6 (roundDepth b) [clock b] [initPower b] := by
  let w := width b
  let j := clock b
  let one : Word (ClockIn b) w := fun _ => 1
  let x : Word (ClockIn b) w := fun s => j s - 1
  let n : Word (ClockIn b) w := fun s => x s <<< b
  let c := flag w (fun s => (one s).ule (j s))
  have h₀ : Net 6 1 [j] [j,one] :=
    .layer (by simp) (by simp) (.cons (.copy (by simp)) (.cons (.const 1) .nil))
  have h₁ : Net 6 (w+3) [j,one] [j,one,x,c] :=
    (Net.minus (width_pos b) j one).widen (by decide)
  have h₂ : Net 6 1 [j,one,x,c] [n,j] :=
    .layer (by simp) (by simp) (.cons (Emit.left (x := x) (by simp) b) (.copy (by simp)))
  exact (((h₀.seq h₁).seq h₂).seq
    (Net.quotient (width_pos b) n j (clock_pos b))).more (by
      dsimp [w,roundDepth]; nlinarith)

theorem Net.square (b i : ℕ) :
    Net 6 (roundDepth b) [power b i] [power b (i+1)] := by
  let x := power b i
  let a : Word (ClockIn b) (width b) := fun s => x s * x s
  have h₀ : Net 6 1 [x] [x,x] := .layer (by simp) (by simp) (.copy (by simp))
  have h₁ := Net.times (width_pos b) x x
  have h₂ : Net 6 1 [a] [fun s => a s >>> b] :=
    .layer (by simp) (by simp) (.cons (Emit.right (x := a) (by simp) b) .nil)
  exact ((h₀.seq h₁).seq h₂).more (by unfold roundDepth; nlinarith)

theorem Net.powers (b i : ℕ) :
    Net 6 ((i+1)*roundDepth b) [clock b] [power b i] := by
  induction i with
  | zero =>
    rw [zero_add,one_mul,power]
    exact Net.initial b
  | succ i ih =>
    rw [Nat.succ_mul (i+1)]
    exact ih.seq (Net.square b i)

end PathPrinting.Bits
