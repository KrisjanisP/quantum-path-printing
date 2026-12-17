module

public import PathPrinting.ArborRowInitial
public import PathPrinting.ArborRowFinish
public import PathPrinting.ArborRowTimes

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

def square (b : ℕ) : Schedule (width b) :=
  ((row [copy 0, copy 0]).seq (times (width b))).seq (row [right 0 b])

theorem square_len (b : ℕ) : (square b).len ≤ roundDepth b := by
  change 1 + (times (width b)).len + 1 ≤ roundDepth b
  rw [times_len, roundDepth]
  nlinarith

theorem square_runs {S : Type} (b : ℕ) (x : Word S (width b)) :
    (square b).Runs [x] [fun s => (x s * x s) >>> b] := by
  let a : Word S (width b) := fun s => x s * x s
  have h₀ : (row [copy 0, copy 0]).Runs [x] [x, x] :=
    row_runs (.cons (copy_writes ⟨by decide, rfl⟩) (.cons (copy_writes ⟨by decide, rfl⟩) .nil))
  have h₂ : (row [right 0 b]).Runs [a] [fun s => a s >>> b] :=
    row_runs (.cons (right_writes ⟨by decide, rfl⟩ _) .nil)
  exact (h₀.seq (times_runs (width_pos b) x x)).seq h₂

end PathPrinting.Bits.Schedule
