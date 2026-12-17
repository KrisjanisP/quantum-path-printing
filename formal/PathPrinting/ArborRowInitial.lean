module

public import PathPrinting.ArborRowQuotient
public import PathPrinting.ArborArithmetic

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

def initial (b : ℕ) : Schedule (width b) :=
  (((row [copy 0, lit 1]).seq (minus (width b) 0)).seq
    (row [left 2 b, copy 0])).seq (quotient (width b))

theorem initial_len (b : ℕ) : (initial b).len ≤ roundDepth b := by
  change 1 + (minus (width b) 0).len + 1 + (quotient (width b)).len ≤ roundDepth b
  rw [minus_len, quotient_len, roundDepth]
  nlinarith

theorem initial_runs {S : Type} (b : ℕ) (x : Word S (width b)) (hx : ∀ s, 0 < x s) :
    (initial b).Runs [x] [fun s => ((x s - 1) <<< b) / x s] := by
  let one : Word S (width b) := fun _ => 1
  let a : Word S (width b) := fun s => x s - 1
  let n : Word S (width b) := fun s => a s <<< b
  let c := flag (width b) (fun s => (one s).ule (x s))
  have h₀ : (row [copy 0, lit 1]).Runs [x] [x, one] :=
    row_runs (.cons (copy_writes ⟨by decide, rfl⟩) (.cons (lit_writes _ _) .nil))
  have h₁ := minus_runs (width_pos b) x one [] (by simp)
  have h₂ : (row [left 2 b, copy 0]).Runs [x, one, a, c] [n, x] :=
    row_runs (.cons (left_writes ⟨by decide, rfl⟩ _) (.cons (copy_writes ⟨by decide, rfl⟩) .nil))
  exact ((h₀.seq h₁).seq h₂).seq (quotient_runs (width_pos b) n x hx)

end PathPrinting.Bits.Schedule
