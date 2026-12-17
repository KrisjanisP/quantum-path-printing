module

public import PathPrinting.ArborRowQuotient
public import PathPrinting.ArborRowTimes
public import PathPrinting.ArborArithmetic

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

def finish (b : ℕ) : Schedule (width b) :=
  (((row [lit (base b), copy 0, left 0 b]).seq (add (width b) 1)).seq
    (row [copy 1, copy 0])).seq (quotient (width b))

theorem finish_len (b : ℕ) : (finish b).len ≤ roundDepth b := by
  change 1 + (add (width b) 1).len + 1 + (quotient (width b)).len ≤ roundDepth b
  rw [add_len, quotient_len, roundDepth]
  nlinarith

theorem finish_runs {S : Type} (b : ℕ) (x : Word S (width b))
    (hx : ∀ s, 0 < base b + x s) :
    (finish b).Runs [x] [fun s => (x s <<< b) / (base b + x s)] := by
  let a : Word S (width b) := fun _ => base b
  let n : Word S (width b) := fun s => x s <<< b
  let d : Word S (width b) := fun s => a s + x s
  have h₀ : (row [lit (base b), copy 0, left 0 b]).Runs [x] [a, x, n] :=
    row_runs (.cons (lit_writes _ _) (.cons (copy_writes ⟨by decide, rfl⟩)
      (.cons (left_writes ⟨by decide, rfl⟩ _) .nil)))
  have h₁ := add_runs (width_pos b) a x [n] (by simp)
  have h₂ : (row [copy 1, copy 0]).Runs [d, n] [n, d] :=
    row_runs (.cons (copy_writes ⟨by decide, rfl⟩) (.cons (copy_writes ⟨by decide, rfl⟩) .nil))
  exact ((h₀.seq h₁).seq h₂).seq (quotient_runs (width_pos b) n d hx)

end PathPrinting.Bits.Schedule
