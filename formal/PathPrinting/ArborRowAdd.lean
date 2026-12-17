module

public import PathPrinting.ArborRowCarry

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

variable {S : Type} {w : ℕ}

def add (w k : ℕ) : Schedule w :=
  (carry w false k).seq (row (copy 2 :: keep 4 k))

theorem add_len (w k : ℕ) : (add w k).len = w + 2 := by
  change 1 + w * 1 + 1 = w + 2
  omega

theorem add_runs (hw : 0 < w) (x y : Word S w) (R : Bank S w) (hr : R.length ≤ 2) :
    (add w R.length).Runs (x :: y :: R) ((fun s => x s + y s) :: R) := by
  let a : Word S w := fun s => x s + y s
  let b := flag w (fun s => BitVec.carry w (x s) (y s) false)
  have h := carry_runs hw x y false R hr
  have he : truncSum x y false w = a := by
    funext s
    simp [truncSum, a]
  rw [he] at h
  have hk : Places (x :: y :: a :: b :: R) (keep 4 R.length) R :=
    keep_places [x, y, a, b] R (by simp; omega)
  exact h.seq (row_runs (.cons (copy_writes ⟨by decide, rfl⟩) hk))

end PathPrinting.Bits.Schedule
