module

public import PathPrinting.ArborRowCarry

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

variable {S : Type} {w : ℕ}

def minus (w k : ℕ) : Schedule w :=
  (row (copy 0 :: inv 1 :: keep 2 k)).seq
    ((carry w true k).seq (row (copy 0 :: inv 1 :: copy 2 :: copy 3 :: keep 4 k)))

theorem minus_len (w k : ℕ) : (minus w k).len = w + 3 := by
  change 1 + (1 + w * 1 + 1) = w + 3
  omega

theorem minus_runs (hw : 0 < w) (x y : Word S w) (R : Bank S w) (hr : R.length ≤ 2) :
    (minus w R.length).Runs (x :: y :: R)
      (x :: y :: (fun s => x s - y s) :: flag w (fun s => (y s).ule (x s)) :: R) := by
  let ny : Word S w := fun s => ~~~(y s)
  let a : Word S w := fun s => x s - y s
  let b := flag w (fun s => (y s).ule (x s))
  have hk₂ : Places (x :: y :: R) (keep 2 R.length) R :=
    keep_places [x, y] R (by simp; omega)
  have h₀ : (row (copy 0 :: inv 1 :: keep 2 R.length)).Runs
      (x :: y :: R) (x :: ny :: R) :=
    row_runs (.cons (copy_writes ⟨by decide, rfl⟩) (.cons (inv_writes ⟨by decide, rfl⟩) hk₂))
  have h₁ := carry_runs hw x ny true R hr
  have he : truncSum x ny true w = a := by
    funext s
    simp [truncSum, ny, a, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
      BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1), BitVec.add_assoc]
  have hf : flag w (fun s => BitVec.carry w (x s) (ny s) true) = b := by
    simp [ny, b, BitVec.ule_eq_carry]
  rw [he, hf] at h₁
  have hk₄ : Places (x :: ny :: a :: b :: R) (keep 4 R.length) R :=
    keep_places [x, ny, a, b] R (by simp; omega)
  have hy : From (x :: ny :: a :: b :: R) 1 ny := ⟨by decide, rfl⟩
  have hi : Writes (inv 1) (x :: ny :: a :: b :: R) y := by
    simpa [ny] using inv_writes hy
  have h₂ : (row (copy 0 :: inv 1 :: copy 2 :: copy 3 :: keep 4 R.length)).Runs
      (x :: ny :: a :: b :: R) (x :: y :: a :: b :: R) :=
    row_runs (.cons (copy_writes ⟨by decide, rfl⟩) (.cons hi
      (.cons (copy_writes ⟨by decide, rfl⟩) (.cons (copy_writes ⟨by decide, rfl⟩) hk₄))))
  exact h₀.seq (h₁.seq h₂)

end PathPrinting.Bits.Schedule
