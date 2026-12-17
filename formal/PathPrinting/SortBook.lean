module

public import PathPrinting.SortFinish
public import PathPrinting.SortTake

@[expose] public section
namespace PathPrinting.Electrical.Board
open Balls.Table
variable {E : Type}

/-- Sorted occurrence indices, with vacancies for null draws, and the
exact comparison count. No accuracy or distinctness premise. -/
abbrev OrderBook (n : ℕ) := (Fin n → Option (Fin (n+1))) × Fin (n*n+1)

def orderBook (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) : OrderBook n :=
  let r := Slide.clocked ω n cmp
  (r.1.get,r.2.1)

theorem orderBook_count (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    (orderBook ω n cmp).2.val = (sort cmp (indices ω n)).2 :=
  (Slide.clocked_spec ω n cmp).2.1

/-- This is equality on every slot including the trailing vacancies.
The implementation never constructs the reference list. -/
theorem orderBook_eq (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    orderBook ω n cmp =
      (packList n (capNat n) (sort cmp (indices ω n)).1,capNat (n*n) (sort cmp (indices ω n)).2) := by
  apply Prod.ext
  · funext i
    exact (Slide.clocked_spec ω n cmp).1 i.val i.isLt
  · apply Fin.ext
    change (orderBook ω n cmp).2.val = min _ _
    rw [← orderBook_count,Nat.min_eq_left (Nat.le_of_lt_succ (Fin.isLt _))]

end PathPrinting.Electrical.Board
