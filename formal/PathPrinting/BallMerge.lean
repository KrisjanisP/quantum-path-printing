module

public import PathPrinting.BallCrossing
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace PathPrinting.Balls

variable {V : Type*} [LinearOrder V]

abbrev Cell (V : Type*) := ℕ × (List V ⊕ V)
abbrev Grid (V : Type*) := List ((V × V) × Cell V)

def getCell : Grid V → V → V → Cell V
  | [], _, _ => (0, .inl [])
  | ((a, b), c) :: rest, x, y =>
      if a = x ∧ b = y then c else getCell rest x y

def tabulate (X Y : Finset V) (f : V → V → Cell V) : Grid V :=
  (X.sort (· ≤ ·)).flatMap fun x =>
    (Y.sort (· ≤ ·)).map fun y => ((x, y), f x y)

private theorem getCell_rows (xs ys : List V) (f : V → V → Cell V)
    {x y : V} (hx : x ∈ xs) (hy : y ∈ ys) :
    getCell (xs.flatMap fun a => ys.map fun b => ((a, b), f a b)) x y = f x y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases h : a = x
    · subst a
      have row (ys : List V) (tail : Grid V) (hy : y ∈ ys) :
          getCell ((ys.map fun b => ((x, b), f x b)) ++ tail) x y = f x y := by
        induction ys with
        | nil => simp at hy
        | cons b ys ihy =>
          simp only [List.mem_cons] at hy
          by_cases h : b = y
          · subst b
            simp [getCell]
          · have hy' : y ∈ ys := hy.resolve_left (Ne.symm h)
            simpa [getCell, h] using ihy hy'
      exact row ys _ hy
    · simp only [List.flatMap_cons]
      have skip (ys : List V) (tail : Grid V) :
          getCell ((ys.map fun b => ((a, b), f a b)) ++ tail) x y =
            getCell tail x y := by
        induction ys with
        | nil => rfl
        | cons b ys ih => simp [getCell, h, ih]
      rw [skip]
      exact ih (by simpa [h, Ne.symm h] using hx)

theorem getCell_tabulate {X Y : Finset V} (f : V → V → Cell V) {x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) :
    getCell (tabulate X Y f) x y = f x y := by
  exact getCell_rows _ _ f (by simpa using hx) (by simpa using hy)

theorem tabulate_size (X Y : Finset V) (f : V → V → Cell V) :
    (tabulate X Y f).length = X.card * Y.card := by
  have h (xs ys : List V) :
      (xs.flatMap fun x => ys.map fun y => ((x, y), f x y)).length =
        xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp [tabulate, h]

omit [LinearOrder V] in
theorem minimizers_nonempty (Z : Finset V) (hz : Z.Nonempty) (cost : V → ℕ) :
    (Z.filter fun z => cost z = Z.inf' hz cost).Nonempty := by
  obtain ⟨z, hz', he⟩ := Finset.exists_mem_eq_inf' hz cost
  exact ⟨z, Finset.mem_filter.mpr ⟨hz', he.symm⟩⟩

def best (Z : Finset V) (hz : Z.Nonempty) (cost : V → ℕ) : V :=
  (Z.filter fun z => cost z = Z.inf' hz cost).min' (minimizers_nonempty Z hz cost)

theorem best_spec (Z : Finset V) (hz : Z.Nonempty) (cost : V → ℕ) :
    best Z hz cost ∈ Z ∧ cost (best Z hz cost) = Z.inf' hz cost := by
  exact Finset.mem_filter.mp (Finset.min'_mem _ _)

end PathPrinting.Balls
