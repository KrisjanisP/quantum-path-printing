module

public import PathPrinting.LocalFourier
public import PathPrinting.SlotWiring

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Comparison

variable {p q : ℕ}

def weight : Loc p q → ℝ
  | .inl _ => flat p
  | .inr _ => flat (p+q)

def sweep (x : Loc p q → ℝ) : Loc p q → ℝ
  | .inl i => serialH p (fun j => x (.inl j)) i
  | .inr i => serialH (p+q) (fun j => x (.inr j)) i

/-- In the zero-index subspace the matrix is minus the branch swap.
The branch test and phase leave every nonzero index alone. -/
def flipZeros (x : Loc p q → ℝ) : Loc p q → ℝ
  | .inl i => if i = 0 then -x (.inr 0) else x (.inl i)
  | .inr i => if i = 0 then -x (.inl 0) else x (.inr i)

def mirror (x : Loc p q → ℝ) := sweep (flipZeros (sweep x))

theorem flipZeros_left (x : Loc p q → ℝ) :
    (fun j => flipZeros x (.inl j)) =
      lower p (fun j => x (.inl j)) (x (.inl 0) + x (.inr 0)) := by
  funext j
  by_cases hj : j = 0 <;> simp [flipZeros,lower,hj]

theorem flipZeros_right (x : Loc p q → ℝ) :
    (fun j => flipZeros x (.inr j)) =
      lower (p+q) (fun j => x (.inr j)) (x (.inl 0) + x (.inr 0)) := by
  funext j
  by_cases hj : j = 0 <;> simp [flipZeros,lower,hj]

theorem mirror_eq (x : Loc p q → ℝ) (i : Loc p q) :
    mirror x i = x i - weight i * ∑ j, weight j * x j := by
  have ho : sweep x (.inl 0) + sweep x (.inr 0) = ∑ j, weight j * x j := by
    rw [Fintype.sum_sum_type]
    simp only [sweep,weight,serialH_origin]
  cases i with
  | inl i =>
    change serialH p (fun j => flipZeros (sweep x) (.inl j)) i = _
    rw [flipZeros_left,ho]
    exact serialH_lower p (fun j => x (.inl j)) _ i
  | inr i =>
    change serialH (p+q) (fun j => flipZeros (sweep x) (.inr j)) i = _
    rw [flipZeros_right,ho]
    exact serialH_lower (p+q) (fun j => x (.inr j)) _ i

end PathPrinting.Physical
