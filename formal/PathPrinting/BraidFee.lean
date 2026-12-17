module

public import PathPrinting.BraidSum

@[expose] public section
namespace PathPrinting.Hidden.Braid
open scoped BigOperators

variable {r m : ℕ}

/-- Charge for both orientations of the same matrix address. -/
def fee (hr : 0 < r) (e : ℕ) (p : Pick r m) (i : Address r) : ℕ :=
  directedFee hr e p i + directedFee hr e p i.swap

theorem fee_sum (hr : 0 < r) (e m : ℕ) (i : Address r) :
    ∑ p : Pick r m, fee hr e p i ≤ 36*(r*r*m) := by
  unfold fee
  rw [Finset.sum_add_distrib]
  calc
    _ ≤ 18*(r*r*m) + 18*(r*r*m) :=
      Nat.add_le_add (directedFee_sum hr e m i) (directedFee_sum hr e m i.swap)
    _ = 36*(r*r*m) := by omega

private theorem role_le_directedFee (hr : 0 < r) (e : ℕ) (p : Pick r m)
    (i : Address r) (t : Kind) (s : Seam) :
    (if insertion hr e p t s = i then insertionWeight r m t else 0) +
      (if removal hr e p t s = i then removalWeight r t else 0) ≤ directedFee hr e p i := by
  unfold directedFee
  exact Finset.single_le_sum (f := fun z : Kind × Seam =>
    (if insertion hr e p z.1 z.2 = i then insertionWeight r m z.1 else 0) +
    (if removal hr e p z.1 z.2 = i then removalWeight r z.1 else 0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (t,s))

theorem fee_product (hr : 0 < r) (e : ℕ) (p : Pick r m) (t : Kind) (s : Seam) :
    r*r*m ≤ fee hr e p (removal hr e p t s) *
      fee hr e (inverse p) (insertion hr e (inverse p) t s) := by
  have hrem : removalWeight r t ≤ fee hr e p (removal hr e p t s) := by
    have h := role_le_directedFee hr e p (removal hr e p t s) t s
    rw [ite_eq_left rfl] at h
    exact (Nat.le_add_left _ _).trans (h.trans (Nat.le_add_right _ _))
  have hins : insertionWeight r m t ≤ fee hr e (inverse p) (insertion hr e (inverse p) t s) := by
    have h := role_le_directedFee hr e (inverse p) (insertion hr e (inverse p) t s) t s
    rw [ite_eq_left rfl] at h
    exact (Nat.le_add_right _ _).trans (h.trans (Nat.le_add_right _ _))
  calc
    r*r*m = removalWeight r t * insertionWeight r m t := by
      by_cases ht : t = .beam <;> simp [removalWeight, insertionWeight, ht, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul hrem hins

theorem fee_swap (hr : 0 < r) (e : ℕ) (p : Pick r m) (i : Address r) :
    fee hr e p i.swap = fee hr e p i := by
  simp only [fee, Prod.swap_swap, Nat.add_comm]

end PathPrinting.Hidden.Braid
