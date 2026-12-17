module

public import PathPrinting.BraidKey

@[expose] public section
namespace PathPrinting.Hidden.Braid
open scoped BigOperators

variable {r m : ℕ}

def insertionWeight (r m : ℕ) (t : Kind) : ℕ :=
  if t = .beam then r*r*m else r*m

def removalWeight (r : ℕ) (t : Kind) : ℕ :=
  if t = .beam then 1 else r

/-- Sum the charges at an ordered address over all nine seam roles. -/
def directedFee (hr : 0 < r) (e : ℕ) (p : Pick r m) (i : Address r) : ℕ :=
  ∑ z : Kind × Seam,
    ((if insertion hr e p z.1 z.2 = i then insertionWeight r m z.1 else 0) +
    (if removal hr e p z.1 z.2 = i then removalWeight r z.1 else 0))

/-- With the address fixed, the omitted choices suffice to distinguish the picks. -/
private theorem sum_incidence_le {P A O : Type} [Fintype P] [DecidableEq A] [Fintype O]
    (addr : P → A) (key : P → O) (h : Function.Injective (fun p => (addr p,key p)))
    (i : A) (w : ℕ) :
    (∑ p : P, if addr p = i then w else 0) ≤ Fintype.card O * w := by
  have hc : (Finset.univ.filter (fun p => addr p = i)).card ≤ Fintype.card O := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn key (fun _ _ => Finset.mem_univ _) ?_
    intro p hp q hq he
    exact h (Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact Nat.mul_le_mul_right w hc

private theorem sum_insertion_le (hr : 0 < r) (e m : ℕ) (i : Address r) (t : Kind) (s : Seam) :
    (∑ p : Pick r m, if insertion hr e p t s = i then insertionWeight r m t else 0) ≤ r*r*m := by
  by_cases ht : t = .beam
  · subst t
    have h : Function.Injective (fun p : Pick r m => (insertion hr e p .beam s, ())) :=
      fun _ _ he => insertion_beam hr e s (congrArg Prod.fst he)
    simpa [insertionWeight] using sum_incidence_le _ _ h i (insertionWeight r m .beam)
  · obtain ⟨f,h⟩ := insertion_arm (m := m) hr e t s ht
    simpa [insertionWeight, ht, Nat.mul_assoc] using
      sum_incidence_le _ f h i (insertionWeight r m t)

private theorem sum_removal_le (hr : 0 < r) (e m : ℕ) (i : Address r) (t : Kind) (s : Seam) :
    (∑ p : Pick r m, if removal hr e p t s = i then removalWeight r t else 0) ≤ r*r*m := by
  by_cases ht : t = .beam
  · subst t
    obtain ⟨f,h⟩ := removal_beam (m := m) hr e s
    simpa [removalWeight, Fintype.card_prod] using sum_incidence_le _ f h i (removalWeight r .beam)
  · obtain ⟨f,h⟩ := removal_arm (m := m) hr e t s ht
    simpa [removalWeight, ht, Fintype.card_prod, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      sum_incidence_le _ f h i (removalWeight r t)

theorem directedFee_sum (hr : 0 < r) (e m : ℕ) (i : Address r) :
    ∑ p : Pick r m, directedFee hr e p i ≤ 18*(r*r*m) := by
  unfold directedFee
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _z : Kind × Seam, (r*r*m + r*r*m) := by
      apply Finset.sum_le_sum
      intro z _
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (sum_insertion_le hr e m i z.1 z.2) (sum_removal_le hr e m i z.1 z.2)
    _ = 18*(r*r*m) := by
      have h : Fintype.card (Kind × Seam) = 9 := by decide
      rw [Finset.sum_const, Finset.card_univ, h, nsmul_eq_mul]
      omega

end PathPrinting.Hidden.Braid
