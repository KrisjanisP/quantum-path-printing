module

public import PathPrinting.LongChain

@[expose] public section
namespace PathPrinting.Hidden.Segment

variable {n K r : ℕ}

abbrev Cuts (r : ℕ) := Fin r × Fin r

def lo (d : Cuts r) : ℕ := d.1.val

def hi (d : Cuts r) : ℕ := 2 * r + d.2.val

/-- Reverse the positions strictly past the left cut through the right cut. -/
def rev (d : Cuts r) (u : ℕ) : ℕ :=
  if lo d < u ∧ u ≤ hi d then lo d + hi d + 1 - u else u

theorem rev_rev (d : Cuts r) (u : ℕ) : rev d (rev d u) = u := by
  by_cases h : lo d < u ∧ u ≤ hi d
  · have h' : lo d < lo d + hi d + 1 - u ∧ lo d + hi d + 1 - u ≤ hi d := by
      omega
    simp [rev, h, h']
    omega
  · simp [rev, h]

theorem rev_zero (d : Cuts r) : rev d 0 = 0 := by
  simp [rev]

private theorem hi_lt_four (d : Cuts r) : hi d < 4 * r := by
  have h := d.2.isLt
  unfold hi
  omega

theorem rev_last (hr : 4 * r ≤ K) (d : Cuts r) : rev d K = K := by
  have h := hi_lt_four d
  unfold rev
  split <;> omega

theorem rev_limit (hr : 4 * r ≤ K) (d : Cuts r) (u : ℕ) : rev d u ≤ K ↔ u ≤ K := by
  have h := hi_lt_four d
  unfold rev
  split <;> omega

theorem gap (d : Cuts r) : lo d + 1 < hi d := by
  have h := d.1.isLt
  unfold lo hi
  omega

theorem rev_inner (d : Cuts r) : rev d (lo d + 1) = hi d := by
  have h := gap d
  unfold rev
  split <;> omega

def mirror (hk : K < n) (hr : 4 * r ≤ K) (d : Cuts r) : Equiv.Perm (Fin n) :=
  let f (u : Fin n) : Fin n := ⟨rev d u.val, by
    have hu := u.isLt
    have h := hi_lt_four d
    unfold rev
    split <;> omega⟩
  have hf : Function.Involutive f := fun u => Fin.ext (rev_rev d u.val)
  hf.toPerm f

theorem mirror_val (hk : K < n) (hr : 4 * r ≤ K) (d : Cuts r) (u : Fin n) :
    (mirror hk hr d u).val = rev d u.val :=
  rfl

/-- A new adjacency must join opposite ends of the two cuts. -/
theorem new_edge (d : Cuts r) (u v : ℕ)
    (h : rev d u + 1 = rev d v ∨ rev d v + 1 = rev d u)
    (ho : ¬ (u + 1 = v ∨ v + 1 = u)) :
    (min u v = lo d ∧ max u v = hi d) ∨ (min u v = lo d + 1 ∧ max u v = hi d + 1) := by
  unfold rev at h
  simp only [Nat.min_def, Nat.max_def]
  split_ifs at h ⊢ <;> omega

/-- Reversing the new edges back puts each at one of the original cuts. -/
theorem new_old (d : Cuts r) (u v : ℕ)
    (h : (min u v = lo d ∧ max u v = hi d) ∨
      (min u v = lo d + 1 ∧ max u v = hi d + 1)) :
    min (rev d u) (rev d v) = lo d ∨ max (rev d u) (rev d v) = hi d + 1 := by
  have hg := gap d
  simp only [Nat.min_def, Nat.max_def, rev] at h ⊢
  split_ifs at h ⊢ <;> omega

end PathPrinting.Hidden.Segment
