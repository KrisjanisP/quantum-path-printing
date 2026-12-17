module

public import PathPrinting.BatchChoice

@[expose] public section
namespace PathPrinting.Electrical.Board

variable {E : Type*} (ω : ℕ → Option E) (n : ℕ)

/-- Positions, not edges: two occurrences of the same edge must
survive as distinct entries. No equality test on E is needed. -/
def indices : List ℕ := (List.range n).filter fun i => (ω i).isSome

theorem indices_mem (i : ℕ) : i ∈ indices ω n ↔ i ∈ live ω n := by
  simp [indices,live,mem_occurrences,Option.isSome_iff_exists]

theorem indices_nodup : (indices ω n).Nodup :=
  List.nodup_range.filter _

theorem indices_set : (indices ω n).toFinset = live ω n := by
  ext i
  rw [List.mem_toFinset,indices_mem]

theorem indices_length : (indices ω n).length = (live ω n).card :=
  (List.toFinset_card_of_nodup (indices_nodup ω n)).symm.trans
    (congrArg Finset.card (indices_set ω n))

theorem indices_bound : (indices ω n).length ≤ n :=
  (List.length_filter_le _ _).trans (List.length_range.le)

end PathPrinting.Electrical.Board
