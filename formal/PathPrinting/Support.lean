module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace PathPrinting.Forest

theorem gather {I X : Type*} (s : Finset I) (m : ℕ) (Allowed : X → Prop)
    (R : I → Finset X → Prop)
    (h : ∀ i ∈ s, ∃ t : Finset X, t.card ≤ m ∧ (∀ x ∈ t, Allowed x) ∧ R i t) :
    ∃ u : Finset X, u.card ≤ s.card * m ∧ (∀ x ∈ u, Allowed x) ∧
      ∀ i ∈ s, ∃ t ⊆ u, R i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, htm, htallow, htR⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨u, hum, huallow, huR⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨t ∪ u, ?_, ?_, ?_⟩
    · calc
        (t ∪ u).card ≤ t.card + u.card := Finset.card_union_le _ _
        _ ≤ m + s.card * m := Nat.add_le_add htm hum
        _ = (insert i s).card * m := by simp [hi, Nat.add_mul, Nat.add_comm]
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact htallow x hx
      · exact huallow x hx
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨t, Finset.subset_union_left, htR⟩
      · obtain ⟨v, hv, hR⟩ := huR j hj
        exact ⟨v, hv.trans Finset.subset_union_right, hR⟩

end PathPrinting.Forest
