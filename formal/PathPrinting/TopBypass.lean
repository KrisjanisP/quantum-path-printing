module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PathPrinting.Electrical

variable {ι : Type*}

/-- The retained trial indices have the requested size and dominate all omitted trials. -/
def Top (s t : Finset ι) (score : ι → ℝ) (k : ℕ) : Prop :=
  t ⊆ s ∧ t.card = k ∧ ∀ i ∈ t, ∀ j ∈ s, j ∉ t → score j ≤ score i

theorem exists_top (s : Finset ι) (score : ι → ℝ) (k : ℕ)
    (hk : k ≤ s.card) : ∃ t, Top s t score k := by
  classical
  induction k generalizing s with
  | zero =>
      exact ⟨∅, by simp [Top]⟩
  | succ k ih =>
      have hs : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image s score hs
      have hcard : k ≤ (s.erase x).card := by
        have := Finset.card_erase_add_one hx
        omega
      obtain ⟨t, hsub, htcard, htop⟩ := ih (s.erase x) hcard
      have hxt : x ∉ t := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      refine ⟨insert x t, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hx (Finset.Subset.trans hsub (Finset.erase_subset _ _))
      · simp [Finset.card_insert_of_notMem hxt, htcard]
      · intro i hi j hj hjnot
        have hjx : j ≠ x := by
          intro h
          subst j
          exact hjnot (Finset.mem_insert_self _ _)
        have hjt : j ∉ t := fun h => hjnot (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hxmax j hj
        · exact htop i hi j (Finset.mem_erase.mpr ⟨hjx, hj⟩) hjt

/-- A lower bound on k marked occurrences passes to every top-k minimum. -/
theorem top_minimum (s t M : Finset ι) (score : ι → ℝ) (k : ℕ) (S : ℝ)
    (htop : Top s t score k) (hk : 0 < k)
    (hMs : M ⊆ s) (hMcard : k ≤ M.card)
    (hone : ∀ i ∈ s, 1 ≤ score i)
    (hmark : ∀ i ∈ M, S / 3 ≤ score i) :
    ∃ m ∈ t, (∀ i ∈ t, score m ≤ score i) ∧ max 1 S ≤ 4 * score m := by
  classical
  have htne : t.Nonempty := Finset.card_pos.mp (by rw [htop.2.1]; exact hk)
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image t score htne
  have hthreshold : S / 3 ≤ score m := by
    by_cases hMt : M ⊆ t
    · have hEq : M = t := Finset.eq_of_subset_of_card_le hMt (by rw [htop.2.1]; exact hMcard)
      exact hmark m (hEq ▸ hm)
    · obtain ⟨j, hjM, hjt⟩ := Finset.not_subset.mp hMt
      exact le_trans (hmark j hjM) (htop.2.2 m hm j (hMs hjM) hjt)
  have hmone := hone m (htop.1 hm)
  refine ⟨m, hm, hmin, max_le ?_ ?_⟩
  · linarith
  · linarith

/-- Four times an attained retained minimum is a valid bypass scale. -/
theorem chosen_B (s t M : Finset ι) (score capped : ι → ℝ)
    (witness : ι → Prop) (k : ℕ) (S : ℝ)
    (htop : Top s t score k) (hk : 0 < k)
    (hMs : M ⊆ s) (hMcard : k ≤ M.card)
    (hone : ∀ i ∈ s, 1 ≤ score i)
    (hmark : ∀ i ∈ M, S / 3 ≤ score i)
    (hwitness : ∀ i ∈ s, witness i → score i ≤ 2 * capped i) :
    ∃ m ∈ t, (∀ i ∈ t, score m ≤ score i) ∧
      max 1 S ≤ 4 * score m ∧
      ∀ i ∈ t, witness i → 4 * score m / 8 ≤ capped i := by
  obtain ⟨m,hm,hmin,hb⟩ := top_minimum s t M score k S htop hk hMs hMcard hone hmark
  refine ⟨m,hm,hmin,hb,?_⟩
  intro i hi hwi
  linarith [hmin i hi,hwitness i (htop.1 hi) hwi]

end PathPrinting.Electrical
