module

public import PathPrinting.Entries

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Finset
variable {V I : Type} {G : SimpleGraph V} (Q : CutPlan G)

def allCuts (σ : Q.Seeds) (i : ℕ) := G.deleteEdges (Q.cuts σ i ∅)

theorem all_le (hQ : Q.Valid) (hdec : ∀ i < Q.m, Q.h (i+1) ≤ Q.h i)
    (σ : Q.Seeds) (x : V) (i : ℕ) (hi : i ≤ Q.m) :
    Q.allCuts σ i ≤ Q.graph σ x i := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    have hsub : Q.cuts σ i ∅ ⊆ Q.cuts σ (i+1) ∅ := by
      intro e he
      obtain ⟨j, hj, hh⟩ := he
      refine ⟨j, hj, ?_⟩
      simp only [hit, bucket, threshold, mem_filter, mem_univ, true_and] at hh ⊢
      exact lt_of_lt_of_le hh (Nat.div_le_div_left (hdec i (by omega)) (Q.h_pos hQ _ (by omega)))
    intro a b hab
    have hab' : (Q.allCuts σ i).Adj a b := by
      simp only [allCuts, deleteEdges_adj] at hab ⊢
      exact ⟨hab.1, fun h => hab.2 (hsub h)⟩
    have hold := ih (by omega) hab'
    simp only [allCuts, deleteEdges_adj] at hab
    simp only [graph, state, update, deleteEdges_adj, Set.mem_union] at hold ⊢
    refine ⟨hold.1, fun h => ?_⟩
    rcases h with h | h
    · exact hold.2 h
    · exact hab.2 ⟨h.choose, by simp, h.choose_spec.2⟩

theorem entries_le [Fintype V] [Fintype I] (hQ : Q.Valid)
    (hdec : ∀ i < Q.m, Q.h (i+1) ≤ Q.h i) (σ : Q.Seeds)
    (E : Q.Entries σ I) (i : Fin (Q.m+1)) :
    (univ.filter fun k => E.level k = i).card ≤ (zones (Q.allCuts σ i) Q.route).card := by
  classical
  apply card_le_card_of_injOn (fun k => zone (Q.allCuts σ i) (E.pin k))
  · intro k hk
    exact mem_image.mpr ⟨E.pin k, by simpa using E.route k, rfl⟩
  · intro k hk l hl he
    have hk' := (mem_filter.mp hk).2
    have hl' := (mem_filter.mp hl).2
    change zone (Q.allCuts σ i) (E.pin k) = zone (Q.allCuts σ i) (E.pin l) at he
    apply E.unique k l (hk'.trans hl'.symm)
    have hr : (Q.allCuts σ i).Reachable (E.pin k) (E.pin l) := by
      apply (mem_zone _ _ _).mp
      rw [he]
      exact (mem_zone _ _ _).mpr Reachable.rfl
    rw [hk']
    exact hr.mono (Q.all_le hQ hdec σ (E.pin k) i (by have := i.isLt; omega))

end PathPrinting.Forest.CutPlan
