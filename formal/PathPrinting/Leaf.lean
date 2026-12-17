module

public import PathPrinting.Cuts

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

private theorem piece_cuts_reachable {σ : Q.Seeds} {i : ℕ}
    {D : Finset (Fin Q.L)} {S : Set (Sym2 V)} {x y : V} {p : G.Walk x y}
    (hp : Q.Piece σ i D S p) :
    Q.cuts σ i D ⊆ S ∧ (G.deleteEdges S).Reachable x y := by
  cases hp with
  | root hs => exact ⟨Set.Subset.rfl, hs⟩
  | child prev hi sub inside => exact ⟨Set.subset_union_right, inside⟩

theorem leaf {σ : Q.Seeds} (hs : Q.Safe σ) {i : ℕ}
    {D : Finset (Fin Q.L)} {S : Set (Sym2 V)} {x y : V} {p : G.Walk x y}
    (hp : Q.Piece σ i D S p) (hi : Q.h i = 1) :
    G.deleteEdges S = ⊥ ∧ x = y := by
  classical
  obtain ⟨hsub, hreach⟩ := Q.piece_cuts_reachable hp
  have hD : D.card < Q.L := by have := (hs p hp).1; omega
  have hcard : D.card < (Finset.univ : Finset (Fin Q.L)).card := by simpa using hD
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hS : S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro e
    apply hsub
    refine ⟨j, hj, ?_⟩
    simp [hit, bucket, hi, threshold_one]
  subst S
  rw [deleteEdges_univ] at hreach ⊢
  exact ⟨rfl, reachable_bot.mp hreach⟩

end PathPrinting.Forest.CutPlan
