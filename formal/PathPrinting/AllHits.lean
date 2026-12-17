module

public import PathPrinting.ChildCount

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Finset

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

def multiplicity (σ : Q.Seeds) (i : ℕ) : ℝ :=
  ∑ j, hits (Q.segment Q.route) (Q.bucket i) (σ j)

lemma multiplicity_nonneg (σ : Q.Seeds) (i : ℕ) : 0 ≤ Q.multiplicity σ i := by
  unfold multiplicity
  exact sum_nonneg fun j _ => Nat.cast_nonneg _

theorem all_hits [Fintype V] (hQ : Q.Valid) (σ : Q.Seeds) (i : ℕ) :
    ((zones (G.deleteEdges (Q.cuts σ i ∅)) Q.route).card : ℝ) ≤
      1 + Q.multiplicity σ i := by
  classical
  let B : Bits Q.r → Prop := fun x => ∃ j, hash (σ j) x ∈ Q.bucket i
  have hf : Q.route.edges.filter (outside (G.deleteEdges (Q.cuts σ i ∅))) =
      Q.route.edges.filter (Q.combinedHit σ i ∅) := by
    apply List.filter_congr
    intro e he
    have hedge := Q.route.edges_subset_edgeSet he
    simp [outside, combinedHit, edgeSet_deleteEdges, hedge]
  have hc := Q.filter_card Q.route hQ.path B (Q.combinedHit σ i ∅) (by
    intro e
    simp [combinedHit, cuts, hit, B])
  have hsub : (Q.segment Q.route).filter B ⊆
      univ.biUnion (fun j : Fin Q.L =>
        (Q.segment Q.route).filter (fun x => hash (σ j) x ∈ Q.bucket i)) := by
    intro x hx
    obtain ⟨hx, j, hj⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hx, hj⟩⟩
  have hbound : ((Q.segment Q.route).filter B).card ≤
      ∑ j : Fin Q.L, ((Q.segment Q.route).filter
        (fun x => hash (σ j) x ∈ Q.bucket i)).card :=
    (card_le_card hsub).trans (card_biUnion_le)
  rw [zones_card hQ.forest (G.deleteEdges_le _) Q.route hQ.path, hf, ← hc]
  have hreal := (show (((Q.segment Q.route).filter B).card : ℝ) ≤
      ((∑ j : Fin Q.L, ((Q.segment Q.route).filter
        (fun x => hash (σ j) x ∈ Q.bucket i)).card : ℕ) : ℝ) by exact_mod_cast hbound)
  simpa [multiplicity, hits] using add_le_add_left hreal (1 : ℝ)

end PathPrinting.Forest.CutPlan
