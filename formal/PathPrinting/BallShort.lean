module

public import PathPrinting.BallSets
public import PathPrinting.Promise

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped BigOperators

theorem short_resistance {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x y : V} {A : ℕ} (hxy : x ≠ y) (ha : 0 < A)
    (hv : (vertices G x 1).card ≤ A) :
    ResistanceGE G x y (1/(A:ℝ)) := by
  classical
  let u : V → ℝ := fun v => if v = x then 1 else 0
  let S := G.edgeFinset.filter (fun e => x ∈ e)
  have hsub : S ⊆ (vertices G x 1).image (fun v => s(x,v)) := by
    intro e he
    have heG := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have hex := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := heG
      rw [Sym2.mem_iff] at hex
      rcases hex with rfl | rfl
      · apply Finset.mem_image.mpr
        refine ⟨b, (mem_vertices G x 1 b).mpr ⟨hadj.reachable, ?_⟩, rfl⟩
        simpa using (SimpleGraph.dist_le hadj.toWalk)
      · apply Finset.mem_image.mpr
        refine ⟨a, (mem_vertices G x 1 a).mpr ⟨hadj.symm.reachable, ?_⟩, ?_⟩
        · simpa using (SimpleGraph.dist_le hadj.symm.toWalk)
        · exact Sym2.eq_swap
  have hcard : S.card ≤ A :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hv)
  have hbound : (∑ e ∈ G.edgeFinset, PathEnergy.dropSq u e) ≤ (A : ℝ) := by
    calc
      (∑ e ∈ G.edgeFinset, PathEnergy.dropSq u e) ≤
          ∑ e ∈ G.edgeFinset, (if x ∈ e then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [PathEnergy.dropSq_mk, Sym2.mem_iff]
          dsimp [u]
          by_cases hax : a = x <;> by_cases hbx : b = x <;>
            simp_all [eq_comm]
      _ = (S.card : ℝ) := by simp [S]
      _ ≤ (A : ℝ) := by exact_mod_cast hcard
  have henergy : PathEnergy.energy G u ≤ (A : ℝ) := by
    convert hbound using 1
    unfold PathEnergy.energy
    congr 1
    ext e
    simp
  refine ⟨u, ?_, ?_⟩
  · simp [u, Ne.symm hxy]
  · have hA : (0 : ℝ) < A := by exact_mod_cast ha
    exact (mul_le_mul_of_nonneg_left henergy (by positivity)).trans (by
      field_simp
      norm_num)

end PathPrinting.Balls
