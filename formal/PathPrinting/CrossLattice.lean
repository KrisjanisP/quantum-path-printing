module

public import PathPrinting.Pinned
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

noncomputable section
namespace PathPrinting.Blocks

open SimpleGraph PathEnergy Locality
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V} {f h : V → ℝ}

/-- Sorting the two potentials pointwise does not increase their total energy. -/
theorem energy_lattice (G : SimpleGraph V) (f g : V → ℝ) :
    energy G (fun a => min (f a) (g a)) + energy G (fun a => max (f a) (g a)) ≤
      energy G f + energy G g := by
  classical
  unfold energy
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with | _ a b =>
    simp only [dropSq_mk]
    rcases le_total (f a) (g a) with ha | ha <;>
      rcases le_total (f b) (g b) with hb | hb
    · simp [min_eq_left ha, min_eq_left hb, max_eq_right ha, max_eq_right hb]
    · rw [min_eq_left ha, min_eq_right hb, max_eq_right ha, max_eq_left hb]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    · rw [min_eq_right ha, min_eq_left hb, max_eq_left ha, max_eq_right hb]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    · simp [min_eq_right ha, min_eq_right hb, max_eq_left ha, max_eq_left hb, add_comm]

/-- The upper envelope costs no more than the comparison potential off the edges at `z`. -/
theorem truncate_at (hf : PinnedMin G {x,y} f) (fx : f x = 1) (fy : f y = 0)
    (fz : 0 ≤ f z) (hx : h x = 1) (hn : ∀ a, 0 ≤ h a) :
    energy (G.deleteEdges {e | z ∈ e}) (fun a => max (f a) (f z + h a)) ≤
      energy (G.deleteEdges {e | z ∈ e}) h := by
  classical
  let D := G.deleteEdges {e | z ∈ e}
  let : DecidableRel D.Adj := fun a b => Classical.propDecidable (D.Adj a b)
  let k : V → ℝ := fun a => f z + h a
  let u : V → ℝ := fun a => min (f a) (k a)
  have hk (a : V) : f z ≤ k a := le_add_of_nonneg_right (hn a)
  have huz : u z = f z := min_eq_left (hk z)
  have hpins : ∀ a ∈ ({x,y} : Set V), u a = f a := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha <;> subst a
    · exact min_eq_left (by dsimp [k]; rw [fx, hx]; linarith)
    · exact min_eq_left (by rw [fy]; exact fz.trans (hk y))
  have hmin := hf u hpins
  let I := G.edgeFinset \ D.edgeFinset
  have hsub : D.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono (G.deleteEdges_le _)
  have hsplit (p : V → ℝ) : energy G p = (∑ e ∈ I, dropSq p e) + energy D p := by
    unfold energy
    exact (Finset.sum_sdiff (f := dropSq p) hsub).symm
  have hincident : (∑ e ∈ I, dropSq u e) ≤ ∑ e ∈ I, dropSq f e := by
    apply Finset.sum_le_sum
    intro e he
    have hez : z ∈ e := by
      by_contra hnz
      have hem := Finset.mem_sdiff.mp he
      apply hem.2
      exact mem_edgeFinset.mpr (by
        rw [edgeSet_deleteEdges]
        exact ⟨mem_edgeFinset.mp hem.1, hnz⟩)
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hez
    simp only [dropSq_mk, huz]
    by_cases ha : f a ≤ k a
    · rw [show u a = f a from min_eq_left ha]
    · have hlow : f z ≤ u a := le_min ((hk a).trans (le_of_not_ge ha)) (hk a)
      have hhigh : u a ≤ f a := min_le_left _ _
      rw [sub_sq_comm (f z) (u a), sub_sq_comm (f z) (f a)]
      exact (sq_le_sq₀ (sub_nonneg.mpr hlow) (sub_nonneg.mpr (hlow.trans hhigh))).mpr
        (sub_le_sub_right hhigh _)
  rw [hsplit f, hsplit u] at hmin
  have hsurvive : energy D f ≤ energy D u := by linarith
  have hshift : energy D k = energy D h := by
    unfold energy
    apply Finset.sum_congr rfl
    intro e _
    induction e using Sym2.ind with | _ a b =>
      simp only [dropSq_mk, k]
      ring
  have hlat : energy D u + energy D (fun a => max (f a) (k a)) ≤
      energy D f + energy D k := energy_lattice D f k
  change energy D (fun a => max (f a) (k a)) ≤ energy D h
  linarith

end PathPrinting.Blocks
