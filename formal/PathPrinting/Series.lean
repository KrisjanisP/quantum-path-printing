module

public import PathPrinting.Witness
public import PathPrinting.Meetings

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

attribute [local instance] Classical.propDecidable

/-- The cut voltage has zero energy once its bridge is deleted. -/
private lemma bridge_cut_energy {x y : V} (f : V → ℝ)
    (hf : ∀ ⦃u v⦄, G.Adj u v → s(u,v) ≠ s(x,y) → f u = f v) :
    PathEnergy.energy (G.deleteEdges {s(x,y)}) f = 0 := by
  classical
  unfold PathEnergy.energy
  apply Finset.sum_eq_zero
  intro e he
  have he' : e ∈ (G.deleteEdges {s(x,y)}).edgeSet := by simpa using he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (G.deleteEdges {s(x,y)}).Adj u v := by simpa using he'
    have hh := SimpleGraph.deleteEdges_adj.mp hadj
    have hne : s(u,v) ≠ s(x,y) := by simpa using hh.2
    simp [hf hh.1 hne]

/-- A scaled voltage can be glued across a bridge at an additive energy cost of one. -/
private lemma bridge_glue_energy {x y : V} (H : SimpleGraph V) (hHG : H ≤ G)
    (f u : V → ℝ) (L : ℝ) (hx : f x = 1) (hy : f y = 0)
    (hflat : ∀ ⦃a b⦄, G.Adj a b → s(a,b) ≠ s(x,y) → f a = f b) :
    let g : V → ℝ := fun v => L * u v + (1 - L * (u x - u y)) * f v
    PathEnergy.energy H g ≤ L^2 * PathEnergy.energy H u + 1 := by
  classical
  dsimp only
  let g : V → ℝ := fun v => L * u v + (1 - L * (u x - u y)) * f v
  have hxy : g x - g y = 1 := by simp [g, hx, hy]; ring
  have hp (e : Sym2 V) (he : e ∈ H.edgeFinset) :
      PathEnergy.dropSq g e ≤ L^2 * PathEnergy.dropSq u e +
        if e = s(x,y) then 1 else 0 := by
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : H.Adj a b := by simpa using he
      by_cases hs : s(a,b) = s(x,y)
      · have heq : PathEnergy.dropSq g s(a,b) = 1 := by
          rw [hs, PathEnergy.dropSq_mk, hxy]
          norm_num
        rw [heq, ite_eq_left hs]
        have := mul_nonneg (sq_nonneg L) (PathEnergy.dropSq_nonneg u s(a,b))
        linarith
      · have hf := hflat (hHG hadj) hs
        simp only [ite_eq_right hs, add_zero, PathEnergy.dropSq_mk, g, hf]
        ring_nf
        exact le_rfl
  have hind : (∑ e ∈ H.edgeFinset, if e = s(x,y) then (1 : ℝ) else 0) ≤ 1 := by
    by_cases he : s(x,y) ∈ H.edgeFinset <;> simp [he]
  have henergy (t : V → ℝ) : PathEnergy.energy H t =
      ∑ e ∈ H.edgeFinset, PathEnergy.dropSq t e := by
    unfold PathEnergy.energy
    congr 1
    ext e
    simp
  change PathEnergy.energy H g ≤ L^2 * PathEnergy.energy H u + 1
  rw [henergy g, henergy u]
  calc
    _ ≤ ∑ e ∈ H.edgeFinset, (L^2 * PathEnergy.dropSq u e + if e = s(x,y) then 1 else 0) :=
      Finset.sum_le_sum hp
    _ = L^2 * ∑ e ∈ H.edgeFinset, PathEnergy.dropSq u e +
        ∑ e ∈ H.edgeFinset, if e = s(x,y) then (1 : ℝ) else 0 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

private lemma energy_div (H : SimpleGraph V) (u : V → ℝ) (c : ℝ) :
    PathEnergy.energy H (fun v => u v / c) = PathEnergy.energy H u / c^2 := by
  classical
  unfold PathEnergy.energy
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.ind with
  | _ a b =>
    simp only [PathEnergy.dropSq_mk]
    rw [← sub_div, div_pow]

/-- Prefixing a bridge preserves every old mark and adds the bridge itself. -/
theorem bridge_marks {x y z : V} (h : G.Adj x y) (cut : BridgeCut G x y)
    (w : G.Walk y z) (havoid : s(x,y) ∉ w.edges) :
    (costlyEdges w).card + 1 ≤ (costlyEdges (Walk.cons h w)).card := by
  classical
  obtain ⟨f, hfx, hfy, hflat⟩ := cut
  have hfz : f z = 0 := by
    have heq : f y = f z := by
      apply flat_walk w f
      intro a b hab
      apply hflat (w.adj_of_mem_edges hab)
      intro he
      exact havoid (he ▸ hab)
    linarith
  let e : G.edgeSet := ⟨s(x,y), h⟩
  have hew : e ∉ costlyEdges w := by
    intro he
    exact havoid ((Finset.mem_filter.mp he).2.1)
  have hemark : e ∈ costlyEdges (Walk.cons h w) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [e]
    · refine ⟨f, ?_, ?_⟩
      · simp [hfx, hfz]
      · have hz := bridge_cut_energy (G := G) f hflat
        simp [e, hz]
  have hsubset : costlyEdges w ⊆ costlyEdges (Walk.cons h w) := by
    intro k hk
    obtain ⟨hkw, u, hu, henergy⟩ := (Finset.mem_filter.mp hk).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [hkw]
    · let H := G.deleteEdges {k.val}
      let L : ℝ := w.length
      let g : V → ℝ := fun v => L * u v + (1 - L * (u x - u y)) * f v
      have hL : 0 ≤ L := Nat.cast_nonneg _
      have hc : 0 < L + 1 := by linarith
      have hgz : g x - g z = L + 1 := by
        dsimp [g]
        rw [hfx, hfz]
        nlinarith [hu]
      have hg := bridge_glue_energy H (G.deleteEdges_le {k.val}) f u L hfx hfy hflat
      have hm := mul_le_mul_of_nonneg_left henergy hL
      have hbound : PathEnergy.energy H g ≤ L + 1 := by
        dsimp only at hg
        nlinarith
      refine ⟨fun v => g v / (L + 1), ?_, ?_⟩
      · rw [← sub_div, hgz]
        exact div_self (ne_of_gt hc)
      · simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        change (L + 1) * PathEnergy.energy H (fun v => g v / (L + 1)) ≤ 1
        rw [energy_div]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (sq_pos_of_pos hc)).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hbound) hc.le]
  have hcard := Finset.card_le_card (Finset.insert_subset hemark hsubset)
  rw [Finset.card_insert_of_notMem hew] at hcard
  omega

end PathPrinting.GraphFlow
