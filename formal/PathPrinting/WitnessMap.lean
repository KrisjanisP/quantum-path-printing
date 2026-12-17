module

public import PathPrinting.Witness

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open scoped BigOperators
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {μ : ℝ}

lemma resistance_symm {H : SimpleGraph V} {a b : V} {L : ℝ} :
    ResistanceGE H a b L ↔ ResistanceGE H b a L := by
  have henergy (u : V → ℝ) : PathEnergy.energy H (fun x => -u x) = PathEnergy.energy H u := by
    classical
    unfold PathEnergy.energy
    apply Finset.sum_congr rfl
    intro e _
    induction e using Sym2.ind with
    | _ v w => simp only [PathEnergy.dropSq_mk]; ring
  constructor <;> rintro ⟨u, hu, hb⟩
  · refine ⟨fun x => -u x, by linarith, ?_⟩
    simpa [henergy] using hb
  · refine ⟨fun x => -u x, by linarith, ?_⟩
    simpa [henergy] using hb

private lemma costly_reverse {a b : V} (w : G.Walk a b) :
    costlyEdges w.reverse = costlyEdges w := by
  classical
  ext e
  simp only [costlyEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Walk.edges_reverse, List.mem_reverse, Walk.length_reverse]
  exact and_congr_right (fun _ => resistance_symm)

theorem DenseMarks.subwalk {p : G.Walk x y} (h : DenseMarks p μ)
    {a b : V} (w : G.Walk a b) (hw : w.IsSubwalk p) : DenseMarks w μ := by
  intro c d q hq
  exact h q (hq.trans hw)

theorem DenseMarks.reverse {p : G.Walk x y} (h : DenseMarks p μ) :
    DenseMarks p.reverse μ := by
  intro a b w hw
  have hs : w.reverse.IsSubwalk p := by
    obtain ⟨l, r, he⟩ := hw
    refine ⟨r.reverse, l.reverse, ?_⟩
    have hh := congrArg Walk.reverse he
    simpa [Walk.reverse_append, Walk.append_assoc] using hh
  have hb := h w.reverse hs
  simpa [costly_reverse] using hb

theorem Witness.reverse {p : G.Walk x y} (h : Witness p μ) :
    Witness p.reverse μ := by
  refine ⟨?_, h.2.reverse⟩
  simpa [Walk.length_reverse, SimpleGraph.dist_comm] using h.1

private lemma costly_card_mono {D : SimpleGraph V} (hDG : D ≤ G)
    {a b : V} (w : D.Walk a b) :
    (costlyEdges (w.mapLe hDG)).card ≤ (costlyEdges w).card := by
  classical
  let inc : D.edgeSet → G.edgeSet := fun e => ⟨e.val, SimpleGraph.edgeSet_mono hDG e.property⟩
  have hsub : costlyEdges (w.mapLe hDG) ⊆ (costlyEdges w).image inc := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hew : e.val ∈ w.edges := by simpa using he'.1
    let d : D.edgeSet := ⟨e.val, w.edges_subset_edgeSet hew⟩
    have hdel : D.deleteEdges {d.val} ≤ G.deleteEdges {e.val} := by
      exact SimpleGraph.deleteEdges_mono hDG
    have hr : ResistanceGE (D.deleteEdges {d.val}) a b (w.length : ℝ) := by
      obtain ⟨u, hu, hb⟩ := he'.2
      refine ⟨u, hu, ?_⟩
      have hm := ClockReuse.energy_mono (D.deleteEdges {d.val})
        (G.deleteEdges {e.val}) u hdel
      have := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ w.length by positivity)
      simp only [Walk.length_mapLe] at hb
      linarith
    apply Finset.mem_image.mpr
    refine ⟨d, ?_, ?_⟩
    · simp only [costlyEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hew, hr⟩
    · exact Subtype.ext rfl
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le)

theorem DenseMarks.toDeleteEdge {p : G.Walk x y} (h : DenseMarks p μ)
    (e : Sym2 V) (he : e ∉ p.edges) : DenseMarks (p.toDeleteEdge e he) μ := by
  intro a b w hw
  have hs : (w.mapLe (G.deleteEdges_le {e})).IsSubwalk p := by
    obtain ⟨l, r, hp⟩ := hw
    refine ⟨l.mapLe (G.deleteEdges_le {e}), r.mapLe (G.deleteEdges_le {e}), ?_⟩
    have hh := congrArg (fun t => t.mapLe (G.deleteEdges_le {e})) hp
    simpa using hh
  have hm := h (w.mapLe (G.deleteEdges_le {e})) hs
  have hc := costly_card_mono (G.deleteEdges_le {e}) w
  simp only [Walk.length_mapLe] at hm
  exact le_trans hm (by exact_mod_cast hc)

end PathPrinting.GraphFlow
