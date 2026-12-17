module

public import PathPrinting.WireForce

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {K : Set V}

/-- Every edge of a simple path between kept vertices lies on a segment of that path. -/
theorem route_segment {a b : V} {p : H.Walk a b} (hp : p.IsPath) (ha : a ∈ K) (hb : b ∈ K)
    {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ (x y : V) (q : H.Walk x y), Segment K q ∧ e ∈ q.edges ∧ q.IsSubwalk p := by
  classical
  by_cases hk : ∀ v ∈ p.support, v ∈ K → v = a ∨ v = b
  · have hab : a ≠ b := by
      intro hab
      have hn := Walk.edges_eq_nil.mpr (hp.nil_iff_eq.mpr hab)
      simp only [hn, List.not_mem_nil] at he
    exact ⟨a, b, p, ⟨hp, hab, ha, hb, hk⟩, he, p.isSubwalk_rfl⟩
  push Not at hk
  obtain ⟨v, hv, hvK, hva, hvb⟩ := hk
  obtain ⟨l, r, hs⟩ := Walk.mem_support_iff_exists_append.mp hv
  rw [hs] at hp
  rw [hs, Walk.edges_append, List.mem_append] at he
  have hl : l.length ≠ 0 := fun h => hva (Walk.length_eq_zero_iff.mp h).eq.symm
  have hr : r.length ≠ 0 := fun h => hvb (Walk.length_eq_zero_iff.mp h).eq
  rcases he with he | he
  · obtain ⟨x, y, q, hq, hqe, hsub⟩ := route_segment hp.of_append_left ha hvK he
    exact ⟨x, y, q, hq, hqe, hsub.trans (Walk.isSubwalk_of_append_left hs)⟩
  · obtain ⟨x, y, q, hq, hqe, hsub⟩ := route_segment hp.of_append_right hvK hb he
    exact ⟨x, y, q, hq, hqe, hsub.trans (Walk.isSubwalk_of_append_right hs)⟩
termination_by p.length
decreasing_by all_goals rw [hs, Walk.length_append]; omega

/-- Every core edge lies on a segment when both terminals are kept. -/
theorem core_segment {G : SimpleGraph V} {s t : V} (hs : s ∈ K) (ht : t ∈ K)
    {e : Sym2 V} (he : e ∈ (core G s t).edgeSet) :
    ∃ (x y : V) (q : (core G s t).Walk x y), Segment K q ∧ e ∈ q.edges := by
  obtain ⟨p, hp, hpe⟩ := core_edge.mp he
  have htransfer : ∀ f ∈ p.edges, f ∈ (core G s t).edgeSet :=
    fun _ hf => core_edge.mpr ⟨p, hp, hf⟩
  have hqe : e ∈ (p.transfer (core G s t) htransfer).edges := by
    simpa only [Walk.edges_transfer] using hpe
  obtain ⟨x, y, q, hq, hqe, _⟩ := route_segment (hp.transfer htransfer) hs ht hqe
  exact ⟨x, y, q, hq, hqe⟩

end PathPrinting.Blocks
