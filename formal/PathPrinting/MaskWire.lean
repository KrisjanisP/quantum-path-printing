module

public import PathPrinting.TreeRescue

@[expose] public section
namespace PathPrinting.Blocks.Thin
open SimpleGraph Kruskal

variable {V : Type} [Fintype V] {G T : SimpleGraph V} {s t a b : V} {S : Set V}
    {key : Sym2 V → ℕ}

theorem block_walk (hs : Passage G s t S a b) {p : T.Walk s t} (ht : T ≤ G)
    (hp : p.IsPath) :
    ∃ q : T.Walk a b, q.IsPath ∧ (∀ e, e ∈ q.edges ↔ e ∈ p.edges ∧ e ∈ inside G S) := by
  have hpG := hp.mapLe ht
  obtain ⟨l,m,r,hd,hl,hm,hr⟩ := hs.split hpG
  rw [hd] at hpG
  have hparts : p.edges = l.edges ++ (m.edges ++ r.edges) := by
    simpa only [Walk.edges_mapLe_eq_edges, Walk.edges_append] using
      congrArg (fun w : G.Walk s t => w.edges) hd
  have hmid : ∀ e ∈ m.edges, e ∈ p.edges := by
    intro e he
    rw [hparts, List.mem_append, List.mem_append]
    exact Or.inr (Or.inl he)
  have hT : ∀ e ∈ m.edges, e ∈ T.edgeSet :=
    fun e he => p.edges_subset_edgeSet (hmid e he)
  have hout {x y z : V} (w : G.Walk x y)
      (hw : ∀ v ∈ w.support, v ∈ S → v = z) :
      ∀ e ∈ w.edges, e ∉ inside G S := by
    intro e he hi
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv,hu,hv⟩ := inside_mk.mp hi
      exact huv.ne ((hw u (w.fst_mem_support_of_mem_edges he) hu).trans
        (hw v (w.snd_mem_support_of_mem_edges he) hv).symm)
  refine ⟨m.transfer T hT, hpG.of_append_right.of_append_left.transfer hT, ?_⟩
  intro e
  rw [Walk.edges_transfer]
  constructor
  · intro he
    exact ⟨hmid e he, m.edges_subset_edgeSet he,
      fun z hz => hm z (Walk.mem_support_of_mem_edges he hz)⟩
  · rintro ⟨he,hi⟩
    rw [hparts, List.mem_append, List.mem_append] at he
    rcases he with he | he | he
    · exact (hout l hl e he hi).elim
    · exact he
    · exact (hout r hr e he hi).elim

theorem whole_wire {q : T.Walk a b} (ht : T ≤ G) (hq : q.IsPath)
    {F : Set (Sym2 V)} (hf : F ∈ cabling G a b) {e : Sym2 V}
    (he : e ∈ q.edges) (he' : e ∈ F) : ∀ f ∈ F, f ∈ q.edges := by
  have hc : ∀ f ∈ q.edges, f ∈ (core G a b).edgeSet := by
    intro f h
    exact core_edge.mpr ⟨q.mapLe ht, hq.mapLe ht, by simpa only [Walk.edges_mapLe_eq_edges]⟩
  have hec : e ∈ (q.transfer (core G a b) hc).edges := by
    simpa only [Walk.edges_transfer] using he
  obtain ⟨_,_,r,_,hr,hs⟩ := wire_interval (unkept (core G a b) a b) hf
    (hq.transfer hc) (Or.inl rfl) (Or.inr (Or.inl rfl)) hec he'
  intro f hf'
  rw [← hr] at hf'
  simpa only [Walk.edges_transfer] using hs.edges_subset (show f ∈ r.edges from hf')

end PathPrinting.Blocks.Thin
