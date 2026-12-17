module

public import PathPrinting.KruskalBase
public import PathPrinting.Orient

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph

variable {V : Type*} {G T : SimpleGraph V} {key : Sym2 V → ℕ} {a b u v : V}
    {p : T.Walk a b} {k : ℕ}

/-- The two sides of the named step use only strictly earlier edges. -/
def Split (key : Sym2 V → ℕ) (p : T.Walk a b) (u v : V) : Prop :=
  ∃ (l : T.Walk a u) (h : T.Adj u v) (r : T.Walk v b),
    p = l.append (r.cons h) ∧ (∀ e ∈ l.edges, key e < key s(u,v)) ∧
      ∀ e ∈ r.edges, key e < key s(u,v)

theorem peak (hi : Set.InjOn key T.edgeSet) (hp : p.IsTrail) (hn : ¬p.Nil) :
    ∃ u v, Split key p u v := by
  classical
  have hne : p.edges.toFinset.Nonempty := by
    obtain ⟨e,he⟩ := p.edges.exists_mem_of_ne_nil (fun h => hn (Walk.edges_eq_nil.mp h))
    exact ⟨e,List.mem_toFinset.mpr he⟩
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image _ key hne
  have he' := List.mem_toFinset.mp he
  obtain ⟨u,v,l,h,r,hs,heq⟩ := GraphFlow.split_edge p ⟨e,p.edges_subset_edgeSet he'⟩ he'
  change e = s(u,v) at heq
  subst e
  have lt (z : Sym2 V) (hz : z ∈ p.edges) (hd : z ≠ s(u,v)) : key z < key s(u,v) :=
    lt_of_le_of_ne (hmax _ (List.mem_toFinset.mpr hz))
      (fun he => hd (hi (p.edges_subset_edgeSet hz) (p.edges_subset_edgeSet he') he))
  have hd := hp.edges_nodup
  rw [hs, Walk.edges_append, Walk.edges_cons] at hd lt
  obtain ⟨_,hr,hl⟩ := List.nodup_append.mp hd
  refine ⟨u,v,l,h,r,hs,?_,?_⟩
  · intro z hz
    exact lt _ (List.mem_append_left _ hz) (hl _ hz _ (List.mem_cons_self ..))
  · intro z hz
    exact lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      (fun he => (List.nodup_cons.mp hr).1 (he ▸ hz))

theorem before (p : T.Walk a b) (ht : T ≤ G) (h : ∀ e ∈ p.edges, key e < k) :
    ∀ e ∈ p.edges, e ∈ (below G key k).edgeSet := by
  intro e he
  rw [below,edgeSet_deleteEdges]
  exact ⟨edgeSet_mono ht (p.edges_subset_edgeSet he), (h _ he).not_ge⟩

theorem injective (hi : Set.InjOn key G.edgeSet) : Set.InjOn key (tree G key).edgeSet :=
  hi.mono (edgeSet_mono (tree_le G key))

/-- The last edge of a cycle would already have connected ends. -/
theorem forest (hi : Set.InjOn key G.edgeSet) : (tree G key).IsAcyclic := by
  intro x c hc
  obtain ⟨u,v,l,h,r,_,hl,hr⟩ := peak (injective hi) hc.isCircuit.isTrail hc.not_nil
  exact h.2 ((l.transfer _ (before l (tree_le G key) hl)).reachable.symm.trans
    (r.transfer _ (before r (tree_le G key) hr)).reachable.symm)

theorem spanning : (tree G key).Reachable a b ↔ G.Reachable a b := by
  classical
  refine ⟨Reachable.mono (tree_le G key),?_⟩
  rintro ⟨p⟩
  let k := p.edges.toFinset.sup key + 1
  have hl : ∀ e ∈ p.edges, key e < k :=
    fun _ he => Nat.lt_succ_of_le (Finset.le_sup (f := key) (List.mem_toFinset.mpr he))
  exact Reachable.mono (below_le _ _ k)
    (reach.mpr (p.transfer _ (before p le_rfl hl)).reachable)

end PathPrinting.Blocks.Kruskal
