module

public import PathPrinting.KruskalForest

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph

variable {V : Type*} {G T : SimpleGraph V} {key : Sym2 V → ℕ} {a b u v : V}
    {p : (tree G key).Walk a b} {k : ℕ}

theorem route (hi : Set.InjOn key G.edgeSet) (hp : p.IsPath) :
    (below G key k).Reachable a b ↔ ∀ e ∈ p.edges, key e < k := by
  rw [← reach,below,Forest.reachable_deleteEdges_iff_path_avoids (forest hi) p hp]
  simp

theorem Split.top {q : T.Walk a b} (h : Split key q u v) :
    s(u,v) ∈ q.edges ∧ ∀ e ∈ q.edges, key e ≤ key s(u,v) := by
  obtain ⟨l,h,r,rfl,hl,hr⟩ := h
  simp only [Walk.edges_append,List.mem_append,Walk.edges_cons,List.mem_cons]
  refine ⟨Or.inr (Or.inl trivial),?_⟩
  rintro e (he|rfl|he)
  · exact (hl _ he).le
  · exact le_rfl
  · exact (hr _ he).le

theorem Split.first (h : Split key p u v) (hi : Set.InjOn key G.edgeSet) (hp : p.IsPath) :
    (below G key k).Reachable a b ↔ key s(u,v) < k := by
  rw [route hi hp]
  exact ⟨fun h' => h' _ h.top.1,fun hk _ he => (h.top.2 _ he).trans_lt hk⟩

theorem Split.sides (h : Split key p u v) :
    (below G key (key s(u,v))).Reachable a u ∧
    (below G key (key s(u,v))).Reachable v b ∧
    ¬ (below G key (key s(u,v))).Reachable a v := by
  obtain ⟨l,h,r,_,hl,hr⟩ := h
  have ha := (l.transfer _ (before l (tree_le G key) hl)).reachable
  have hb := (r.transfer _ (before r (tree_le G key) hr)).reachable
  exact ⟨ha,hb,fun h' => h.2 (ha.symm.trans h')⟩

theorem first_connection (hi : Set.InjOn key G.edgeSet) (hp : p.IsPath) (hne : a ≠ b) :
    ∃ u v, Split key p u v ∧
      (∀ k, (below G key k).Reachable a b ↔ key s(u,v) < k) ∧
      (below G key (key s(u,v))).Reachable a u ∧
      ¬ (below G key (key s(u,v))).Reachable a v := by
  obtain ⟨u,v,h⟩ := peak (injective hi) hp.isTrail (fun hn => hne (hp.nil_iff_eq.mp hn))
  exact ⟨u,v,h,fun _ => h.first hi hp,h.sides.1,h.sides.2.2⟩

/-- Enlarging the retained prefix preserves its entire forest, even
when the keys outside that prefix have been replaced. -/
theorem restore {D : SimpleGraph V} {fresh : Sym2 V → ℕ}
    (h : below G key k = below D fresh k)
    (he : Set.EqOn key fresh (below G key k).edgeSet) :
    tree (below G key k) key ≤ tree D fresh := by
  have hh : tree (below G key k) key = tree (below G key k) fresh := by
    ext u v
    simp only [tree]
    apply and_congr_right
    intro ha
    have hkey : key s(u,v) = fresh s(u,v) := he ha
    have hb : below (below G key k) key (key s(u,v)) =
        below (below G key k) fresh (fresh s(u,v)) := by
      ext x y
      rw [below_adj,below_adj (key := fresh),hkey]
      apply and_congr_right
      intro hadj
      rw [he (show s(x,y) ∈ (below G key k).edgeSet from hadj)]
    rw [hb]
  rw [hh,h,tree_below]
  exact below_le _ _ _

end PathPrinting.Blocks.Kruskal
