module

public import PathPrinting.Global

@[expose] public section

noncomputable section

namespace PathPrinting.Electrical

open SimpleGraph GraphFlow Flow

theorem sides {V : Type*} [Fintype V] {G : SimpleGraph V}
    {N : Net V G.edgeSet} {x y u v : V} {p : G.Walk x y}
    {e : G.edgeSet} (ho : IsOrientation G N) (hp : p.IsPath)
    (he : e.val = s(u,v)) (h : G.Adj u v) (hs : h.toWalk.IsSubwalk p) :
    ∃ l r, UnitFlow N x u l ∧ UnitFlow N v y r ∧ l e = 0 ∧ r e = 0 ∧
      energy l + 1 + energy r = (p.length : ℝ) := by
  classical
  obtain ⟨l, r, hsplit⟩ := hs
  have hlpath : l.IsPath := Walk.isPath_of_isSubwalk
    ((Walk.isSubwalk_of_append_left rfl).trans (Walk.isSubwalk_of_append_left hsplit)) hp
  have hrpath : r.IsPath := Walk.isPath_of_isSubwalk (Walk.isSubwalk_of_append_right hsplit) hp
  have htrail : ((l.append h.toWalk).append r).IsTrail := hsplit ▸ hp.isTrail
  have hdis1 := ((Walk.isTrail_append l h.toWalk).mp
    ((Walk.isTrail_append (l.append h.toWalk) r).mp htrail).1).2.2
  have hdis2 := ((Walk.isTrail_append (l.append h.toWalk) r).mp htrail).2.2
  have hem : e.val ∈ h.toWalk.edges := by simp [he]
  have hel : e.val ∉ l.edges := by
    intro hm
    exact (List.disjoint_left.mp hdis1) hm hem
  have her : e.val ∉ r.edges := by
    intro hm
    exact (List.disjoint_left.mp hdis2) (by simp [Walk.edges_append, he]) hm
  obtain ⟨fl, hfl, hflenergy, hflsupp, _⟩ := exists_path_flow G N ho l hlpath
  obtain ⟨fr, hfr, hfrenergy, hfrsupp, _⟩ := exists_path_flow G N ho r hrpath
  refine ⟨fl, fr, hfl, hfr, ?_, ?_, ?_⟩
  · by_contra hn
    exact hel ((hflsupp e).mp hn)
  · by_contra hn
    exact her ((hfrsupp e).mp hn)
  · rw [hflenergy, hfrenergy, hsplit, Walk.length_append, Walk.length_append]
    simp

theorem occurs {V : Type*} {G : SimpleGraph V} {x y u v : V}
    {p : G.Walk x y} (h : G.Adj u v) (he : s(u,v) ∈ p.edges) :
    h.toWalk.IsSubwalk p ∨ h.symm.toWalk.IsSubwalk p := by
  obtain ⟨a, b, l, hab, r, hs, heq⟩ := split_edge p ⟨s(u,v), h⟩ he
  change s(u,v) = s(a,b) at heq
  have hh := (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (a,b))).mp heq
  simp only [Prod.mk.injEq, Prod.swap_prod_mk] at hh
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine ⟨l, r, ?_⟩
    rw [← Walk.append_assoc]
    simpa [Adj.toWalk] using hs
  · right
    refine ⟨l, r, ?_⟩
    rw [← Walk.append_assoc]
    simpa [Adj.toWalk] using hs

end PathPrinting.Electrical
