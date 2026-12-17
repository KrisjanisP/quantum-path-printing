module

public import PathPrinting.Retained
public import PathPrinting.RouteOrder

@[expose] public section
namespace PathPrinting.Forest

open SimpleGraph
variable {V : Type} {G J : SimpleGraph V} {x y u v : V}

theorem split_separates (hG : G.IsAcyclic) (hJ : J ≤ G)
    (l : G.Walk x u) (e : G.Adj u v) (r : G.Walk v y)
    (hp : (l.append (Walk.cons e r)).IsPath) (he : outside J s(u,v) = true) :
    ∀ a ∈ l.support, ∀ b ∈ r.support, ¬ J.Reachable a b := by
  classical
  intro a ha b hb hab
  let q := (l.dropUntil a ha).append (Walk.cons e (r.takeUntil b hb))
  have hsub : q.IsSubwalk (l.append (Walk.cons e r)) := by
    refine ⟨l.takeUntil a ha, r.dropUntil b hb, ?_⟩
    simp only [q, ← Walk.append_assoc, Walk.cons_append, r.take_spec hb]
    rw [Walk.append_assoc, l.take_spec ha]
  have hq : q.IsPath := Walk.isPath_of_isSubwalk hsub hp
  have hedge : s(u,v) ∈ q.edges := by simp [q]
  have hj := retains_edge hG hJ q hq hab hedge
  have hf := (outside_false J s(u,v)).mpr hj
  rw [he] at hf
  contradiction

theorem split_support (l : G.Walk x u) (e : G.Adj u v) (r : G.Walk v y) :
    (l.append (Walk.cons e r)).support = l.support ++ r.support := by
  simp [Walk.support_append, Walk.support_cons]

theorem split_count (hG : G.IsAcyclic) (hJ : J ≤ G)
    (l : G.Walk x u) (e : G.Adj u v) (r : G.Walk v y)
    (hp : (l.append (Walk.cons e r)).IsPath) (hx : J.Reachable x u)
    (he : outside J s(u,v) = true) :
    ((l.append (Walk.cons e r)).edges.filter (outside J)).length =
      (r.edges.filter (outside J)).length + 1 := by
  have hl := (Walk.isPath_append _ _).mp hp |>.1
  have hn := (scan_none (outside J) l).mp ((scan_inside hG hJ l hl).mpr hx)
  have hf : l.edges.filter (outside J) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simpa using hn a ha
  simp [Walk.edges_append, Walk.edges_cons, hf, he]

end PathPrinting.Forest
