module

public import PathPrinting.Balanced
public import PathPrinting.Orient

@[expose] public section

namespace PathPrinting.Forest

open SimpleGraph GraphFlow

variable {V : Type*} {G : SimpleGraph V} {x y u v : V}

theorem balanced_sides (p : G.Walk x y) (hp : p.length = G.dist x y)
    (l : G.Walk x u) (h : G.Adj u v) (r : G.Walk v y)
    (he : p = l.append (Walk.cons h r)) (hb : Balanced p s(u,v)) :
    4*l.length ≤ 3*p.length ∧ 4*r.length ≤ 3*p.length := by
  have hlen : p.length = l.length + 1 + r.length := by rw [he]; simp; omega
  have hl : l.length < p.length := by omega
  have hedge : stepEdge p l.length = s(u,v) := by
    rw [he, stepEdge, Walk.getVert_append', Walk.getVert_append']
    simp
  obtain ⟨i, hi, hie, hleft, hright⟩ := hb
  have hi' : i = l.length := (same_step p p hp hp hi hl (hie.trans hedge.symm)).1
  rw [hi'] at hleft hright
  constructor
  · exact hleft
  · have hr : p.length - (l.length+1) = r.length := by omega
    simpa [hr] using hright

theorem forest_dist (hG : G.IsAcyclic) (p : G.Walk x y) (hp : p.IsPath) :
    p.length = G.dist x y := by
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
  have heq : p = q := Subtype.mk.inj (hG.subsingleton_path x y |>.elim ⟨p, hp⟩ ⟨q, hqp⟩)
  simpa [heq] using hq

end PathPrinting.Forest
