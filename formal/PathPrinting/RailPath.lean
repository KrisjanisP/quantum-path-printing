module

public import PathPrinting.RailLabel
public import PathPrinting.RailLeg

@[expose] public section
namespace PathPrinting.Hidden.Rail.Chart
open Parity SimpleGraph

variable {r q b n K : ℕ} {hk : K < n} (c : Chart hk r q)
    {x : Board r q b} {w : Row r}

theorem route (hx : Full x w) :
    ∃ p : (c.display x).Walk (first hk) (last hk),
      p.IsPath ∧ p.length = K ∧ ∀ i, c.f (rail i 0 0) ∈ p.support ↔ i = w := by
  obtain ⟨p,hp,hl,hm⟩ := joined (n := n) c.hr c.depth hx
  have hs : c.write x (root c.hr false) = first hk := c.start
  have ht : c.write x (root c.hr true) = last hk := c.finish
  refine ⟨(p.map (c.write x)).copy hs ht,?_,?_,?_⟩
  · rw [Walk.isPath_copy]
    exact hp.map c.f.injective
  · rw [Walk.length_copy,Walk.length_map,hl]
    exact c.length.symm
  · intro i
    rw [Walk.support_copy,Walk.support_map]
    exact (List.mem_map_of_injective c.f.injective).trans (hm i)

theorem forced (hx : Full x w) (p : (c.display x).Walk (first hk) (last hk)) (hp : p.IsPath) :
    p.length = K ∧ ∀ i, c.f (rail i 0 0) ∈ p.support ↔ i = w := by
  obtain ⟨d,hd,hl,hm⟩ := c.route hx
  have he : p = d := congrArg Subtype.val
    (((c.forest hx).subsingleton_path _ _).elim ⟨p,hp⟩ ⟨d,hd⟩)
  rw [he]
  exact ⟨hl,hm⟩

theorem valid (hx : Full x w) : Instance (c.display x) (first hk) (last hk) K := by
  obtain ⟨p,_,_,_⟩ := c.route hx
  obtain ⟨d,hd,hl⟩ := p.reachable.exists_path_of_dist
  refine ⟨c.forest hx,fun u => ?_,?_,p.reachable,hl.symm.trans (c.forced hx d hd).1⟩
  · rw [c.degree]
    exact degree_le _ _
  · intro he
    have := c.f.injective (c.start.trans (he.trans c.finish.symm))
    simp [root,hub] at this

end PathPrinting.Hidden.Rail.Chart
