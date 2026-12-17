module

public import PathPrinting.SpanForest
public import PathPrinting.SpanPrice
public import PathPrinting.SpanRoute

@[expose] public section
namespace PathPrinting.Hidden.Span
open SimpleGraph Forest
variable {n K r u h : ℕ} {hk : K < n}

structure Layout (hk : K < n) (r u : ℕ) where
  hr : 0 < r
  hu : 0 < u
  h : ℕ
  hh : 2*r = 2^h
  len : K = u+h+1+h
  f : Point r u n ≃ Fin n
  start : f (tip hu) = first hk
  finish : f (root hr true) = last hk

theorem layout (hk : K < n) (hr : 0 < r) (hu : 0 < u)
    (hh : 2*r = 2^h) (hl : K = u+h+1+h) (hs : 8*r+u ≤ n) : Nonempty (Layout hk r u) := by
  have hc : Fintype.card (Point r u n) = n := by
    simp only [Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  obtain ⟨f,hs,ht⟩ := Rail.name_pins hk (by omega) hc.le
    (tip (r := r) (n := n) hu) (root hr true) (by simp [tip,tail,root,hub])
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨f.injective,by simpa using hc⟩
  exact ⟨⟨hr,hu,h,hh,hl,Equiv.ofBijective f hb,hs,ht⟩⟩

namespace Layout
variable (c : Layout hk r u)

theorem forest (x : Pair r) : (display c.f x).IsAcyclic :=
  (Iso.comap c.f.symm _).isAcyclic_iff.mpr (acyclic x)

theorem route (x : Pair r) :
    ∃ p : (display c.f x).Walk (first hk) (last hk),
      p.IsPath ∧ p.length = K ∧ ∀ i, c.f (hub false (Rail.leaf i)) ∈ p.support ↔ i = x.1 := by
  obtain ⟨p,hp,hl,hm⟩ := joined (n := n) c.hr c.hu c.hh x
  let g : graph (n := n) (u := u) x →g display c.f x :=
    ⟨c.f,fun {a b} h => by
      change (graph x).Adj (c.f.symm (c.f a)) (c.f.symm (c.f b))
      simpa only [Equiv.symm_apply_apply]⟩
  have hs : g (tip c.hu) = first hk := c.start
  have ht : g (root c.hr true) = last hk := c.finish
  refine ⟨(p.map g).copy hs ht,?_,?_,?_⟩
  · rw [Walk.isPath_copy]
    exact hp.map c.f.injective
  · rw [Walk.length_copy,Walk.length_map,hl]
    exact c.len.symm
  · intro i
    rw [Walk.support_copy,Walk.support_map]
    exact (List.mem_map_of_injective c.f.injective).trans (hm i)

theorem forced (x : Pair r) (p : (display c.f x).Walk (first hk) (last hk)) (hp : p.IsPath) :
    p.length = K ∧ ∀ i, c.f (hub false (Rail.leaf i)) ∈ p.support ↔ i = x.1 := by
  obtain ⟨d,hd,hl,hm⟩ := c.route x
  have he : p = d := congrArg Subtype.val
    (((c.forest x).subsingleton_path _ _).elim ⟨p,hp⟩ ⟨d,hd⟩)
  rw [he]
  exact ⟨hl,hm⟩

theorem valid (x : Pair r) : Instance (display c.f x) (first hk) (last hk) K := by
  classical
  obtain ⟨p,_,_,_⟩ := c.route x
  obtain ⟨d,hd,hl⟩ := p.reachable.exists_path_of_dist
  refine ⟨c.forest x,fun v => ?_,?_,p.reachable,hl.symm.trans (c.forced x d hd).1⟩
  · have hb := degree_le x (c.f.symm v)
    rw [ports_eq_degree] at hb ⊢
    exact ((Iso.comap c.f.symm (graph x)).degree_eq v).symm.trans_le hb
  · intro he
    have := c.f.injective (c.start.trans (he.trans c.finish.symm))
    simp [tip,root,tail,hub] at this

end Layout
end PathPrinting.Hidden.Span
