module

public import PathPrinting.EndDecision
public import PathPrinting.EndRoute

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y u v : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {e : G.edgeSet} {H ε a b : ℝ}

/-- First test the span. Only a large result reaches the proposed
tail, and a coincident tail requires no second reading. -/
def passes (x u : V) (a b : ℝ) := a ≤ 5/12 ∧ (x = u ∨ 5/12 < b)

structure FinalRead (p : G.Walk x y) (e : G.edgeSet) (u : V) (H ε a b : ℝ) : Prop where
  distinct : x ≠ y
  length : (p.length:ℝ) ≤ H
  pos : 0 < H
  error : ε < 1/24
  span : Accurate (G.deleteEdges {e.val}) x y (4*H) ε a
  tail : a ≤ 5/12 → e.val ∈ p.edges → x ≠ u →
    Accurate (G.deleteEdges {e.val}) x u H ε b

namespace FinalRead

theorem member (h : FinalRead p e u H ε a b) (ho : IsOrientation G N)
    (hp : p.IsPath) (hl : a ≤ 5/12) : e.val ∈ p.edges := by
  by_contra he
  obtain ⟨z,hz,hE,hs,_⟩ := exists_path_flow G N ho p hp
  have hzero : z e = 0 := by_contra fun hn => he ((hs e).mp hn)
  have hh : 0 < 4*H := by linarith [h.pos]
  have := large_blocks ho h.distinct hh h.error h.span hl z hz hzero
  linarith [h.length]

/-- A reversed tail would connect the terminals after deletion by
a cheap unit flow and the uncut suffix. Use the resistance triangle
inequality in the restricted network rather than adding the flows. -/
theorem forward (h : FinalRead p e u H ε a b) (ho : IsOrientation G N)
    (hp : p.IsPath) (he : e.val = s(u,v)) (adj : G.Adj u v)
    (ha : passes x u a b) : adj.toWalk.IsSubwalk p := by
  classical
  have hem := h.member ho hp ha.1
  rcases occurs adj (he ▸ hem : s(u,v) ∈ p.edges) with hgood|hback
  · exact hgood
  have he' : e.val = s(v,u) := he.trans Sym2.eq_swap
  obtain ⟨l,r,_,hr,_,hr0,hcost⟩ := sides ho hp he' adj.symm hback
  have hex : ∃ z, UnitFlow N x u z ∧ z e = 0 ∧ energy z < 2*H := by
    by_cases hxu : x = u
    · subst u
      refine ⟨fun _ => 0,fun f => by simp,rfl,?_⟩
      simpa [energy] using (show 0 < 2*H by linarith [h.pos])
    exact small_flow ho hxu h.pos h.error (h.tail ha.1 hem hxu) (ha.2.resolve_left hxu)
  obtain ⟨z,hz,hz0,hzc⟩ := hex
  obtain ⟨q,hq,hq0,hqc⟩ := splice_avoiding {e} hz hr
    (by simpa using hz0) (by simpa using hr0)
  have hh : 0 < 4*H := by linarith [h.pos]
  have := large_blocks ho h.distinct hh h.error h.span ha.1 q hq (hq0 e (by simp))
  linarith [energy_nonneg l,h.length]

theorem complete (h : FinalRead p e u H ε a b) (ho : IsOrientation G N)
    (hp : p.IsPath) (he : e.val = s(u,v)) (adj : G.Adj u v)
    (hs : adj.toWalk.IsSubwalk p)
    (hb : ∀ z, UnitFlow N x y z → z e = 0 → 8*H ≤ energy z) :
    passes x u a b := by
  have hh : 0 < 4*H := by linarith [h.pos]
  have hl := large_of_block ho h.distinct hh h.error h.span
    (fun z hz h0 => by linarith [hb z hz h0])
  refine ⟨hl,or_iff_not_imp_left.mpr ?_⟩
  intro hxu
  have ht := h.tail hl (h.member ho hp hl) hxu
  obtain ⟨l,r,hL,_,hl0,_,hc⟩ := sides ho hp he adj hs
  by_contra! hsmall
  have := large_blocks ho hxu h.pos h.error ht hsmall l hL hl0
  linarith [h.length,energy_nonneg r]

end FinalRead
end PathPrinting.Electrical
