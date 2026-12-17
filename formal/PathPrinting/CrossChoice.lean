module

public import PathPrinting.CrossProbe
public import PathPrinting.CrossShort

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow Electrical Balls Paid
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y v s t : V} {f : V → ℝ}
    {Q : G.Walk x y} {L M w : ℕ} {T : ℝ} {c : V → ℕ} {P : Settings}
    {i : Fin (P.clocks+1)}

/-- Fix precision by distance and the original block bound. Neither
the probe nor its precision needs the unknown potential. -/
theorem Bounded.classify (hw : Bounded (core G s t) w)
    (hx : OnRoute G s t x) (hy : OnRoute G s t y) (hne : x ≠ y)
    (h : Tuned G x y c M P i T) (hf : Potential G x y f)
    (hL : 1 ≤ L) (hl : L ≤ M) (he : ((w:ℝ)+1)*(400*L*P.θ) ≤ G.dist x y)
    (hq : Q.IsPath) (hql : Q.length ≤ L) (hv : v ∈ Q.support) :
    Meets (Blocks.classify P c L i G x y v) (Label f v) (2*T) (2*P.η) := by
  obtain ⟨R,hR,_,hr⟩ := hw.distance le_rfl hx hy hne Q.reachable
  exact classify_meets h hf hR hL hl (le_of_mul_le_mul_left (he.trans hr) (by positivity))
    hq hql hv

theorem crossing_of_labels {a k b : ℕ} (hq : Q.IsPath) (hl : Q.length ≤ L)
    (ha : a ≤ k) (hb : k < b) (hbound : b ≤ Q.length)
    (h₁ : Label f (Q.getVert k) true) (h₂ : Label f (Q.getVert (k+1)) false)
    (hs : Stop G x y (Q.getVert a) L) (ht : Stop G x y (Q.getVert b) L) :
    Crossing Q f L a k b :=
  ⟨hq,Nat.cast_le.mpr hl,ha,hb,hbound,h₁,h₂,hs,ht⟩

end PathPrinting.Blocks
