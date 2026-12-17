module

public import PathPrinting.RemovedEnergy
public import PathPrinting.EndForward

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {N : Net V D.edgeSet} {e : D.edgeSet}
  {g : D.edgeSet → ℝ} {a : V → ℝ} {H : ℝ}

def ReachCost {E : Type*} [Fintype E] (N : Net V E) (x y : V) (e : E) (b : ℝ) :=
  ∃ t, UnitFlow N x y t ∧ t e = 0 ∧ energy t ≤ b

omit [Fintype V] in
theorem ReachCost.minimizer {E : Type*} [Fintype E] {N : Net V E} {e : E}
    (h : ReachCost N x y e H) :
    ∃ t f, Deleted N x y e t f ∧ energy t ≤ H := by
  obtain ⟨t,ht,he,hb⟩ := h
  obtain ⟨f,p,hf,hle⟩ := minimize_away _ ht he
  exact ⟨f,p,hf,hle.trans hb⟩

omit [Fintype V] in
theorem ReachCost.weaken {E : Type*} [Fintype E] {N : Net V E} {e : E} {K : ℝ}
    (h : ReachCost N x y e H) (hle : H ≤ K) : ReachCost N x y e K := by
  obtain ⟨t,ht,he,hb⟩ := h
  exact ⟨t,ht,he,hb.trans hle⟩

omit [Fintype V] in
theorem ReachCost.rev {E : Type*} [Fintype E] {N : Net V E} {e : E}
    (h : ReachCost N x y e H) : ReachCost N y x e H := by
  obtain ⟨t,ht,he,hb⟩ := h
  exact ⟨-t,unitFlow_reverse ht,by simp [he],by rwa [energy_neg]⟩

omit [Fintype V] in
theorem ReachCost.join {E : Type*} [Fintype E] {N : Net V E} {e : E} {K L : ℝ}
    (h : ReachCost N x y e H) (h' : ReachCost N y v e K) (hl : H+K ≤ L) :
    ReachCost N x v e L := by
  classical
  obtain ⟨t,ht,he,hb⟩ := h
  obtain ⟨s,hs,he',hc⟩ := h'
  obtain ⟨z,hz,h0,hle⟩ := splice_avoiding {e} ht hs (by simpa) (by simpa)
  exact ⟨z,hz,h0 _ (by simp),hle.trans ((add_le_add hb hc).trans hl)⟩

theorem side_costs (ho : IsOrientation D N) (hp : p.IsPath)
    (he : e.val = s(u,v)) (adj : D.Adj u v) (hs : adj.toWalk.IsSubwalk p)
    (hl : (p.length:ℝ) ≤ H) (hc : ReachCost N x y e (8*H)) :
    (ReachCost N x u e (9*H) ∧ ReachCost N y u e (9*H)) ∧
    (ReachCost N x v e (9*H) ∧ ReachCost N y v e (9*H)) := by
  obtain ⟨l,r,hL,hR,hl0,hr0,hcost⟩ := sides ho hp he adj hs
  have hn := energy_nonneg l
  have hm := energy_nonneg r
  have hx : ReachCost N x u e H := ⟨l,hL,hl0,by linarith⟩
  have hy : ReachCost N y v e H := ReachCost.rev ⟨r,hR,hr0,by linarith⟩
  exact ⟨⟨⟨l,hL,hl0,by linarith⟩,hc.rev.join hx (by linarith)⟩,
    hc.join hy (by linarith),ReachCost.rev ⟨r,hR,hr0,by linarith⟩⟩

end PathPrinting.Electrical
