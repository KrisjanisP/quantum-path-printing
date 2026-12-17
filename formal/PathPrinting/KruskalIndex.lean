module

public import PathPrinting.KruskalCross
public import PathPrinting.CrossChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} {G D : SimpleGraph V} {key : Sym2 V → ℕ} {x y s t : V}
    {d L M n w : ℕ} {T : ℝ} {decode : ℕ → V × V} {f : V → ℝ}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}

theorem Jump.index {p : D.Walk x y} {R : V → Bool → Prop} {e : V × V}
    (h : Jump R p e) : ∃ k < p.length, p.getVert k = e.1 ∧ p.getVert (k+1) = e.2 := by
  obtain ⟨_,_,h,hs⟩ := h
  obtain ⟨i,j,hij,hj,hi,hj',hl⟩ := GraphFlow.subwalk_indices p _ hs
  simp at hl
  exact ⟨i,by omega,hi,by rwa [show i+1 = j by omega]⟩

theorem Jump.map {p : D.Walk x y} {R : V → Bool → Prop} {e : V × V}
    (h : Jump R p e) (hd : D ≤ G) : Jump R (p.mapLe hd) e := by
  obtain ⟨ha,hb,h,l,r,he⟩ := h
  refine ⟨ha,hb,hd h,l.mapLe hd,r.mapLe hd,?_⟩
  rw [he,Walk.mapLe_append,Walk.mapLe_append]
  rfl

theorem Jump.cross [Fintype V] {Q : G.Walk x y} {e : V × V} (h : Jump (Label f) Q e)
    (hq : Q.IsPath) (hl : Q.length ≤ L) :
    ∃ k < Q.length, Q.getVert k = e.1 ∧ Q.getVert (k+1) = e.2 ∧
      ∀ a b, a ≤ k → k < b → b ≤ Q.length → Stop G x y (Q.getVert a) L →
        Stop G x y (Q.getVert b) L → Crossing Q f L a k b := by
  obtain ⟨k,hk,h₁,h₂⟩ := h.index
  exact ⟨k,hk,h₁,h₂,fun _ _ ha hb hc => crossing_of_labels hq hl ha hb hc
    (h₁.symm ▸ h.1) (h₂.symm ▸ h.2.1)⟩

variable [Fintype V] [DecidableEq V]

/-- Probe prefixes in the retained graph but measure voltage in G. -/
def voltageStep (P : Settings) (c : V → ℕ) (L : ℕ) (i : Fin (P.clocks+1))
    (G D : SimpleGraph V) (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V)
    (n : ℕ) (x y : V) : Paid (V × V) :=
  findStep (pivot d decode (query P c L i D key)) (classify P c L i G x y) n x y

theorem voltageStep_meets {p : (tree D key).Walk x y} (hw : Bounded (core G s t) w)
    (hx : OnRoute G s t x) (hy : OnRoute G s t y) (hne : x ≠ y)
    (h : Tuned G x y c M P i T) (hf : Potential G x y f) (hd : D ≤ G)
    (hc : Fits D key d decode) (hh : 1 ≤ L) (hm : L ≤ M) (he : 5*P.θ < 1/24)
    (hθ : ((w:ℝ)+1)*(400*L*P.θ) ≤ G.dist x y)
    (hp : p.IsPath) (hl : p.length ≤ L) (hn : Depth key n p) :
    Meets (voltageStep P c L i G D key d decode n x y)
      (Jump (Label f) (p.mapLe ((tree_le D key).trans hd)))
      (n*((d:ℝ)+5)*T) (n*((d:ℝ)+5)*P.η) := by
  have hg := (tree_le D key).trans hd
  have hr := prepared h hd hc hh hm he hp hl (inside_walk hg p (hl.trans hm)) hn
  have ht := h.nonneg
  have hη := h.precision.risk
  have hs : ∀ z ∈ p.support, Meets (classify P c L i G x y z) (Label f z) (2*T) (2*P.η) := by
    intro z hz
    apply hw.classify hx hy hne h hf hh hm hθ (hp.mapLe hg)
    · simpa only [Walk.length_mapLe] using hl
    · simpa only [Walk.support_mapLe_eq_support] using hz
  have ha : Label f x true := by simp [Label,hf.left]; norm_num
  have hb : Label f y false := by simp [Label,hf.right]; norm_num
  exact (findStep_meets (by positivity) (by positivity) (by positivity) (by positivity)
    hr hne ha hb hs).weaken (fun _ hz => hz.map hg) (by linarith) (by linarith)

end PathPrinting.Blocks.Kruskal
