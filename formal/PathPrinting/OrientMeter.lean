module

public import PathPrinting.OrientPath
public import PathPrinting.RemovedDrop
public import PathPrinting.RemovedSignal

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow Paid Balls

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {e : D.edgeSet} {N : Net V D.edgeSet}
  {H L : ℕ} {T η ζ Z : ℝ} {C : Dial V}

def points (u v : V) (b : Bool) : V × V := if b then (u,v) else (v,u)

def Directed (p : D.Walk x y) (u v : V) (b : Bool) :=
  ∃ k, AtStep p k (points u v b).1 (points u v b).2

theorem far_direction {H ε a b : ℝ} (ho : IsOrientation D N)
    (hp : p.IsPath) (he : e.val = s(u,v)) (adj : D.Adj u v) (hm : e.val ∈ p.edges)
    (h : FinalRead p e u H ε a b) (ha : a ≤ 5/12) (hu : x = u → b = 1) :
    Directed p u v (decide (5/12 < b)) := by
  by_cases hb : 5/12 < b
  · rw [decide_eq_true hb]
    exact step_of_subwalk (h.forward ho hp he adj ⟨ha,Or.inr hb⟩)
  rw [decide_eq_false hb]
  rcases occurs adj (he ▸ hm : s(u,v) ∈ p.edges) with hs|hs
  · have hn : x ≠ u := fun hxu => hb (by rw [hu hxu]; norm_num)
    obtain ⟨l,r,hl,_,h0,_,hc⟩ := sides ho hp he adj hs
    have := large_blocks ho hn h.pos h.error (h.tail ha hm hn) (le_of_not_gt hb) l hl h0
    linarith [h.length,energy_nonneg r]
  · exact step_of_subwalk hs

theorem close_direction {b c τ : ℝ} {a : V → ℝ} {g : D.edgeSet → ℝ}
    (ho : IsOrientation D N) (hp : p.IsPath) (he : e.val = s(u,v)) (adj : D.Adj u v)
    (hm : e.val ∈ p.edges) (hg : Deleted N x y e g a)
    (hZ : IsResistance D x y Z) (hgap : η*p.length < (p.length:ℝ)-Z)
    (hnear : ResistanceGE (D.deleteEdges {e.val}) x y ((1-ζ)*p.length))
    (hz : 2*ζ ≤ η) (hb : |b-(a x-a u)| ≤ τ) (hc : |c-(a x-a v)| ≤ τ)
    (ht : 2*τ ≤ (η-ζ)*p.length) :
    Directed p u v (decide (b < c)) := by
  rcases occurs adj (he ▸ hm : s(u,v) ∈ p.edges) with hs|hs
  · have := admitted_drop ho hZ.2.1.distinct hp he adj hs hg hZ hgap hnear hz
    rw [decide_eq_true (by linarith [(abs_le.mp hb).2,(abs_le.mp hc).1] : b < c)]
    exact step_of_subwalk hs
  · have := admitted_drop ho hZ.2.1.distinct hp (he.trans (Sym2.eq_swap ..))
      adj.symm hs hg hZ hgap hnear hz
    rw [decide_eq_false (by linarith [(abs_le.mp hb).1,(abs_le.mp hc).2] : ¬ b < c)]
    exact step_of_subwalk hs

namespace Dial

def compareEnds (C : Dial V) (D : SimpleGraph V) (x y u v : V) (H : ℕ) (e : D.edgeSet) :=
  (coordinate C.P C.c (16*H) C.i (D.deleteEdges {e.val}) x y u).seq fun a =>
    (coordinate C.P C.c (16*H) C.i (D.deleteEdges {e.val}) x y v).send fun b =>
      decide (a < b)

def orient (C : Dial V) (D : SimpleGraph V) (x y u v : V) (H : ℕ) (e : D.edgeSet) :=
  (C.P.shared C.c (4*H) C.i (D.deleteEdges {e.val}) x y).seq fun a =>
    if a ≤ 5/12 then
      (ratio C.P C.c H C.i (D.deleteEdges {e.val}) x u).send fun b => decide (5/12 < b)
    else C.compareEnds D x y u v H e

theorem compareEnds_meets (h : Tuned G x y C.c L C.P C.i T) (hd : D ≤ G)
    (hp : p.IsPath) (hin : Inside G x L p) (he : e.val = s(u,v)) (adj : D.Adj u v)
    (hm : e.val ∈ p.edges) (hl : p.length ≤ H) (hH : 1 ≤ H) (hL : 16*H ≤ L)
    (ho : IsOrientation D N) (hr : ReachCost N x y e (8*H))
    (hZ : IsResistance D x y Z) (hgap : η*p.length < (p.length:ℝ)-Z)
    (hnear : ResistanceGE (D.deleteEdges {e.val}) x y ((1-ζ)*p.length))
    (hz : 2*ζ ≤ η) (ht : 192*H*(5*C.P.θ) ≤ (η-ζ)*p.length) :
    Meets (C.compareEnds D x y u v H e) (Directed p u v) (6*T) (6*C.P.η) := by
  obtain ⟨F,a,hF,hb⟩ := hr.minimizer
  have hl' : (p.length:ℝ) ≤ H := Nat.cast_le.mpr hl
  have bounds : (ReachCost N x u e (9*H) ∧ ReachCost N y u e (9*H)) ∧
      (ReachCost N x v e (9*H) ∧ ReachCost N y v e (9*H)) := by
    rcases occurs adj (he ▸ hm : s(u,v) ∈ p.edges) with hs|hs
    · exact side_costs ho hp he adj hs hl' hr
    · exact (side_costs ho hp (he.trans (Sym2.eq_swap ..)) adj.symm hs hl' hr).symm
  have h16 : 1 ≤ 16*H := by omega
  have hu : (9:ℝ)*H ≤ ((16*H:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) H]
  have hF' : energy F ≤ ((16*H:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have hx := hin x p.start_mem_support
  have hy := hin y p.end_mem_support
  have hpin (w : V) (hw : w ∈ e.val) : ClockReuse.Ball G x w L :=
    hin _ (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e.val,hm,hw⟩))
  have read (w : V) (hw : w ∈ e.val)
      (hc : ReachCost N x w e (9*H) ∧ ReachCost N y w e (9*H)) :=
    h.removed_position hd h16 hL hx hy (hpin w hw) ho hF hF'
      (hc.1.weaken hu) (hc.2.weaken hu)
  rw [show 6*T = 3*T+3*T by ring,show 6*C.P.η = 3*C.P.η+3*C.P.η by ring]
  have := h.precision.risk
  apply (read u (by simp [he]) bounds.1).seq (by positivity)
  intro b hb'
  apply (read v (by simp [he]) bounds.2).send
  intro c hc
  apply close_direction ho hp he adj hm hF hZ hgap hnear hz hb' hc
  push_cast
  linarith

end Dial
end PathPrinting.Electrical
