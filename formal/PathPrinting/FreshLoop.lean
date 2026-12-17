module

public import PathPrinting.GuardSight

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Confidence Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {L i : ℕ} {T B M Z : ℝ} {e : D.edgeSet}

def OnPath (C : Dial V) (p : D.Walk x y) (R : Rules) (L : ℕ) (u : V) (s : Frame V) :=
  ∃ l : D.Walk s.1.1 s.1.2, l.IsSubwalk p ∧ Nonempty (C.Seen l R L u l.length s.2)

def OnStep (C : Dial V) (p : D.Walk x y) (R : Rules) (L i : ℕ) (B : ℝ) (s : Frame V) :=
  ∃ (l : D.Walk s.1.1 s.1.2) (j : ℕ), Tracks p i B R.q l j ∧
    Nonempty (C.Seen l R L (p.getVert i) j s.2)

def overhead (C : Dial V) (R : Rules) (m n : ℕ) := C.readRisk +
  Nat.clog 2 (n+1)*(chargeBase R.γ (fractionFloor R.q) C.err (R.tail m)+C.readRisk)

def pathRisk (C : Dial V) (R : Rules) (m n : ℕ) :=
  C.overhead R m n + chargeSlope 1 R.γ (fractionFloor R.q)*(16/(15*(R.D₀/2)))

def stepRisk (C : Dial V) (R : Rules) (m n : ℕ) :=
  C.overhead R m n + chargeSlope R.ξ R.γ (fractionFloor R.q)*(16/(15*(R.D₀/2))) +
    chargeSlope 1 R.γ (fractionFloor R.q)*(16/(15*R.D))

private theorem cancel_scale {γ κ g t : ℝ} (hb : 0 < B) :
    chargeSlope (t*B) γ κ * (16/(15*(g*B))) = chargeSlope t γ κ * (16/(15*g)) := by
  unfold chargeSlope
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

namespace Installed
variable (h : C.Installed G p R L T) (hs : C.Precise R)
include h hs

theorem base_nonneg (m : ℕ) : 0 ≤ chargeBase R.γ (fractionFloor R.q) C.err (R.tail m) := by
  have := hs.fit.gamma
  have := hs.fit.fraction_pos
  have := hs.fit.tail_nonneg m
  have := h.err_nonneg
  unfold chargeBase
  positivity

theorem path_loop (hp : 0 < p.length) (hb : 1 ≤ B)
    (hr : IsResistance D x y Z) (hB : (p.length:ℝ)-Z ≤ B) (m n : ℕ) (hn : p.length ≤ n) (u : V) :
    miss (C.loop D R B m n x y u) (stopped (go R B) (C.OnPath p R L u) True) ≤
      C.pathRisk R m n := by
  have hg := hs.fit.gamma
  have hk := hs.fit.fraction_pos
  have hb' : 0 < B := by linarith
  have hl : 1 ≤ R.D₀*B/2 := by nlinarith [hs.fit.cutoff]
  have ha : 0 ≤ chargeSlope B R.γ (fractionFloor R.q) := by unfold chargeSlope; positivity
  apply (monitored_bound (C.survey D u) (go R B) (C.advance D R m)
    (spanSize D) (truePair p) (C.OnPath p R L u) True hl (by norm_num : (0:ℝ) < 1)
    ha (le_rfl : (0:ℝ) ≤ 0) (h.base_nonneg hs m) h.read_nonneg ?_ ?_ ?_ n (x,y)
    ⟨p,⟨.nil,.nil,by simp⟩,hp⟩ (Nat.cast_le.mpr (h.shortest.symm.trans_le hn))).trans
  · unfold pathRisk overhead
    have hc := cancel_scale (γ := R.γ) (κ := fractionFloor R.q) (g := R.D₀/2) (t := 1) hb'
    rw [one_mul,div_mul_eq_mul_div] at hc
    linarith
  · rintro s ⟨l,hl',hpos⟩
    exact (miss_mono (fun _ hz => ⟨l,hl',hz⟩)).trans (h.observed l hl' hpos u l.length)
  · rintro ⟨⟨a,b⟩,r⟩ ⟨l,hl',⟨A⟩⟩ ht
    exact A.floor h hs hl' hb (of_decide_eq_true ht)
  · rintro ⟨⟨a,b⟩,r⟩ ⟨l,hl',⟨A⟩⟩ ht
    simp only [zero_mul,ite_self,add_zero]
    exact A.wrong_step h hs hl' hb (of_decide_eq_true ht) hr hB m

theorem step_loop (hpr : Protected p (Search.net D) e R.D B R.ξ R.q M i) (hb : 1 ≤ B)
    (hr : IsResistance D x y Z) (hB : (p.length:ℝ)-Z ≤ B) (m n : ℕ) (hn : p.length ≤ n) :
    miss (C.loop D R B m n x y (p.getVert i)) (stopped (go R B) (C.OnStep p R L i B) False) ≤
      C.stepRisk R m n := by
  have hg := hs.fit.gamma
  have hk := hs.fit.fraction_pos
  have hd := hs.fit.distance
  have hx := hs.fit.loss
  have hb' : 0 < B := by linarith
  have hl : 1 ≤ R.D₀*B/2 := by nlinarith [hs.fit.cutoff]
  have ha : 0 ≤ chargeSlope (R.ξ*B) R.γ (fractionFloor R.q) := by unfold chargeSlope; positivity
  have hc : 0 ≤ chargeSlope B R.γ (fractionFloor R.q) := by unfold chargeSlope; positivity
  apply (monitored_bound (C.survey D (p.getVert i)) (go R B) (C.advance D R m)
    (spanSize D) (tracking p i B R.q) (C.OnStep p R L i B) False hl (mul_pos hd hb')
    ha hc (h.base_nonneg hs m) h.read_nonneg ?_ ?_ ?_ n (x,y)
    hpr.start (Nat.cast_le.mpr (h.shortest.symm.trans_le hn))).trans
  · unfold stepRisk overhead
    have h1 := cancel_scale (γ := R.γ) (κ := fractionFloor R.q) (g := R.D₀/2) (t := R.ξ) hb'
    have h2 := cancel_scale (γ := R.γ) (κ := fractionFloor R.q) (g := R.D) (t := 1) hb'
    rw [div_mul_eq_mul_div] at h1
    rw [one_mul] at h2
    linarith only [h1,h2]
  · rintro s ⟨l,j,ht⟩
    have hpos := (Nat.zero_le j).trans_lt ht.2.1.1
    exact (miss_mono (fun _ hz => ⟨l,j,ht,hz⟩)).trans (h.observed l ht.1 hpos (p.getVert i) j)
  · rintro ⟨⟨a,b⟩,r⟩ ⟨l,j,ht,⟨A⟩⟩ ha'
    exact A.floor h hs ht.1 hb (of_decide_eq_true ha')
  · rintro ⟨⟨a,b⟩,r⟩ ⟨l,j,ht,⟨A⟩⟩ ha'
    exact A.good_step h hs ht rfl hpr hb (of_decide_eq_true ha') hr hB m

end Installed
end PathPrinting.Electrical.Dial
