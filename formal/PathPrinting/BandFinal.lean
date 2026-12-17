module

public import PathPrinting.BandJump

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow Confidence BandTest
open scoped GraphFlow

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {T : BandTest V S}
  {F : G.edgeSet → ℝ} {f : V → ℝ} {μ : PMF (Option G.edgeSet)}
  {z w γ ε η t hat lo u : ℝ} {i j : ℕ}

def passageRate (γ u : ℝ) := γ/4096*u^2

/-- In the last jump, use just the event of landing in the designated
crossing on the first attempt. No small deficit assumption. -/
theorem Bracket.immediate (h : Bracket p N F f T μ w γ ε η)
    (q : Passage (voltage p f) p.length (energy F) lo w i j)
    (hp : 0 ≤ u) (hw : u*p.length ≤ w) (he : ε+η ≤ passageRate γ u)
    (m : ℕ) (s : S) :
    passageRate γ u ≤ chance (T.select N μ lo w (m+1) s) (some '' zone N p i j) := by
  have hn := h.samples.pos
  have hg := h.samples.rate
  have hj : (j:ℝ)-i ≤ p.length := (sub_le_self _ (Nat.cast_nonneg _)).trans
    (Nat.cast_le.mpr q.stop)
  have hw' : 0 ≤ u*p.length := by positivity
  apply le_trans _ (firstReturn_immediate _ _ m s)
  apply le_trans _ (h.zone_lower q (hw'.trans hw) hn hj s)
  have hL : 4*passageRate γ u ≤ γ*w^2/(1024*p.length*p.length) := by
    apply (le_div_iff₀ (by positivity : 0 < (1024:ℝ)*p.length*p.length)).mpr
    unfold passageRate
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw' hw 2) hg.le]
  have : 0 ≤ passageRate γ u := by unfold passageRate; positivity
  linarith

theorem Bracket.final_jump (h : Bracket p N F f T μ w γ ε η)
    (hw : 64 ≤ w) (hs : 128*w ≤ t*hat) (hr : |hat-energy F| ≤ w/8)
    (hl : t*hat ≤ z) (hu : z ≤ (1-t)*hat) (hp : 0 ≤ u) (hm : u*p.length ≤ w)
    (he : ε+η ≤ passageRate γ u) (m : ℕ) (s : S) (next : V → S) :
    (passageRate γ u)^2 ≤ chance (T.jump N μ z w (m+1) s next)
      (some '' {ab | Ordered p ab.1 ab.2}) := by
  obtain ⟨hl',hu'⟩ := steering_internal hw hs hr hl hu
  obtain ⟨i,j,q⟩ := h.profile.passage hl'
  obtain ⟨k,l,q'⟩ := h.profile.passage hu'
  have hjk := q.before q' (by linarith) (by linarith)
  have hg := h.samples.rate
  have ha : 0 ≤ passageRate γ u := by unfold passageRate; positivity
  apply T.jump_lower N μ z w (m+1) s next _ _ (Ordered p) (fun _ _ h => h.1) ha
    (h.immediate q hp hm he m s) (h.immediate q' hp hm he m)
  rintro a ⟨_,i',_,hij,hai⟩ b ⟨_,j',hkj,hjl,hbj⟩
  unfold vertex
  rw [hai,hbj]
  exact ordered_of_lt h.shortest (hij.trans_lt (hjk.trans_le hkj)) (hjl.trans q'.stop)

end PathPrinting.Electrical
