module

public import PathPrinting.LightBudget
public import PathPrinting.LightPass

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Confidence Forest Paid

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {b : Batch} {L : ℕ}
  {T B Z δ : ℝ} {e : D.edgeSet}

def exam (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (B : ℝ) (b : Batch)
    (e : D.edgeSet) (u v : V) : Paid (Option (V × V)) :=
  (amplify (C.test D R B b.m b.n x y e u) b.repeats b.runPrice R.rate).seq fun a =>
    if a then
      (screening C.P C.c (2^b.K) C.i D x y u v (margin R.q R.γ)).send fun f =>
        if f then some (u,v) else none
    else ret none

namespace Installed
variable (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)
include h hc

theorem amplified (hr : IsResistance D x y Z) (hB : max 1 ((p.length:ℝ)-Z) ≤ B)
    (he : e.val = s(u,v)) (adj : D.Adj u v) :
    Meets (amplify (C.test D R B b.m b.n x y e u) b.repeats b.runPrice R.rate)
      (fun a => (a = true → adj.toWalk.IsSubwalk p) ∧ (need p R B b e u v → a = true))
      ((b.repeats:ℝ)*b.runPrice) δ := by
  have hf := hc.budget.precise.fit
  obtain ⟨h1,hgap⟩ := max_le_iff.mp hB
  apply (amplify_meets _ _ _ _ δ hf.rate_pos hc.repeats hc.risk hc.run_log).weaken
    _ le_rfl le_rfl
  rintro a ⟨hw,hg⟩
  constructor
  · intro ha
    by_contra hn
    have := hw (h.rejects hc.budget hc.positive h1 hr hgap hc.size he adj hn)
    simp [ha] at this
  · rintro ⟨i,hpr,hi⟩
    apply hg
    rw [← hi.2.1]
    exact h.accepts hc.budget hpr h1 hr hgap hc.size

theorem exam_meets (hr : IsResistance D x y Z) (hB : max 1 ((p.length:ℝ)-Z) ≤ B)
    (he : e.val = s(u,v)) (adj : D.Adj u v) :
    Meets (C.exam D x y R B b e u v) (Answered (Forward p R) (need p R B b e u v))
      (b.time T) (C.allowance δ) := by
  have hη := h.clock.precision.risk
  apply (h.amplified hc hr hB he adj).seq (by positivity : 0 ≤ 2*C.P.η)
  rintro a ⟨hw,hg⟩
  cases a with
  | false =>
    have hn : ¬ need p R B b e u v := fun h' => Bool.false_ne_true (hg h')
    exact ret_meets hn (mul_nonneg (by norm_num) h.clock.nonneg) (by positivity)
  | true =>
    simp only [ite_true]
    have hi : ∃ i, AtStep p i u v ∧ (need p R B b e u v → Central p R.q i) := by
      by_cases hneed : need p R B b e u v
      · obtain ⟨i,hpr,hi⟩ := hneed
        exact ⟨i,hi,fun _ => hpr.1⟩
      obtain ⟨i,j,hij,hj,hi,hj',hl⟩ := subwalk_indices p adj.toWalk (hw rfl)
      rw [Adj.length_toWalk] at hl
      exact ⟨i,⟨by omega,hi,by rwa [← show j = i+1 by omega]⟩,fun h' => (hneed h').elim⟩
    obtain ⟨i,⟨hi,rfl,rfl⟩,hcentral⟩ := hi
    have hf := hc.budget.precise.fit
    have hq : 0 < R.q := by have ht := hf.pos; unfold turn at ht; linarith
    have hhi : ((2^b.K : ℕ):ℝ) ≤ 16*p.length/R.γ := by exact_mod_cast hc.upper
    apply (h.clock.screening h.sub h.shortest h.inside h.resists hq hf.gamma hi
      hc.main hhi hc.scale hc.angle).send
    rintro f ⟨h1,h2⟩
    cases f with
    | false => exact fun hh => Bool.false_ne_true (h1 (hcentral hh))
    | true => exact ⟨i,⟨hi,rfl,rfl⟩,h2 rfl⟩

end Installed
end PathPrinting.Electrical.Dial
