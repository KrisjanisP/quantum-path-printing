module

public import PathPrinting.SurveyRead
public import PathPrinting.LightKnobs

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Forest

def Rules.tail (R : Rules) (m : ℕ) := (1-passageRate R.γ R.d)^(m+1)

theorem Rules.Fit.tail_nonneg {R : Rules} (h : R.Fit) (m : ℕ) : 0 ≤ R.tail m :=
  pow_nonneg (by nlinarith [h.cap] : 0 ≤ 1-passageRate R.γ R.d) _

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u a b : V}
  {p : D.Walk x y} {l : D.Walk a b} {C : Dial V} {R : Rules}
  {L j : ℕ} {T B w : ℝ} {r : Reading}

namespace Dial

structure Precise (C : Dial V) (R : Rules) : Prop where
  fit : R.Fit
  angle : 6*(16/R.γ)*(5*C.P.θ) ≤ R.d/8
  mass : C.err ≤ passageRate R.γ R.d

namespace Seen
variable (A : C.Seen l R L u j r) (h : C.Installed G p R L T) (hs : C.Precise R)
include A h hs

theorem tolerance_le : C.tolerance r.H ≤ R.d*l.length/8 := by
  have ht := h.clock.precision.pos
  have hh : (r.H:ℝ) ≤ 16/R.γ*l.length := by rw [div_mul_eq_mul_div]; exact A.high
  unfold tolerance
  linarith only [mul_le_mul_of_nonneg_right hh ht.le,
    mul_le_mul_of_nonneg_right hs.angle (Nat.cast_nonneg l.length)]

theorem accurate : energy A.F/2 ≤ r.hat ∧ r.hat ≤ 2*l.length := by
  have hf : fractionFloor R.q ≤ 1 := by unfold fractionFloor; linarith [hs.fit.small]
  have hd := hs.fit.depth.2.trans (mul_le_of_le_one_left hs.fit.gamma.le hf)
  have ht := A.tolerance_le h hs
  have hg := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg l.length)
  have ha := abs_le.mp A.span
  constructor <;> linarith [A.lower,A.upper]

theorem running (hb : 1 ≤ B) (ha : R.D₀*B < r.hat) :
    R.D₀*B/2 ≤ (l.length:ℝ) ∧ fractionFloor R.q*energy A.F ≤ turn R.q/128*r.hat ∧
    100*B ≤ turn R.q/128*r.hat ∧ 64 ≤ turn R.q/128*r.hat ∧
    R.d*l.length ≤ turn R.q/128*r.hat := by
  have hh := A.accurate h hs
  have hpos := hs.fit.pos
  have hk : 0 < turn R.q/128 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hh.1 hk.le
  have h2 := mul_le_mul_of_nonneg_right hs.fit.start (show 0 ≤ B by linarith)
  have h3 := mul_le_mul_of_nonneg_left ha.le hk.le
  have hw : fractionFloor R.q*energy A.F ≤ turn R.q/128*r.hat := by
    unfold fractionFloor
    linarith
  refine ⟨by linarith,hw,by linarith,by linarith,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right hs.fit.depth.2 (Nat.cast_nonneg _))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left A.lower hs.fit.fraction_pos.le).trans hw

theorem closing (hb : R.B₀ ≤ B) (ha : R.a*B ≤ r.hat) (hd : r.hat ≤ R.D₀*B) :
    64 ≤ R.b*B ∧ 128*(R.b*B) ≤ turn R.q*r.hat ∧ R.d*l.length ≤ R.b*B :=
  final_width hs.fit.pos hs.fit.band (by linarith [hs.fit.cutoff] : 0 < R.D₀)
    hb hs.fit.wide rfl ha hd (A.accurate h hs).1 A.lower

theorem controlled (hw : 64 ≤ w) (hc : 128*w ≤ turn R.q*r.hat)
    (hd : R.d*l.length ≤ w) (m : ℕ) :
    C.tolerance r.H ≤ w/8 ∧ C.err ≤ hitRate R.γ w l.length ∧
      (1-hitRate R.γ w l.length)^(m+1) ≤ R.tail m := by
  have hn : (0:ℝ) < l.length := by exact_mod_cast A.positive
  have hhat : 0 ≤ r.hat := nonneg_of_mul_nonneg_right (by linarith) hs.fit.pos
  have ht := mul_le_of_le_one_left hhat (show turn R.q ≤ 1 by linarith [hs.fit.small])
  have hu : w ≤ (l.length:ℝ) := by linarith [(A.accurate h hs).2]
  obtain ⟨hl,hh⟩ := hs.fit.hits hn hd hu
  exact ⟨by linarith [A.tolerance_le h hs], hs.mass.trans hl,
    pow_le_pow_left₀ (sub_nonneg.mpr hh) (sub_le_sub_left hl 1) _⟩

/-- Convert an observed guard and the width computed from it into
the certificate used by the first-return proof. -/
def sight (A : C.Seen l R L u j r) (h : C.Installed G p R L T) (hs : C.Precise R)
    (hl : l.IsSubwalk p) (hw : 64 ≤ w) (hc : 128*w ≤ turn R.q*r.hat)
    (hd : R.d*l.length ≤ w) (m : ℕ) :
    Sight l (Search.net D) Unit R.q R.γ C.drawErr (3*C.P.η) (R.tail m) where
  F := A.F
  f := A.f
  T := meter C.P C.c r.H C.i D a b
  μ := bandEdges C.P C.c r.H C.i D a b
  w := w
  z := r.z
  hat := r.hat
  m := m+1
  start := ()
  next := fun _ => ()
  bracket := h.clock.bracket h.sub A.cap (h.inside.sub hl)
    (length_eq_dist_of_subwalk h.shortest hl) A.positive A.electric A.potential hs.fit.gamma
    A.low A.high (A.controlled h hs hw hc hd m).1 le_rfl
  lower := A.lower
  wide := hw
  room := hc
  resistance := A.span.trans (A.controlled h hs hw hc hd m).1
  precision := (A.controlled h hs hw hc hd m).2.1
  exhaust := (A.controlled h hs hw hc hd m).2.2

end Seen
end Dial
end PathPrinting.Electrical
