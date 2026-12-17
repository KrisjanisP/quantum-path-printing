module

public import PathPrinting.LightCall
public import PathPrinting.LightSpan

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph GraphFlow Balls Locality Slots Paid

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {o : G.Walk s t} {w : D.Walk x y}
  {A : Kit} {R : Rules} {M ε β μ : ℝ} {c : V → ℕ}

def fee (A : Kit) (R : Rules) (c : V → ℕ) {n : ℕ} (f : Span n → V → ℝ) :=
  Locality.allowance A.P.bits A.P.shots R.reach A.P.θ (weight c) f

/-- One profile family works simultaneously for the filtered intervals of
this optimum. The charge is indexed by the span, not by the deletion set. -/
def Reliable (A : Kit) (R : Rules) (c : V → ℕ) (o : G.Walk s t) (μ ε : ℝ)
    (f : Span o.length → V → ℝ) :=
  ∀ (D : SimpleGraph V) (hDG : D ≤ G) ⦃x y : V⦄ (w : D.Walk x y),
    Witness w μ → (w.mapLe hDG).IsSubwalk o → 0 < w.length →
    ∃ (I : Span o.length) (Z : ℝ), I.len = w.length ∧ o.getVert I.left = x ∧
      o.getVert I.right = y ∧ IsResistance D x y Z ∧
      Meets (A.assess G D c x y R)
        (fun z => A.Live G c w R (A.fee R c f I) z.1 ∧ Dial.Outcome w R Z z.2)
        (A.price (A.fee R c f I)) ε

namespace Fits
variable (h : A.Fits R M ε)
include h

theorem cap (hm : OnePin.mass (cut G s (weight c)) ≤ M) (hn : o.length ≤ A.b.n) :
    4*R.reach/A.P.θ * (o.length*OnePin.mass (cut G s (weight c))) ≤
      (Calibration.clock A.P.clocks)^2 := by
  have hr := h.fixed.fit.reach
  have hθ := h.precise.pos
  have hw : 0 ≤ OnePin.mass (cut G s (weight c)) :=
    Finset.sum_nonneg fun v _ => cut_nonneg G s _ (weight_nonneg _) v
  apply le_trans _ h.clock
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr hn) hm hw (by positivity)) (by positivity)) hθ.le

theorem reliable (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : R.γ ≤ β/(32+33*β)) (hm : 0 < μ) (hq : R.q = quota μ R.γ)
    (hc : Capacity G c) (hM : OnePin.mass (cut G s (weight c)) ≤ M)
    (ho : o.length = G.dist s t) (hn : o.length ≤ A.b.n)
    {f : Span o.length → V → ℝ} (hf : Profiles o R.reach (A.P.θ/4) R.γ f) :
    A.Reliable R c o μ ε f := by
  intro D hDG x y w hw hwo hl
  have hγ := h.fixed.fit.gamma
  have hu : 1 ≤ R.reach := by linarith [h.fixed.fit.reach]
  obtain ⟨I,hI,hx,hy,hx',hy'⟩ := true_span hDG hwo hl hu
  obtain ⟨r,hr,hlo,hhi⟩ := true_signal hDG p hP hb hp hγ hg ho hwo hl
  have hs := true_resists hDG p hP hb hp hγ hg o ho w w hw hwo hw.1
  obtain ⟨Z,hZ,_⟩ := hs w ⟨.nil,.nil,by simp⟩ hl
  have hwsize : w.length ≤ A.b.n := by
    rw [← hI]
    exact (Nat.sub_le _ _).trans (I.bound.trans hn)
  have ht : 0 ≤ A.fee R c f I := by unfold fee Locality.allowance Locality.rate; positivity
  have hc' : A.Local G c x y R w.length (A.fee R c f I) := by
    intro L hL hL'
    rw [← hI] at hL'
    exact tune_report h.precise hc hf I hu (by linarith [h.precise.pos])
      (by linarith) hL hL' hx' hy' (h.cap hM hn)
  exact ⟨I,Z,hI,hx,hy,hZ,h.assess_meets ht hc' hl hwsize hr hlo hhi hDG hw hs hm hq hZ⟩

end Fits
end PathPrinting.Electrical.Kit
