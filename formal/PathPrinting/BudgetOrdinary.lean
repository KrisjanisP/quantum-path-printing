module

public import PathPrinting.BudgetGauge

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Paid.Ensures.meets {A : Type} {p : Paid A} {P : A → ℝ → Prop}
    {Q : A → Prop} {T δ : ℝ} (h : p.Ensures P δ)
    (hs : ∀ a t, P a t → Q a ∧ t ≤ T) : p.Meets Q T δ :=
  h.weaken (R := fun a t => Q a ∧ t ≤ T) hs le_rfl

namespace Electrical.Ten
open SimpleGraph Slots Schedule Balls Forest Paid GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s x y : V}
  {c : V → ℕ} {L d : ℕ} {U M ε : ℝ} {P : Settings} {A : Kit} {R : Rules}

/-- Even the preliminary clocks, whose scale may be smaller than the
distance, obey the same upper envelope. Only an upper estimate is used. -/
theorem Calibrated.bound {z : Fin (P.clocks+1) × ℝ} {t : ℝ}
    (h : Calibrated P G c x y L z t) (hu : 1 ≤ U) (hl : (L:ℝ) ≤ U*d) :
    t ≤ rate P * gauge G c x y d U P.θ := by
  obtain ⟨hz,_,ht,est,hi,ha⟩ := h
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (rate_nonneg _)
  have hp := hz.precision
  have hL := hz.scale
  apply gauge_dominates hu hp.pos
  intro f hx hy hf
  have hh : PathEnergy.energy G f ≤ P.θ/(4*L) :=
    hf.trans (div_le_div_of_nonneg_left hp.pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hl (by norm_num)))
  rw [mul_pow,Real.sq_sqrt hp.pos.le,mul_assoc (16:ℝ) U]
  exact (clock_upper hz.capacity hL hp hi ha f hx hy hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by norm_num)) (OnePin.norm_nonneg _ _ (weight_nonneg _)))

theorem ordinary (ha : A.Fits R M ε) (hc : Capacity G c)
    (hx : G.Reachable s x) (hy : G.Reachable s y)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M) (hn : d ≤ A.b.n) :
    A.Local G c x y R d (rate A.P * gauge G c x y d R.reach A.P.θ) := by
  intro L hL hl
  have hu : 1 ≤ R.reach := by linarith [ha.fixed.fit.reach]
  have hw : 0 ≤ OnePin.mass (cut G s (weight c)) :=
    Finset.sum_nonneg fun v _ => cut_nonneg G s _ (weight_nonneg _) v
  have hcap : 4*L*OnePin.mass (cut G s (weight c)) ≤ A.P.θ*(Calibration.clock A.P.clocks)^2 := by
    rw [mul_comm A.P.θ]
    apply le_trans _ ((div_le_iff₀ ha.precise.pos).mp ha.clock)
    have := zero_lt_one.trans_le hu
    calc
      _ ≤ 4*(R.reach*d)*OnePin.mass (cut G s (weight c)) := by gcongr
      _ = 4*R.reach*(d*OnePin.mass (cut G s (weight c))) := by ring
      _ ≤ _ := by gcongr
  apply (calibrate_ok ha.precise hc hx hy hL hcap).meets
  intro z t ht
  have hb := ht.bound hu hl
  exact ⟨⟨{ht.1 with work := ht.1.work.trans hb},ht.2.1⟩,hb⟩

end Electrical.Ten
end PathPrinting
