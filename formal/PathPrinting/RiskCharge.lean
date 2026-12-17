module

public import PathPrinting.PrintProof

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow

theorem Invoice.single {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
    (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ) (hd : 0 < D.dist x y) :
    C.Invoice G c a D x y (C.charge G c a D x y) := by
  have hr := reserve_nonneg (dist_ne_zero_iff_ne_and_reachable.mp hd.ne').2
  refine ⟨.stop true,.stop (C.mark D x y),?_,?_,?_⟩
  · intro _
    exact ⟨hd,by simpa only [Visit.heavy,zero_mul,Visit.loss] using hr⟩
  · intro hm
    exact ⟨hd,marked_iff.mp hm⟩
  · simp only [charge,extra,Prefix.bill,ite_true,le_refl]

def weightFee (C : Scheme) := 1+(C.A.b.drawPrice:ℝ)+C.A.b.runPrice+C.fee

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ : ℝ} {C : Scheme}

namespace Sound
variable (h : C.Sound p c β μ a M δ)
include h

theorem weight_le : C.weightFee ≤ C.light := by
  have hc : 1 ≤ (C.A.b.count:ℝ) := by
    have hn : 1 ≤ C.A.b.count := by
      by_contra! hsmall
      have he : C.A.b.count = 0 := by omega
      have hh := h.fit.count
      norm_num [he] at hh
    exact_mod_cast hn
  have hr : 1 ≤ (C.A.b.repeats:ℝ) := by exact_mod_cast h.fit.repeats
  have ht := Ten.rate_nonneg C.A.P
  have htime : (C.A.b.runPrice:ℝ) ≤ C.A.b.time (Ten.rate C.A.P) := by
    unfold Batch.time
    exact (le_mul_of_one_le_left (by positivity) hr).trans
      (le_add_of_nonneg_right (by positivity))
  have hdraw : (C.A.b.drawPrice:ℝ) ≤ C.A.b.count * C.A.b.drawPrice :=
    le_mul_of_one_le_left (by positivity) hc
  have hrun : (C.A.b.runPrice:ℝ) ≤ C.A.b.count * (2*C.A.b.time (Ten.rate C.A.P)) := by
    have hb : 0 ≤ C.A.b.time (Ten.rate C.A.P) := (Nat.cast_nonneg _).trans htime
    exact htime.trans ((le_mul_of_one_le_left hb (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) hc))
  have hinspect : (C.A.b.drawPrice:ℝ) + C.A.b.runPrice ≤ C.A.inspectPrice (Ten.rate C.A.P) := by
    unfold Kit.inspectPrice Kit.screenPrice Kit.price Dial.rowTime Dial.lightTime
    calc
      _ ≤ C.A.b.count * C.A.b.drawPrice +
          C.A.b.count * (2*C.A.b.time (Ten.rate C.A.P)) := add_le_add hdraw hrun
      _ ≤ _ := by
        have hpre : 0 ≤ (((C.A.P.levels:ℝ)+1)*Ten.rate C.A.P + Ten.rate C.A.P) := by
          positivity
        have hlight : 0 ≤ (C.A.b.count:ℝ)*(((C.A.b.K:ℝ)+1)*Ten.rate C.A.P) := by
          positivity
        have hrow : 0 ≤ 2*((C.A.b.count:ℝ)*C.A.b.drawPrice +
            C.A.b.count*Ten.rate C.A.P) := by positivity
        have hjudge : 0 ≤ (C.A.b.count:ℝ)*(9*Ten.rate C.A.P) := by positivity
        linarith only [hpre,hlight,hrow,hjudge]
  unfold weightFee light Kit.multiplier
  linarith only [hinspect]

theorem charge_floor (hw : TrueCall G s t w μ) (hl : 0 < w.length) :
    C.weightFee + C.A.b.count*(C.B*C.extra G c a D x y + C.B*C.extra G c a D x y) ≤
      C.charge G c a D x y := by
  unfold charge
  refine add_le_add (h.weight_le.trans ?_) ?_
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (h.ordinary_one hw hl) C.light_nonneg
  · have he := h.extra_nonneg hw hl
    unfold heavy Kit.nested
    calc
      _ = ((C.A.b.count:ℝ)*(C.B+C.B))*C.extra G c a D x y := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ he
        exact (mul_le_mul_of_nonneg_left (by linarith :
          C.B+C.B ≤ (C.B+4)+(C.B+4)) (Nat.cast_nonneg C.A.b.count)).trans
          (le_add_of_nonneg_left (Ten.overhead_nonneg C.P))

end Sound
end PathPrinting.Electrical.Scheme
