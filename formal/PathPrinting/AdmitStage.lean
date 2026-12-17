module

public import PathPrinting.AdmitHit
public import PathPrinting.AdmitDraw
public import PathPrinting.LightTune

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Paid MeasureTheory

local instance stageMeas {E : Type} : MeasurableSpace (Option E) := ⊤

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {b : Batch} {L : ℕ} {T μ δ ζ : ℝ}

def cut (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (b : Batch) :=
  (C.row D x y b.K b.count b.drawPrice).seq fun d =>
    (C.probeRow D x y (2^b.K) d).send (rankAt (live (batchStream d) b.count) (b.keep R))

def filterRow (C : Dial V) (D : SimpleGraph V) (x y : V) (b : Batch) (w : ℝ) :=
  (C.row D x y b.K b.count b.drawPrice).seq fun d =>
    (C.probeRow D x y (2^b.K) d).send (contenders d w (5*C.P.θ))

/-- A missing rank aborts with an empty row. Only the threshold is
passed from the first row to the second. -/
def admission (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (b : Batch) :
    Paid (Fin b.count → Option D.edgeSet) :=
  (C.cut D x y R b).seq fun
    | none => ret (fun _ => none)
    | some w => C.filterRow D x y b w

def rowTime (b : Batch) (T : ℝ) := (b.count:ℝ)*b.drawPrice + b.count*T
def rowRisk (C : Dial V) (b : Batch) (δ : ℝ) := δ+δ + b.count*C.P.η

namespace Installed
variable (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)

include h hc in
theorem distinct : x ≠ y := by
  intro he
  subst y
  have hl := hc.positive
  rw [h.shortest,SimpleGraph.dist_self] at hl
  omega

omit [Fintype V] in
include hc in
theorem single_log : Real.log (2/δ) ≤ 2*(b.count:ℝ)*(R.q/16)^2 :=
  (Real.log_le_log (div_pos (by norm_num) hc.risk)
    (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hc.risk.le)).trans hc.batch_log

include h hc

theorem cut_meets (hp : Witness p μ) (hm : 0 < μ) (hq : R.q = quota μ R.γ) :
    Meets (C.cut D x y R b)
      (CutOK p ((2^b.K:ℕ):ℝ) R.q (5*C.P.θ) (C.law D x y b))
      (rowTime b T) (C.rowRisk b δ) := by
  have hq' := hc.budget.precise.fit.quota_pos
  have ht := tail_row (C.law D x y b) (deletionScore D x y (2^b.K:ℕ))
    hq' hc.risk hc.count (single_log hc) (show b.keep R = ⌈R.q*b.count⌉₊ from rfl) b.drawPrice
  have := h.clock.precision.risk
  apply ((h.counts hc hp hm hq).also ht).seq (by positivity : 0 ≤ b.count*C.P.η)
  rintro d ⟨hd,hbad⟩
  apply (h.probe_meets (Nat.one_le_pow _ _ (by decide)) hc.scale d).send
  exact fun _ ha => rank_cut (h.distinct hc) hc.positive (by positivity) hd hbad ha

theorem filter_meets (hp : Witness p μ) (hm : 0 < μ) (hq : R.q = quota μ R.γ)
    (hz : 0 < ζ) (hz' : ζ < 1) (he : 4*(5*C.P.θ) < R.γ*ζ/64)
    {w : ℝ} (hw : CutOK p ((2^b.K:ℕ):ℝ) R.q (5*C.P.θ) (C.law D x y b) (some w)) :
    Meets (C.filterRow D x y b w) (Admitted p R.q ζ) (rowTime b T) (C.rowRisk b δ) := by
  obtain ⟨hw,v,hv,hprob⟩ := hw
  have hf := hc.budget.precise.fit
  have ht := fresh_row (C.law D x y b) _ hf.quota_pos hc.risk hc.count
    (single_log hc) (show b.keep R = ⌈R.q*b.count⌉₊ from rfl) hprob b.drawPrice
  have := h.clock.precision.risk
  apply ((h.counts hc hp hm hq).also ht).seq (by positivity : 0 ≤ b.count*C.P.η)
  rintro d ⟨hd,hh⟩
  apply (h.probe_meets (Nat.one_le_pow _ _ (by decide)) hc.scale d).send
  exact fun _ ha => contenders_ok (h.distinct hc) hc.positive hf.gamma hz hz'
    (Nat.cast_le.mpr hc.main) (by exact_mod_cast hc.upper) he hw hv hd hh ha

/-- Joint event for two fresh rows, including accuracy on non-witness
edges. Safe orientation is a separate test. -/
theorem admission_meets (hp : Witness p μ) (hm : 0 < μ) (hq : R.q = quota μ R.γ)
    (hz : 0 < ζ) (hz' : ζ < 1) (he : 4*(5*C.P.θ) < R.γ*ζ/64) :
    Meets (C.admission D x y R b) (Admitted p R.q ζ) (2*rowTime b T) (2*C.rowRisk b δ) := by
  have hu : 0 ≤ C.rowRisk b δ := by
    have := h.clock.precision.risk
    have := hc.risk
    unfold rowRisk
    positivity
  rw [two_mul,two_mul]
  apply (h.cut_meets hc hp hm hq).seq hu
  rintro (_|w) hw
  · exact False.elim hw
  · exact h.filter_meets hc hp hm hq hz hz' he hw

end Installed
end PathPrinting.Electrical.Dial
