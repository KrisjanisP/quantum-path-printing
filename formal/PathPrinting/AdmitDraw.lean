module

public import PathPrinting.LightStage
public import PathPrinting.AdmitFresh

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Slots MeasureTheory Confidence Forest Balls Schedule

local instance countOption {E : Type} : MeasurableSpace (Option E) := ⊤

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V} {p : D.Walk x y}
  {C : Dial V} {R : Rules} {b : Batch} {L : ℕ} {T μ δ : ℝ}

abbrev law (C : Dial V) (D : SimpleGraph V) (x y : V) (b : Batch) :=
  (bandEdges C.P C.c (2^b.K) C.i D x y).toMeasure

theorem Installed.counts (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)
    (hp : Witness p μ) (hm : 0 < μ) (hq : R.q = quota μ R.γ) :
    Paid.Meets (C.row D x y b.K b.count b.drawPrice)
      (fun d => Counts p R.q b.count (b.keep R) (batchStream d)) ((b.count:ℝ)*b.drawPrice) δ := by
  have hh : 1 ≤ 2^b.K := Nat.one_le_pow _ _ (by decide)
  have herr := h.clock.draw h.sub hh hc.scale (h.inside _ p.start_mem_support)
    (h.inside _ p.end_mem_support)
  have hH : (p.length:ℝ) ≤ (2:ℝ)^b.K := by exact_mod_cast hc.main
  have he : C.drawErr ≤ quota μ R.γ/16 := by
    rw [← hq]
    linarith [hc.edge,h.clock.precision.pos]
  have hs := sample_batch (pair D C.c x y (2^b.K)) (Search.net_ok D) hp hc.positive hm
    hc.budget.precise.fit.gamma hH hc.upper (tick C.i) C.P.bits (tick_ge _)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.clock.capacity.valid h.sub x y hh)
    (weight_nonneg _)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat,drawErr] using herr)
    he hc.risk (by simpa only [← hq] using hc.count)
    (by simpa only [← hq] using hc.batch_log)
    (show b.keep R = ⌈quota μ R.γ*b.count⌉₊ by rw [Batch.keep,hq])
  apply chargedRow_meets
  have hv : (Measure.infinitePi (fun _ : ℕ => C.law D x y b)).real
      {ω | ¬ Counts p R.q b.count (b.keep R) ω} ≤ δ := by
    simpa [law,bandEdges,pair,terminalLayout,Layout.layout,Nat.cast_pow,← hq] using hs
  apply (measureReal_mono ?_).trans hv
  intro ω hbad hgood
  apply hbad
  simpa only [Counts,prefix_occurrences] using hgood

end PathPrinting.Electrical.Dial
