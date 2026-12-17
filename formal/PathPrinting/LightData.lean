module

public import PathPrinting.StageSamples
public import PathPrinting.SurveyRead
public import PathPrinting.RetainedScore

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Slots MeasureTheory Confidence Forest Balls Schedule

local instance poolOption {E : Type} : MeasurableSpace (Option E) := ⊤

variable {V : Type} [Fintype V]

def row (C : Dial V) (D : SimpleGraph V) (x y : V) (k n cost : ℕ) :
    Paid (Fin n → Option D.edgeSet) :=
  chargedRow (bandEdges C.P C.c (2^k) C.i D x y).toMeasure n cost

variable {G D : SimpleGraph V} {x y : V} {p : D.Walk x y}
  {C : Dial V} {R : Rules} {L k n kkeep : ℕ} {T μ δ r : ℝ}

theorem Installed.pool (h : C.Installed G p R L T) (hp : Witness p μ)
    (hl : 0 < p.length) (hm : 0 < μ) (hf : R.Fit) (hq : R.q = quota μ R.γ)
    (hH : (p.length:ℝ) ≤ (2:ℝ)^k) (hu : (2:ℝ)^k ≤ 16*p.length/R.γ)
    (hc : 2^k ≤ L) (he : C.drawErr+5*C.P.θ ≤ R.q/16)
    (he' : C.drawErr+5*C.P.θ < 1/24) (hδ : 0 < δ) (hn : 1 ≤ R.q*n)
    (hlog : Real.log (4/δ) ≤ 2*(n:ℝ)*(R.q/16)^2)
    (hk : kkeep = ⌈R.q*n⌉₊) (hr : IsResistance D x y r) (cost : ℕ) :
    Paid.Meets (C.row D x y k n cost)
      (fun d => Pool p (Search.net D) R.D R.ξ R.q r
        (C.drawErr+5*C.P.θ) k n kkeep (batchStream d))
      ((n:ℝ)*cost) (((k:ℝ)+2)*δ) := by
  have hh : 1 ≤ 2^k := Nat.one_le_pow _ _ (by omega)
  have herr := h.clock.draw h.sub hh hc (h.inside _ p.start_mem_support)
    (h.inside _ p.end_mem_support)
  have heq : C.drawErr ≤ C.drawErr + 5*C.P.θ := by
    have := h.clock.precision.pos
    linarith
  have hs := sample_pool (pair D C.c x y (2^k)) (Search.net_ok D) hp hl hm
    hf.gamma hf.distance.le hf.loss hH hu (tick C.i) C.P.bits (tick_ge _)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.clock.capacity.valid h.sub x y hh)
    (weight_nonneg _)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat, drawErr] using herr.trans heq)
    (by simpa only [← hq] using he) he' hδ
    (by simpa only [← hq] using hn) (by simpa only [← hq] using hlog)
    (by simpa only [← hq] using hk) hr cost
  simpa [row, bandEdges, pair, terminalLayout, Layout.layout, Nat.cast_pow, ← hq] using hs

end PathPrinting.Electrical.Dial
