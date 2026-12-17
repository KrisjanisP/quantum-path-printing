module

public import PathPrinting.LightData
public import PathPrinting.LightSelect

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Slots MeasureTheory Confidence Forest Balls Schedule

variable {V : Type} [Fintype V]

def selection (C : Dial V) (D : SimpleGraph V) (x y : V)
    (k n keep cost : ℕ) : Paid ((Fin n → Option D.edgeSet) × Finset ℕ × ℝ) :=
  (C.row D x y k n cost).seq fun d =>
    (scores C.P C.c C.i D k d).send fun a => (d, retain (batchStream d) n keep k a)

variable {G D : SimpleGraph V} {x y : V} {p : D.Walk x y}
  {C : Dial V} {R : Rules} {L k n kkeep : ℕ} {T μ δ r : ℝ}

theorem Installed.selection_meets (h : C.Installed G p R L T) (hp : Witness p μ)
    (hl : 0 < p.length) (hm : 0 < μ) (hf : R.Fit) (hq : R.q = quota μ R.γ)
    (hH : (p.length:ℝ) ≤ (2:ℝ)^k) (hu : (2:ℝ)^k ≤ 16*p.length/R.γ)
    (hc : 2^k ≤ L) (he : C.drawErr+5*C.P.θ ≤ R.q/16)
    (he' : C.drawErr+5*C.P.θ < 1/24) (hδ : 0 < δ) (hn : 1 ≤ R.q*n)
    (hlog : Real.log (4/δ) ≤ 2*(n:ℝ)*(R.q/16)^2)
    (hk : kkeep = ⌈R.q*n⌉₊) (hr : IsResistance D x y r) (cost : ℕ) :
    Paid.Meets (C.selection D x y k n kkeep cost)
      (fun d => Selected p (Search.net D) R.D R.ξ R.q r k n kkeep
        (batchStream d.1) d.2)
      ((n:ℝ)*cost + n*(((k:ℝ)+1)*T))
      (((k:ℝ)+2)*δ + n*(((k:ℝ)+1)*C.P.η)) := by
  unfold selection
  apply Paid.Meets.seq (h.pool hp hl hm hf hq hH hu hc he he' hδ hn hlog hk hr cost)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) h.clock.precision.risk.le))
  intro d hd
  apply (h.clock.scores h.sub h.inside hc d).send
  intro a ha
  apply hd.selected
  apply ha.enlarge
  have : 0 ≤ C.drawErr := by
    unfold drawErr
    have := h.clock.precision.pos
    positivity
  linarith

end PathPrinting.Electrical.Dial
