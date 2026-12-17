module

public import PathPrinting.FreshRun
public import PathPrinting.LightBalance
public import PathPrinting.LightLimit

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Forest

/-- K is the main *exponent*, giving H = 2^K. There are m+1 attempts
per band. The two tariffs are accounting parameters, not gate bounds. -/
structure Batch where
  K : ℕ
  count : ℕ
  m : ℕ
  n : ℕ
  repeats : ℕ
  drawPrice : ℕ
  runPrice : ℕ

def Batch.keep (b : Batch) (R : Rules) := ⌈R.q*b.count⌉₊
def Batch.time (b : Batch) (T : ℝ) := (b.repeats:ℝ)*b.runPrice+2*T

def Forward {V : Type} {D : SimpleGraph V} {x y : V}
    (p : D.Walk x y) (R : Rules) (s : V × V) :=
  ∃ k, AtStep p k s.1 s.2 ∧ Balanced p (margin R.q R.γ) k

namespace Dial
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {b : Batch} {L : ℕ} {δ : ℝ}

/-- Numeric hypotheses for the finite experiment. The cap is structural:
it applies on every history, including after incorrect readings. -/
structure Configured (C : Dial V) (p : D.Walk x y) (R : Rules) (L : ℕ) (b : Batch) (δ : ℝ) : Prop where
  budget : C.Budget R b.m b.n
  size : p.length ≤ b.n
  positive : 0 < p.length
  main : p.length ≤ 2^b.K
  upper : (2:ℝ)^b.K ≤ 16*p.length/R.γ
  scale : 2^b.K ≤ L
  limit : 2^(4+C.K+C.g) ≤ L
  angle : 4*(5*C.P.θ) ≤ margin R.q R.γ
  edge : C.drawErr+5*C.P.θ ≤ R.q/16
  small : C.drawErr+5*C.P.θ < 1/24
  risk : 0 < δ
  count : 1 ≤ R.q*b.count
  batch_log : Real.log (4/δ) ≤ 2*(b.count:ℝ)*(R.q/16)^2
  repeats : 0 < b.repeats
  run_log : Real.log (2/δ) ≤ 2*(b.repeats:ℝ)*(R.rate/4)^2

theorem Configured.scales (hc : C.Configured p R L b δ) (s : V × V) :
    2^b.K ≤ L ∧ (∀ j ≤ C.K, 2^j ≤ L) ∧ ∀ H ∈ (C.height D s).support, 1 ≤ H ∧ 4*H ≤ L := by
  refine ⟨hc.scale,fun j hj => ?_,fun H hH => ?_⟩
  · exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hc.limit
  · have hh := C.height_support D s hH
    exact ⟨hh.1,hh.2.trans hc.limit⟩

def need (p : D.Walk x y) (R : Rules) (B : ℝ) (b : Batch) (e : D.edgeSet) (u v : V) :=
  ∃ i, Protected p (Search.net D) e R.D B R.ξ R.q ((2:ℝ)^b.K) i ∧ AtStep p i u v

def allowance (C : Dial V) (δ : ℝ) := δ+2*C.P.η

end Dial
end PathPrinting.Electrical
