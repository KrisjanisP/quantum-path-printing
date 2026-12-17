module

public import PathPrinting.BudgetTrue

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme

theorem light_bound {C : Scheme} {N T : ℝ} (hn : 1024 ≤ N) (ht : 1 ≤ T)
    (hk : (C.A.b.K:ℝ) ≤ 2*N) (hl : (C.A.P.levels:ℝ) ≤ N)
    (hc : (C.A.b.count:ℝ) ≤ N^6) (hr : (C.A.b.repeats:ℝ) = N^6)
    (hp : Ten.rate C.A.P ≤ N^250) (hd : (C.A.b.drawPrice:ℝ) ≤ T)
    (hu : (C.A.b.runPrice:ℝ) ≤ T) (hf : 1+(C.fee:ℝ) ≤ T) :
    C.light ≤ N^260*T := by
  have hN : 1 ≤ N := by linarith
  have hT : 0 ≤ T := by linarith
  have hrate := Ten.rate_nonneg C.A.P
  have hbound : C.light ≤
      ((N+1)*N^250 + N^250) +
      (N^6*T + N^6*((2*N+1)*N^250) +
        N^6*(2*(N^6*T+2*N^250))) +
      2*(N^6*T + N^6*N^250) + N^6*(9*N^250) + T := by
    unfold light Kit.multiplier Kit.inspectPrice Kit.screenPrice Kit.price
      Dial.rowTime Dial.lightTime Batch.time
    rw [hr]
    gcongr
  have hpow (k : ℕ) (hk : k ≤ 257) : N^k ≤ N^257 :=
    pow_le_pow_right₀ hN hk
  have hbig : 1024 * N^257 ≤ N^260 := by
    have h : (1024:ℝ) ≤ N^3 := by nlinarith [sq_nonneg (N-1)]
    calc
      1024 * N^257 ≤ N^3 * N^257 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = N^260 := by ring
  have h0 := hpow 0 (by decide)
  have h1 := hpow 6 (by decide)
  have h2 := hpow 12 (by decide)
  have h3 := hpow 250 (by decide)
  have h4 := hpow 251 (by decide)
  have h5 := hpow 256 (by decide)
  have h6 := hpow 257 (by decide)
  have hNpow : 0 ≤ N^257 := by positivity
  have hle : N^257 ≤ N^257*T := by nlinarith
  have h1' := mul_le_mul_of_nonneg_right h1 hT
  have h2' := mul_le_mul_of_nonneg_right h2 hT
  have hb := mul_le_mul_of_nonneg_right hbig hT
  ring_nf at hbound ⊢
  nlinarith

end PathPrinting.Electrical.Scheme
