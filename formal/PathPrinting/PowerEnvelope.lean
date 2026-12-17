module

public import PathPrinting.ClockWindow
public import PathPrinting.LogTrials
public import PathPrinting.RetryRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal

/- All prices below are controlled walk powers. These polynomials
have no dependence on the selected scale, components or seed word. -/
def sampleBound (u : ℕ) := 10^13*u^2

def factorLimit (u : ℕ) :=
  let k := 10000*u^2
  let rounds := 14*u
  let tests := 2*rounds + rounds*(20*u+2+k*5)
  let n := sampleBound u
  let label := (10*u+1)*n*156
  156*n + (n*tests + rounds*k)*38912 + label + label

def probeRate (n : ℕ) : ℝ :=
  let u := Nat.clog 2 n
  ((u^2:ℕ):ℝ) * sampleBound u * 6912

def sweepRate (n : ℕ) : ℝ :=
  let u := Nat.clog 2 n
  ((u^2+1:ℕ):ℝ) * (factorLimit u * 64) * passRate n

def powerRate (n : ℕ) := probeRate n + (probeRate n + sweepRate n)

theorem powerRate_nonneg (n : ℕ) : 0 ≤ powerRate n := by
  simp only [powerRate,probeRate,sweepRate,passRate]
  positivity

theorem probe_trials_window {n a : ℕ} (hn : 2 ≤ n)
    (ha : a ≤ Nat.clog 2 n + 128) (hs : 20 ≤ Nat.clog 2 n)
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ (Nat.clog 2 n)^2)
    (hJ : clockCap n (2*n^2) ≤ 4*Nat.clog 2 n) :
    Terminal.trials I (clockCap n (2*n^2)) (1/(n:ℝ)^a) ≤ sampleBound (Nat.clog 2 n) := by
  let u := Nat.clog 2 n
  have hu : 20 ≤ u := hs
  apply Search.trials_upper hn ha
  simp only [Schedule.Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have h : u ≤ 2^u := (Nat.lt_two_pow_self).le
  have h₁ : 10 ≤ 2^u := (by omega : 10 ≤ u).trans h
  have h₂ : (clockCap n (2*n^2)+1)*2 ≤ 10*u := by unfold u; omega
  calc
    _ ≤ (2^u)^2 * (2^u*2^u) :=
      Nat.mul_le_mul (hi.trans (Nat.pow_le_pow_left h _)) (h₂.trans (Nat.mul_le_mul h₁ h))
    _ = (2^u)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)

theorem probe_trials {n a : ℕ} (hn : 2 ≤ n) (ha : a+20 ≤ Nat.clog 2 n)
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ (Nat.clog 2 n)^2)
    (hJ : clockCap n (2*n^2) ≤ 4*Nat.clog 2 n) :
    Terminal.trials I (clockCap n (2*n^2)) (1/(n:ℝ)^a) ≤ sampleBound (Nat.clog 2 n) :=
  probe_trials_window hn (by omega) (by omega) hi hJ

theorem probe_price {n k m d W : ℕ} {x : ℝ}
    (hk : k ≤ (Nat.clog 2 n)^2) (hm : m ≤ sampleBound (Nat.clog 2 n))
    (hx : x ≤ 9*((d:ℝ)*W)) :
    (k:ℝ)*(m*2304*Real.sqrt x) ≤ probeRate n * Real.sqrt ((d:ℝ)*W) := by
  have hs : Real.sqrt x ≤ 3*Real.sqrt ((d:ℝ)*W) := by
    apply (Real.sqrt_le_sqrt hx).trans
    rw [Real.sqrt_mul (by norm_num),show (9:ℝ) = 3^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  calc
    _ ≤ (((Nat.clog 2 n)^2:ℕ):ℝ) *
        (sampleBound (Nat.clog 2 n)*2304*(3*Real.sqrt ((d:ℝ)*W))) := by gcongr
    _ = _ := by simp only [probeRate]; ring

theorem clog_le_size (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)

end PathPrinting.Forest
