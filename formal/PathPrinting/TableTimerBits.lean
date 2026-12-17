module

public import PathPrinting.TableKernel

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

variable {A b N K k : ℕ} {a α C M : ℝ} {P : Settings}

def timerFactor (k : ℕ) (α a C : ℝ) :=
  widthLog ⌈(200001 + α⁻¹ + a + C)^550⌉₊ + (k+1)*550 + 3

private theorem product_power (hn : 1 ≤ N) (hk : K ≤ N) (hm : M ≤ 4*(N:ℝ)^2)
    (F : ℝ) (e : ℕ) :
    ⌈F*(widthLog N:ℝ)^e * Real.sqrt ((K:ℝ)*M)⌉₊ ≤
      2^((widthLog ⌈F⌉₊ + e + 3) * widthLog N) := by
  let L := widthLog N
  have hl : 1 ≤ L := by exact_mod_cast (widthLog_bound hn).1
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hnp : (N:ℝ) ≤ (2:ℝ)^L := by
    exact_mod_cast (Nat.le_succ N).trans (Nat.le_pow_clog (by decide : 1 < 2) (N+1))
  have hll : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hF : F ≤ (2:ℝ)^(widthLog ⌈F⌉₊ * L) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.le_succ _).trans ((Nat.le_pow_clog (by decide : 1 < 2) (⌈F⌉₊+1)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hl)))
  have hroot : Real.sqrt ((K:ℝ)*M) ≤ 2*((N:ℝ)^2) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (K:ℝ)*(4*(N:ℝ)^2) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ (N:ℝ)^2*(4*(N:ℝ)^2) := mul_le_mul_of_nonneg_right
        ((show (K:ℝ) ≤ N by exact_mod_cast hk).trans (by nlinarith only [hN])) (by positivity)
      _ = _ := by ring
  have hg : Real.sqrt ((K:ℝ)*M) ≤ (2:ℝ)^(3*L) := by
    have ht : (2:ℝ) ≤ 2^L := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
    apply hroot.trans
    rw [Nat.mul_comm, pow_mul]
    exact (mul_le_mul ht (pow_le_pow_left₀ (by positivity) hnp 2)
      (by positivity) (by positivity)).trans_eq (by ring)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,Nat.cast_ofNat]
  change F * (L:ℝ)^e * _ ≤ (2:ℝ)^((widthLog ⌈F⌉₊ + e + 3)*L)
  rw [Nat.add_mul,Nat.add_mul,pow_add,pow_add,Nat.mul_comm e,pow_mul (2:ℝ) L]
  exact mul_le_mul (mul_le_mul hF (pow_le_pow_left₀ (by positivity) hll _)
    (by positivity) (by positivity)) hg (by positivity) (by positivity)

/-- The power on the logarithm can be very large. An exponent linear
in the input width is sufficient for the value of the deadline. -/
theorem deadline_power (hn : 1 ≤ N) (hk : K ≤ N) (hm : M ≤ 4*(N:ℝ)^2)
    (α a C : ℝ) (k : ℕ) :
    ⌈logPrice N k α a C * Real.sqrt ((K:ℝ)*M)⌉₊ ≤
      2^(timerFactor k α a C * widthLog N) :=
  product_power hn hk hm ((200001 + α⁻¹ + a + C)^550) ((k+1)*550)

theorem Settings.Sized.timer_power (hs : P.Sized b A α N ((N:ℝ)^(-a)))
    (h : P.Ready b A α) (hn : 1 ≤ N) (hk : K ≤ N) (hm : M ≤ 4*(N:ℝ)^2)
    (ha : 0 < α) (ha0 : 0 ≤ a) (hc : 0 ≤ C)
    (hA : (A:ℝ) ≤ C*(widthLog N:ℝ)^k) :
    P.timer (P.repetitions b A α N ((N:ℝ)^(-a))) b A α N K M ≤
      2^(timerFactor k α a C * widthLog N) :=
  (hs.timer_le h hn ha0 ha hc hA K M).trans (deadline_power hn hk hm α a C k)

end PathPrinting.Balls
