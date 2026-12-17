module

public import PathPrinting.GrantStore

@[expose] public section
namespace PathPrinting.Electrical.Ten
open Paid

/-- The installed controller only has to add ten one-hot words.
The low two positions are fractional. -/
def grantShift (n : ℕ) (v : Coupons n) (i : Fin 10) :=
  Nat.clog 2 (Nat.clog 2 (2*n)) * (279+55*i.val) + (v i).val

def numerator (n : ℕ) (v : Coupons n) : ℕ := ∑ i, 2^grantShift n v i

def payout (n : ℕ) (v : Coupons n) := (numerator n v + 3) / 4

private theorem sqrt_theta {N : ℝ} (h : 0 < N) (i : Fin 10) :
    Real.sqrt (theta N (1/256) i) = 1/(16*N^(45-5*i.val)) := by
  unfold theta
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  rw [show 90-10*i.val = (45-5*i.val)*2 by omega, pow_mul]
  ring

theorem grantShift_eq (n : ℕ) (v : Coupons n) (i : Fin 10) :
    let N := (size n:ℝ)
    N^324*2 * (factor N i * (Real.sqrt (theta N (1/256) i) *
      Calibration.clock (v i))) = (2:ℝ)^grantShift n v i/4 := by
  intro N
  have hn : 0 < N := by unfold N size; positivity
  have he : N^(279+55*i.val) * N^(45-5*i.val) = N^324 * N^(50*i.val) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have hp : (2:ℝ)^grantShift n v i = N^(279+55*i.val) * 2^(v i).val := by
    rw [grantShift,pow_add,pow_mul]
    simp only [N,size,Nat.cast_pow,Nat.cast_ofNat]
  rw [hp, factor, sqrt_theta hn, Calibration.clock, pow_succ]
  field_simp
  linear_combination 16 * 2^(v i).val * he.symm

theorem quarter (m : ℕ) : ⌈(m:ℝ)/4⌉₊ = (m+3)/4 := by
  apply Nat.le_antisymm
  · rw [Nat.ceil_le,div_le_iff₀ (by norm_num)]
    exact_mod_cast (show m ≤ (m+3)/4*4 by omega)
  · have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp (Nat.le_ceil ((m:ℝ)/4))
    have h' : m ≤ ⌈(m:ℝ)/4⌉₊ * 4 := by exact_mod_cast h
    omega

/-- Exact on every coupon vector, without any accuracy assumption.
This uses the public upper multiplier chosen at installation. -/
theorem payout_eq (R : Rules) (g n : ℕ) (v : Coupons n) :
    payout n v = redeem R g n v := by
  rw [payout,← quarter,redeem,deadline]
  have hb : (driver R g n).B = (size n:ℝ)^324*2 := by norm_num [driver,install]
  rw [hb,potential,Finset.mul_sum,numerator,
    Nat.cast_sum,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (grantShift_eq n v i).symm

theorem payout_law (R : Rules) (g n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → ℕ) (x y : V) (z : (driver R g n).A.Setting) :
    (coupons R g n G c x y z).send (payout n) = (driver R g n).issue G c x y z := by
  rw [funext (payout_eq R g n),redeem_eq]

end PathPrinting.Electrical.Ten
