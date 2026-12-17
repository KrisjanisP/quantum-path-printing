module

public import PathPrinting.MaskLevel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

/-- Convert moment bounds for a specific mask to dyadic layer guarantees. -/
theorem Moments.dyadic {I : Type} {m d g u k e : ℕ}
    {b : (Fin (e+e) → Bool) → I → Bool}
    (hb : Moments (flag b) ((1/2:ℝ)^d) ((↑(2^m : ℕ):ℝ)*2^e))
    (hd : 1 ≤ d) (hg : d+1 ≤ g) (hk : 1 ≤ k)
    (he : m+g+2*k*(g+1)+u*k ≤ e) :
    Layer b (1-(1/2:ℝ)^d+1/2^g) (2/2^g) (2/(2:ℝ)^(u*k)) (2^g*k^2*2^u) := by
  have hcard : (Fintype.card (Fin (e+e) → Bool):ℝ) = (2:ℝ)^e*2^e := by
    rw [Fintype.card_pi_const,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have hquot : ((↑(2^m : ℕ):ℝ)*2^e)/(Fintype.card (Fin (e+e) → Bool):ℝ) =
      (2:ℝ)^m/2^e := by
    rw [hcard,Nat.cast_pow,Nat.cast_ofNat,mul_div_mul_right _ _ (by positivity)]
  have hbase : (1:ℝ) ≤ 2 := by norm_num
  have hdiv (x y : ℕ) (hxy : x+y ≤ e) : (2:ℝ)^x/2^e ≤ 1/2^y := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ hbase hxy
  have hp : (1:ℝ)/2^g ≤ (1/2)^d := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase (by omega))
  have hp' : (1/2:ℝ)^d ≤ 1/2 := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (2:ℝ) = 2^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hbase hd
  have hk0 : 0 < k := hk
  have ha : 0 < (2^g*k^2*2^u : ℕ) := by positivity
  have hcost : (2:ℝ)^g*(k:ℝ)^2*2^u ≤ (↑(2^g*k^2*2^u : ℕ):ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,le_refl]
  have herr : ((↑(2^m : ℕ):ℝ)*2^e)/(Fintype.card (Fin (e+e) → Bool):ℝ) ≤
      (1:ℝ)/2^g := by
    rw [hquot]
    exact hdiv m g (by omega)
  have h := hb.layer (k := k) (by positivity) (by positivity) ha hcost herr hp hp'
  have htwo : (2*(2:ℝ)^g)^(2*k) = 2^(2*k*(g+1)) := by
    have hmul : 2*(2:ℝ)^g = 2^(g+1) := by rw [pow_add,pow_one,mul_comm]
    rw [hmul,← pow_mul,Nat.mul_comm (g+1)]
  have htail : (2*(2:ℝ)^g)^(2*k)*((↑(2^m : ℕ):ℝ)*2^e) /
      (Fintype.card (Fin (e+e) → Bool):ℝ) ≤ 1/2^(u*k) := by
    rw [mul_div_assoc,hquot,← mul_div_assoc,htwo,← pow_add]
    exact hdiv _ _ (by omega)
  have hδ : (1:ℝ)/((2:ℝ)^u)^k + (2*(2:ℝ)^g)^(2*k)*((↑(2^m : ℕ):ℝ)*2^e) /
      (Fintype.card (Fin (e+e) → Bool):ℝ) ≤ 2/2^(u*k) := by
    calc
      _ ≤ (1:ℝ)/2^(u*k) + 1/2^(u*k) := by
        rw [← pow_mul]
        exact add_le_add le_rfl htail
      _ = _ := by rw [← add_div,one_add_one_eq_two]
  exact ⟨h.rate,h.rel,h.risk.trans hδ,h.stays,fun s => (h.tail s).trans hδ⟩

end PathPrinting.Blocks.Thin
