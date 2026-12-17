module

public import PathPrinting.Profiles

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

def theta (N c : ℝ) (i : Fin 10) := c/N^(90-10*i.val)
def factor (N : ℝ) (i : Fin 10) := N^(50*i.val)
def up (i : Fin 10) : Fin 10 := ⟨min (i.val+1) 9, by omega⟩
def potential (N : ℝ) (X : Fin 10 → ℝ) := ∑ i, factor N i * X i

theorem theta_up {N c : ℝ} (hN : 1 ≤ N) (hc : 0 ≤ c) (i : Fin 10) :
    theta N c (up i) ≤ N^10*theta N c i := by
  have hn : 0 < N := by linarith
  have he : 90-10*i.val ≤ 10+(90-10*(up i).val) := by
    have hi := i.isLt
    simp only [up]
    omega
  have hp := pow_le_pow_right₀ hN he
  rw [pow_add] at hp
  unfold theta
  apply (div_le_iff₀ (pow_pos hn _)).2
  have hpow : N ^ (90 - 10 * i.val) ≠ 0 := ne_of_gt (pow_pos hn _)
  field_simp
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hp)]

theorem weight_slack {N : ℝ} (hN : 1 ≤ N) (i : Fin 10) :
    (factor N i)^2*N^(90-10*i.val) ≤ (factor N (up i))^2 := by
  unfold factor
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ hN
  have hi := i.isLt
  simp only [up]
  omega

theorem weighted_sum {N : ℝ} (hN : 1 ≤ N) {X Y : Fin 10 → ℝ}
    (hx : ∀ i, 0 ≤ X i)
    (h : ∀ i, 10*N^14 * (factor N i * Y i) ≤ factor N (up i) * X (up i)) :
    N^14 * potential N Y ≤ potential N X := by
  have hp (i : Fin 10) : 0 ≤ factor N i * X i := by
    exact mul_nonneg (pow_nonneg (by linarith) _) (hx i)
  have hs (i : Fin 10) : 10*N^14 * (factor N i * Y i) ≤ potential N X := by
    exact (h i).trans (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ _))
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hs i)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at ht
  unfold potential at *
  rw [← Finset.mul_sum] at ht
  norm_num at ht
  nlinarith

end PathPrinting.Electrical.Ten
