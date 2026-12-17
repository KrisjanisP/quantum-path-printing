module

public import PathPrinting.MaskParams

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Grid
variable {c : Grid} {j l : ℕ}

theorem Fits.d_pos (hc : c.Fits) : 1 ≤ c.d := by
  have h := hc.small
  by_contra! h'
  rw [show c.d = 0 by omega,pow_zero] at h
  omega

theorem Fits.sparse (hc : c.Fits) : (1-c.r+c.ν)*(3*c.w+1:ℝ) ≤ 1/2 := by
  have hd : 4*(3*c.w+1:ℝ) ≤ (2:ℝ)^c.d := by exact_mod_cast hc.small
  have hg : (1:ℝ)/2^c.g ≤ 1/2^c.d :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) ((Nat.le_succ _).trans hc.wide))
  have he : 1-c.r+c.ν ≤ 2/(2:ℝ)^c.d := by
    unfold r rate ν
    rw [one_div_pow]
    simp only [div_eq_mul_inv] at hg ⊢
    linarith
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (3*c.w+1:ℝ))).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem Fits.drift (hc : c.Fits) (hl : j ≤ 2*c.cap) : 8*j*c.ν ≤ 1 := by
  have he : 16*(j:ℝ) ≤ (2:ℝ)^c.g :=
    by exact_mod_cast (Nat.mul_le_mul_left 16 hl).trans hc.fine
  rw [ν,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem clock (hj : j ≤ c.cap) : limit j c.a c.w c.X c.J ≤ c.L := by
  have ha : slack j c.a ≤ c.A := by
    have : j ≤ 2*c.cap := by omega
    unfold A slack
    gcongr
  calc
    _ ≤ c.cap*((c.A*c.X+4*c.J)*(3*c.w+1)*c.A) := by unfold limit span; gcongr
    _ = c.cap*((c.A*64+4)*(3*c.w+1)*c.A)*c.J := by unfold X U; ring
    _ ≤ c.L := Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (le_up _))

theorem light (hj : j ≤ c.cap) (hp : c.r^j*c.U ≤ 1) :
    (slack j c.a:ℝ)+2*c.r^j*((c.w+1)*(2*(128*c.L)):ℕ) ≤ c.B := by
  have ha : slack j c.a ≤ c.A := by
    have : j ≤ 2*c.cap := by omega
    unfold A slack
    gcongr
  unfold U at hp
  unfold L B
  push_cast at hp ⊢
  apply add_le_add (Nat.cast_le.mpr ha)
  linarith [mul_le_mul_of_nonneg_right hp
    (show 0 ≤ ((c.w:ℝ)+1)*c.factor by positivity)]

theorem Fits.shape (hc : c.Fits) (hj : j ≤ c.cap) (hl : l ≤ c.cap) (hp : c.r^j*c.U ≤ 1)
    (hx : 1 ≤ c.r^j*c.X) (hy : 1 ≤ c.r^l*(2*c.V:ℕ)) :
    (c.plan j l).Sized c.n c.a c.r c.ν c.B c.X c.Y c.R := by
  have hsum : j+l ≤ 2*c.cap := by omega
  have hy' : 1 ≤ c.r^(j+l)*c.Y := by
    rw [Y,Nat.cast_mul,pow_add,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le hx hy
  exact ⟨le_up _,(Nat.succ_le_succ hsum).trans (le_up _),hc.drift hsum,hc.sparse,hx,hy',
    clock hj,c.backup,light hj hp,limit_mono hsum,
    (limit_mono hsum).trans ((Nat.le_add_left _ _).trans (le_up _)),c.wide,
    height_mono (show j ≤ 2*c.cap by omega),height_mono hsum⟩

end PathPrinting.Blocks.Thin.Grid
