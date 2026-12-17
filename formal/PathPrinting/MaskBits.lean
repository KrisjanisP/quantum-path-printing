module

public import PathPrinting.MaskPick

@[expose] public section
namespace PathPrinting.Blocks.Thin.Grid
variable {c : Grid} {j l h C : ℕ}

def steps (w : ℕ) := Nat.clog 2 (4*(3*w+1))

theorem steps_width (w : ℕ) : 4*(3*w+1) ≤ 2^steps w ∧ 2^steps w ≤ 24*(w+1) := by
  have hp : 0 < steps w := Nat.clog_pos (by decide) (by omega)
  have hu : 2^(steps w).pred < 4*(3*w+1) := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨le_up _,?_⟩
  rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
  omega

theorem digits_le (hc : c.Fits) (hn : c.n ≤ 2^h) (hg : c.g ≤ h) (ht : c.T ≤ C*h) :
    c.q ≤ (18+10*C)*h := by
  have hd : c.d ≤ 2^h :=
    ((Nat.le_succ _).trans (hc.wide.trans hg)).trans Nat.lt_two_pow_self.le
  have hm : Nat.clog 2 (c.n*c.n*c.d) ≤ h+h+h := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_add]
    gcongr
  unfold q digits fieldBits
  rw [add_mul _ (10*C),mul_assoc 10 C h]
  omega

/-- Total fair-bit tape for one paired trial. The order can be
discarded before the next retry. No workspace for evaluation is
included in this estimate. -/
theorem Chosen.bits (hc : c.Fits) (hch : c.Chosen j l) (hd : c.d = steps c.w)
    (hn : c.n ≤ 2^h) (hg : c.g ≤ h) (ht : c.T ≤ C*h) (ht' : c.t ≤ C*h) :
    j*c.q+l*c.q ≤ 96*C*(18+10*C)*(c.w+1)*h^2 := by
  have h₁ := hch.first
  have h₂ := hch.more
  have hcap : c.cap ≤ 24*(c.w+1)*2*(C*h) := by
    rw [cap,hd,pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (steps_width _).2) ht'
  rw [← add_mul]
  apply le_trans (Nat.mul_le_mul (show j+l ≤ 2*(24*(c.w+1)*2*(C*h)) by omega)
    (digits_le hc hn hg ht))
  exact le_of_eq (by ring)

end PathPrinting.Blocks.Thin.Grid
