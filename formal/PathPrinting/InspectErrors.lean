module

public import PathPrinting.MaskEdge

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection

theorem wires_error {n w l h : ℕ} (hh : 8 ≤ h) (hn : n ≤ 2^h)
    (hw : w+1 ≤ 2^h) (hl : l ≤ h) :
    ((n*n:ℕ):ℝ)*(((3*w+1:ℕ):ℝ)*(l*((2:ℝ)/2^(32*h)))) ≤ 1/2^(20*h) := by
  let X : ℝ := 2^h
  have hX : 3 ≤ X := calc
    (3:ℝ) ≤ 2^8 := by norm_num
    _ ≤ X := pow_le_pow_right₀ (by norm_num) hh
  have hnX : (n:ℝ) ≤ X := by
    dsimp [X]
    exact_mod_cast hn
  have hwX : (w:ℝ)+1 ≤ X := by
    dsimp [X]
    exact_mod_cast hw
  have hlX : (l:ℝ) ≤ X := by
    dsimp [X]
    exact_mod_cast hl.trans Nat.lt_two_pow_self.le
  have hw₂ : 3*(w:ℝ)+1 ≤ X^2 := calc
    _ ≤ 3*X := by linarith
    _ ≤ X^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hX (by linarith)
  have hn₂ : (n:ℝ)*n ≤ X^2 := by
    rw [pow_two]
    exact mul_le_mul hnX hnX (by positivity) (by linarith)
  have hpow : 2*X^5 ≤ (2:ℝ)^(12*h) := calc
    _ = (2:ℝ)^(h*5+1) := by
      change 2*((2:ℝ)^h)^5 = _
      rw [pow_succ' (2:ℝ) (h*5), pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  calc
    _ ≤ X^2*(X^2*(X*((2:ℝ)/2^(32*h)))) :=
      mul_le_mul hn₂
        (mul_le_mul hw₂ (mul_le_mul_of_nonneg_right hlX (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = (2*X^5)/((2:ℝ)^(12*h)*2^(20*h)) := by
      rw [← pow_add, show 12*h+20*h = 32*h by omega]
      ring
    _ ≤ 1/2^(20*h) := by
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ (by positivity)).2 (by simpa only [one_mul] using hpow)

theorem rate_error {r ν : ℝ} {l : ℕ} (hv : 0 ≤ ν) (hr : 2*r = 1+ν)
    (hl : 8*(l:ℝ)*ν ≤ 1) : ∀ i ≤ l, r^i * (2:ℝ)^i ≤ 2 := by
  have hlinear (i : ℕ) (hi : i ≤ l) : (1+ν)^i ≤ 1+2*(i:ℝ)*ν := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      have hil : i ≤ l := by omega
      have hic : (i:ℝ) ≤ (l:ℝ) := by exact_mod_cast hil
      have hiν := mul_le_mul_of_nonneg_right hic hv
      have hiν₁ : 2*(i:ℝ)*ν ≤ 1 := by nlinarith only [hiν, hl]
      have hquad := mul_le_mul_of_nonneg_right hiν₁ hv
      rw [pow_succ]
      calc
        _ ≤ (1+2*(i:ℝ)*ν)*(1+ν) :=
          mul_le_mul_of_nonneg_right (ih hil) (by linarith)
        _ ≤ _ := by
          push_cast
          nlinarith only [hquad]
  intro i hi
  rw [← mul_pow, mul_comm r 2, hr]
  have hic : (i:ℝ) ≤ (l:ℝ) := by exact_mod_cast hi
  have hiν := mul_le_mul_of_nonneg_right hic hv
  nlinarith only [hlinear i hi, hiν, hl]

theorem inspection_error {h : ℕ} {a b d p : ℝ} (hh : 8 ≤ h)
    (ha : a ≤ 1/2^((20:ℕ)*h)) (hb : b ≤ 1/2^(20*h)) (hd : d ≤ 1/2^(20*h))
    (hp : p ≤ 1/32) (hn : 0 ≤ a+p+b) :
    b + ((h:ℝ)*(a+b)+(a+p+b)^h+d) ≤ 2/2^h := by
  have he : (1:ℝ)/2^(20*h) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (8:ℝ) = 2^3 := by norm_num
      _ ≤ 2^(20*h) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum : a+p+b ≤ 1/2 := by
    linarith only [ha.trans he, hb.trans he, hp]
  have hExp : (a+p+b)^h ≤ 1/2^h := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ hn hsum h
  have hle : (h:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast Nat.lt_two_pow_self.le
  have hX : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hcoeff : 2*(h:ℝ)+2 ≤ (2:ℝ)^(19*h) := calc
    _ ≤ 4*(2:ℝ)^h := by linarith only [hle, hX]
    _ = (2:ℝ)^(h+2) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : (2*(h:ℝ)+2)*(1/2^(20*h)) ≤ 1/2^h := calc
    _ ≤ (2:ℝ)^(19*h)*(1/2^(20*h)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = _ := by
      rw [show 20*h = 19*h+h by omega, pow_add, mul_one_div, ← div_div,
        div_self (by positivity : (2:ℝ)^(19*h) ≠ 0)]
  have hlin := mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ (h:ℝ))
  calc
    _ ≤ 1/2^(20*h) + ((h:ℝ)*(1/2^(20*h)+1/2^(20*h))+1/2^h+1/2^(20*h)) :=
      add_le_add hb (add_le_add (add_le_add hlin hExp) hd)
    _ = (2*(h:ℝ)+2)*(1/2^(20*h)) + 1/2^h := by ring
    _ ≤ 1/2^h + 1/2^h := add_le_add hsmall le_rfl
    _ = _ := by ring

end PathPrinting.Blocks.Inspection
