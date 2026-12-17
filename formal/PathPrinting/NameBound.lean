module

public import PathPrinting.NamePrice
public import PathPrinting.NameRates
public import PathPrinting.OffsetBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Ten Spool

/-- The only order-dependent factor here, besides the reverse scan,
is a fixed power of the dyadic logarithmic size. -/
def unitRate (R : Rules) (l : ℕ) := 10^19*(1+frameFactor R)*(l+1)

def logRate (R : Rules) (l n : ℕ) : ℝ := 8*(unitRate R l : ℝ)*(size n:ℝ)^825

def envelope (R : Rules) (l n D d : ℕ) : ℝ :=
  logRate R l n * Real.sqrt (2*(D:ℝ)*n*d)

variable {R : Rules} {l n u D d : ℕ}

theorem limit_cast (R : Rules) (l u n m : ℕ) :
    (limit l u R n m : ℝ) = price l u R n m := by
  simp only [limit,hardPrice,price,paidPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem charge_le (R : Rules) (l : ℕ) (hu : u ≤ size n) :
    startup R n + perEvent R n + (4*perEvent R n+fee l) + extra (box R n) u ≤
      unitRate R l * (size n)^5 :=
  charge_poly (frameFactor R) l (size n) u (Nat.one_le_pow _ _ (by decide)) hu

private theorem affine {T Y : ℝ} (R : Rules) (l : ℕ) (hu : u ≤ size n)
    (hy : 1 ≤ Y) (ht : T ≤ Y) :
    price l u R n T ≤ (unitRate R l:ℝ) * (size n:ℝ)^5 * Y := by
  have hr : (startup R n:ℝ) + perEvent R n + (4*(perEvent R n:ℝ)+fee l) +
      extra (box R n) u ≤ (unitRate R l:ℝ) * (size n:ℝ)^5 := by
    exact_mod_cast charge_le R l hu
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ Y))
  rw [price,paidPrice]
  conv_rhs => rw [add_mul,add_mul]
  refine add_le_add (add_le_add (le_mul_of_one_le_right ?_ hy)
    (mul_le_mul_of_nonneg_left ht ?_)) (mul_le_mul_of_nonneg_left ht ?_) <;> positivity

/-- Both the real success price and the rounded integer cap satisfy the
same upper expression, with the appropriate length and volume in each. -/
theorem prices_le (R : Rules) (l : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hu : u ≤ size n) {W : ℝ} (hw : W ≤ 2*(D:ℝ)*n) :
    price l u R n (successPrice n d W) ≤ envelope R l n D d ∧
    (limit l u R n (ceiling n d W) : ℝ) ≤ envelope R l n D d := by
  let Y := 8*(size n:ℝ)^820 * Real.sqrt (2*(D:ℝ)*n*d)
  have hb := quote_poly (size n) d D n W (Nat.one_le_pow _ _ (by decide)) hd hD hn hw
  have he : (unitRate R l:ℝ) * (size n:ℝ)^5 * Y = envelope R l n D d := by
    unfold Y envelope logRate
    ring
  have hx : (exchange n : ℝ) = (size n:ℝ)^20+1 := by simp [exchange]
  have hq : quote n 0 0 1 d W = 1+(size n:ℝ)^800*2*Real.sqrt ((d:ℝ)*W) := by
    norm_num [quote,tariff]
  rw [limit_cast,successPrice,ceiling,Nat.cast_mul,hx,hq,← he]
  exact ⟨affine R l hu hb.1 hb.2.1,affine R l hu hb.1 hb.2.2⟩

theorem list_envelope (R : Rules) (l n D d : ℕ) :
    envelope R l n D d = logRate R l n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d) := by
  rw [envelope,list_root,mul_assoc]

theorem matrix_envelope (R : Rules) (n d : ℕ) :
    envelope R 0 n n d = logRate R 0 n * Real.sqrt 2 * n * Real.sqrt d := by
  rw [envelope,matrix_root]
  ring

end PathPrinting.Electrical.Beam
