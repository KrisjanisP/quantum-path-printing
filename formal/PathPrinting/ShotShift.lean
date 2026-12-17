module

public import PathPrinting.GrantStore

@[expose] public section
namespace PathPrinting.Electrical.Ten

def clockShift (n : ℕ) (i : Fin 10) :=
  9 + Nat.clog 2 (Nat.clog 2 (2*n)) * (90-10*i.val)

/-- The inclusive cutoff for accepting a calibration clock. -/
def clockCut (n : ℕ) (i : Fin 10) : Fin ((size n)^200+1) :=
  ⟨(size n)^200 >>> clockShift n i, Nat.lt_succ_of_le (Nat.shiftRight_le _ _)⟩

theorem clockShift_le (n : ℕ) (i : Fin 10) : clockShift n i ≤ 99*size n := by
  let q := Nat.clog 2 (Nat.clog 2 (2*n))
  have hq : q ≤ size n := Nat.le_of_lt Nat.lt_two_pow_self
  have hn : 1 ≤ size n := Nat.one_le_pow _ _ Nat.zero_lt_two
  have hm := Nat.mul_le_mul_left q (Nat.sub_le 90 (10*i.val))
  change 9 + q*(90-10*i.val) ≤ 99*size n
  omega

theorem clockCut_iff (R : Rules) (g n : ℕ) (i : Fin 10) (a : Fin ((size n)^200+1)) :
    a ≤ clockCut n i ↔ (a.val : ℝ) / ↑((size n)^200) ≤ ((driver R g n).P i).θ / 2 := by
  have hp : (2:ℝ)^clockShift n i = 512*(size n:ℝ)^(90-10*i.val) := by
    rw [clockShift, pow_add, pow_mul, size, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hθ : ((driver R g n).P i).θ / 2 = 1/(2:ℝ)^clockShift n i := by
    change (1/256/(size n:ℝ)^(90-10*i.val))/2 = _
    rw [div_div, div_div, hp]
    congr 1
    ring
  change a.val ≤ (size n)^200 >>> clockShift n i ↔ _
  have hn : (0:ℝ) < ↑((size n)^200 : ℕ) := by unfold size; positivity
  rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), hθ,
    div_le_div_iff₀ hn (by positivity), one_mul]
  constructor <;> intro h <;> exact_mod_cast h

def clockCutWord (n : ℕ) (i : Fin 10) : BitVec (200*size n) :=
  (BitVec.ofNat _ ((size n)^200)) >>> clockShift n i

theorem clockCutWord_val (n : ℕ) (i : Fin 10) :
    (clockCutWord n i).toNat = (clockCut n i).val := by
  have h : (size n)^200 < 2^(200*size n) := by
    rw [Nat.mul_comm 200, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  rw [clockCutWord, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rfl

end PathPrinting.Electrical.Ten
