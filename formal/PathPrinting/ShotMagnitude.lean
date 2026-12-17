module

public import Mathlib.Data.Rat.Lemmas

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- The reduced numerator magnitude and denominator are both at most `2^w`. -/
def RatRoom (a : ℚ) (w : ℕ) : Prop :=
  a.num.natAbs ≤ 2^w ∧ a.den ≤ 2^w

namespace RatRoom

variable {a b : ℚ} {w v : ℕ}

theorem mono (ha : RatRoom a w) (h : w ≤ v) : RatRoom a v :=
  ⟨ha.1.trans (Nat.pow_le_pow_right (by decide) h),
    ha.2.trans (Nat.pow_le_pow_right (by decide) h)⟩

/-- Reducing a fraction with positive denominator cannot increase either bound. -/
private theorem of_fraction {q : ℚ} {n : ℤ} {d k : ℕ}
    (hd : d ≠ 0) (hq : q = Rat.divInt n (d : ℤ))
    (hn : n.natAbs ≤ 2^k) (hden : d ≤ 2^k) : RatRoom q k := by
  have hd' : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd
  obtain ⟨c, hcn, hcd⟩ := Rat.num_den_mk hd' hq
  have hc : 0 < c.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hz
    exact hd' (by simpa only [hz, zero_mul] using hcd)
  have hnum' : n.natAbs = c.natAbs * q.num.natAbs := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hcn
  have hden' : d = c.natAbs * q.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcd
  exact ⟨(Nat.le_mul_of_pos_left _ hc).trans (hnum' ▸ hn),
    (Nat.le_mul_of_pos_left _ hc).trans (hden' ▸ hden)⟩

theorem mul (ha : RatRoom a w) (hb : RatRoom b v) : RatRoom (a*b) (w+v) := by
  refine of_fraction (n := a.num * b.num) (Nat.mul_ne_zero a.den_nz b.den_nz)
    ?_ ?_ ?_
  · rw [Rat.mul_def', Rat.divInt_ofNat]
  · rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul ha.1 hb.1
  · rw [pow_add]
    exact Nat.mul_le_mul ha.2 hb.2

theorem add (ha : RatRoom a w) (hb : RatRoom b v) : RatRoom (a+b) (w+v+1) := by
  refine of_fraction (n := a.num * (b.den : ℤ) + (a.den : ℤ) * b.num)
    (Nat.mul_ne_zero a.den_nz b.den_nz) ?_ ?_ ?_
  · rw [Int.natCast_mul, Rat.add_num_den]
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      pow_succ, Nat.mul_two, pow_add]
    exact Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul ha.2 hb.1)
  · rw [pow_succ, pow_add]
    exact (Nat.mul_le_mul ha.2 hb.2).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem neg (ha : RatRoom a w) : RatRoom (-a) w := by
  simpa only [RatRoom, Rat.neg_num, Int.natAbs_neg, Rat.neg_den] using ha

theorem sub (ha : RatRoom a w) (hb : RatRoom b v) : RatRoom (a-b) (w+v+1) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem inv (ha : RatRoom a w) : RatRoom a⁻¹ w := by
  by_cases h : a = 0
  · subst a
    simpa only [Rat.inv_zero] using ha
  · refine ⟨?_, (Rat.den_inv_of_ne_zero h).trans_le ha.1⟩
    simpa only [Rat.num_inv, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.mpr h), one_mul] using ha.2

theorem div (ha : RatRoom a w) (hb : RatRoom b v) : RatRoom (a/b) (w+v) := by
  simpa only [div_eq_mul_inv] using ha.mul hb.inv

theorem nat (n w : ℕ) (h : n ≤ 2^w) : RatRoom (n : ℚ) w := by
  simpa only [RatRoom, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] using
    ⟨h, Nat.one_le_pow w 2 (by decide)⟩

end RatRoom
end PathPrinting.Electrical.Board
