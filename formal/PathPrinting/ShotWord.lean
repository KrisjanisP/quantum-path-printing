module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- Convert the factors separately and compare the two modular products as signed words. -/
def crossWord (w : ℕ) (a b c : ℚ) : Bool :=
  let word := BitVec.ofInt (w + 2)
  BitVec.sle (word c.num * word a.num * word (b.den : ℤ))
    (word b.num * (word (c.den : ℤ) * word (a.den : ℤ)))

private theorem toInt_ofInt_fit (w : ℕ) (x : ℤ) (h : x.natAbs ≤ 2^w) :
    (BitVec.ofInt (w + 2) x).toInt = x := by
  have habs : (x.natAbs : ℤ) ≤ 2^w := Int.ofNat_le.mpr h
  have hpos : (0 : ℤ) < 2^w := Int.pow_pos (by decide)
  have hx : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
  have hneg : -x ≤ (x.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -x))
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals rw [show w + 2 - 1 = w + 1 by rfl, Int.pow_succ]; omega

theorem crossWord_eq (w : ℕ) (a b c : ℚ)
    (hl : (c.num * a.num * (b.den : ℤ)).natAbs ≤ 2^w)
    (hr : (b.num * ((c.den : ℤ) * (a.den : ℤ))).natAbs ≤ 2^w) :
    crossWord w a b c =
      decide (c.num * a.num * (b.den : ℤ) ≤ b.num * ((c.den : ℤ) * (a.den : ℤ))) := by
  simp only [crossWord, ← BitVec.ofInt_mul, BitVec.sle_eq_decide,
    toInt_ofInt_fit w _ hl, toInt_ofInt_fit w _ hr]

end PathPrinting.Electrical.Board
