module

public import PathPrinting.ReversibleScan

@[expose] public section
namespace PathPrinting.Ripple
variable {b : ℕ}

/-- The numerator is classical. One bit of it selects between two
truth tables on the comparison register bit and the incoming borrow. -/
def borrow (m i : ℕ) (x c : Bool) : Bool :=
  if m.testBit i then (!x || c) else (!x && c)

def nonzero (_ : ℕ) (x c : Bool) := x || c

private theorem borrow_bit (a x c : Bool) :
    (if a then (!x || !c) else (!x && !c)) = !x.atLeastTwo (!a) c := by
  cases a <;> cases x <;> cases c <;> rfl

private theorem nonzero_bit (x c : Bool) :
    (x || !c) = !Bool.atLeastTwo false (!x) c := by
  cases x <;> cases c <;> rfl

private theorem borrow_prefix (m : ℕ) (j : Fin (2^b)) (i : ℕ) (hi : i ≤ b) :
    value (borrow m) j i =
      !BitVec.carry i (BitVec.ofFin j) (~~~(BitVec.ofNat b m)) true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ht : i < b := hi
    rw [value,ih ht.le,BitVec.carry_succ,BitVec.getLsbD_not,BitVec.getLsbD_ofNat]
    simp only [decide_eq_true ht,Bool.true_and]
    exact borrow_bit _ _ _

private theorem nonzero_prefix (j : Fin (2^b)) (i : ℕ) (hi : i ≤ b) :
    value nonzero j i = !BitVec.carry i (0#b) (~~~(BitVec.ofFin j)) true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ht : i < b := hi
    rw [value,ih ht.le,BitVec.carry_succ,BitVec.getLsbD_not,BitVec.getLsbD_zero]
    simp only [decide_eq_true ht,Bool.true_and]
    exact nonzero_bit _ _

theorem borrow_value {m : ℕ} (hm : m < 2^b) (j : Fin (2^b)) :
    value (borrow m) j b = decide (j.val < m) := by
  rw [borrow_prefix m j b le_rfl,← BitVec.ult_eq_not_carry,BitVec.ult_eq_decide,
    BitVec.toNat_ofFin,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hm]

theorem nonzero_value (j : Fin (2^b)) :
    value nonzero j b = decide (j ≠ 0) := by
  rw [nonzero_prefix j b le_rfl,← BitVec.ult_eq_not_carry,BitVec.ult_eq_decide,
    BitVec.toNat_zero,BitVec.toNat_ofFin j]
  apply Bool.decide_congr
  rw [Nat.pos_iff_ne_zero,ne_eq (a := j),Fin.ext_iff]
  rfl

theorem compare_run {m : ℕ} (hm : m < 2^b) (j : Fin (2^b)) (t : Bool) :
    (program b (borrow m)).run (blank j t) = blank j (t ^^ decide (j.val < m)) := by
  rw [program_run,borrow_value hm]

theorem nonzero_run (j : Fin (2^b)) (t : Bool) :
    (program b nonzero).run (blank j t) = blank j (t ^^ decide (j ≠ 0)) := by
  rw [program_run,nonzero_value]

end PathPrinting.Ripple
