module

public import PathPrinting.Toeplitz
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PathPrinting.Hash

def littleEndian (r : ℕ) (x : Bits r) : BitVec r :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin r => decide (x i ≠ 0))).setWidth r

private theorem pack_bit (r : ℕ) (x : Bits r) (i : Fin r) :
    (littleEndian r x).getLsbD i.val = decide (x i ≠ 0) := by
  simp only [littleEndian, BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

def numeral (r : ℕ) : Bits r ≃ Fin (2^r) where
  toFun x := (littleEndian r x).toFin
  invFun x i := if x.val.testBit i.val then 1 else 0
  left_inv x := by
    funext i
    have h := pack_bit r x i
    change (littleEndian r x).toFin.val.testBit i.val = _ at h
    change (if (littleEndian r x).toFin.val.testBit i.val then 1 else 0) = x i
    rw [h]
    have hx : x i = 0 ∨ x i = 1 := by
      generalize x i = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with hx | hx <;> simp [hx]
  right_inv x := by
    apply BitVec.toFin_inj.mpr
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    have h := pack_bit r (fun j => if x.val.testBit j.val then 1 else 0) ⟨i, hi⟩
    change (littleEndian r _).getLsbD i = (BitVec.ofFin x).getLsbD i
    rw [h]
    simp [BitVec.getLsbD]

theorem numeral_testBit (r : ℕ) (x : Bits r) (i : Fin r) :
    (numeral r x).val.testBit i.val = decide (x i ≠ 0) :=
  pack_bit r x i

theorem numeral_symm_apply (r : ℕ) (x : Fin (2^r)) (i : Fin r) :
    (numeral r).symm x i = if x.val.testBit i.val then 1 else 0 := rfl

end PathPrinting.Hash
