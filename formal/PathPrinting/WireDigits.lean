module

public import PathPrinting.Hadamard

@[expose] public section

namespace PathPrinting.Comparison

theorem split_high (b : ℕ) (j : Fin (2^(b+1))) :
    decide ((splitBits b j).1 = 1) = (BitVec.ofFin j).getLsbD b := by
  rw [BitVec.getLsbD_ofFin, Nat.testBit_eq_decide_div_mod_eq]
  have h : j.val / 2^b < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    simpa [pow_succ', Nat.mul_comm] using j.isLt
  apply Bool.decide_congr
  rw [Fin.ext_iff]
  change (j.val / 2^b = 1) ↔ (j.val / 2^b % 2 = 1)
  rw [Nat.mod_eq_of_lt h]

theorem split_low (b : ℕ) (j : Fin (2^(b+1))) (i : ℕ) (hi : i < b) :
    (BitVec.ofFin (splitBits b j).2).getLsbD i = (BitVec.ofFin j).getLsbD i := by
  rw [BitVec.getLsbD_ofFin, BitVec.getLsbD_ofFin]
  change (j.val % 2^b).testBit i = j.val.testBit i
  simp [Nat.testBit_mod_two_pow, hi]

def digit : (b : ℕ) → Fin b → Fin (2^b) → Bool
  | 0, i, _ => Fin.elim0 i
  | b+1, i, j => Fin.cases (decide ((splitBits b j).1 = 1))
      (fun k => digit b k (splitBits b j).2) i

theorem digit_eq (b : ℕ) (i : Fin b) (j : Fin (2^b)) :
    digit b i j = (BitVec.ofFin j).getLsbD (b-1-i.val) := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [digit] using split_high b j
    · have hk : b - 1 - k.val < b := by have := k.isLt; omega
      have he : b - 1 - k.val = b - (k.val + 1) := by omega
      simpa [digit, ih, he] using
        (split_low b j (b - 1 - k.val) hk)

end PathPrinting.Comparison
