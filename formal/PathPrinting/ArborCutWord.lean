module

public import PathPrinting.SerialMask
public import PathPrinting.TriadTurn

@[expose] public section
namespace PathPrinting.Forest.Screen

open Blocks.Triad

/-- Place the first endpoint in the low bits and the second in the high bits. -/
def pair (n : ℕ) (v : Names (Nat.clog 2 n)) : PairWord n :=
  ⟨v.1.val + 2^Nat.clog 2 n * v.2.val, by
    rw [two_mul, pow_add]
    calc
      _ < 2^Nat.clog 2 n + 2^Nat.clog 2 n * v.2.val := Nat.add_lt_add_right v.1.isLt _
      _ = 2^Nat.clog 2 n * (v.2.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt v.2.isLt)⟩

theorem pair_sorted (n : ℕ) (x y : IdWord n) :
    pair n (side (x,y) (decide (y.val < x.val))) = sortedId n x y := by
  apply Fin.ext
  rw [sortedId, pairNumber_val]
  by_cases h : y.val < x.val
  · simp [side, pair, h, min_eq_right h.le, max_eq_left h.le]
  · have h' := Nat.le_of_not_gt h
    simp [side, pair, h, min_eq_left h', max_eq_right h']

theorem pair_bit (n : ℕ) (v : Names (Nat.clog 2 n)) (i : ℕ) :
    (pair n v).val.testBit i =
      if i < Nat.clog 2 n then v.1.val.testBit i else v.2.val.testBit (i-Nat.clog 2 n) := by
  by_cases hi : i < Nat.clog 2 n
  · rw [ite_eq_left hi]
    have hmod : (pair n v).val % 2^Nat.clog 2 n = v.1.val := by
      simp only [pair, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.1.isLt]
    have hb := Nat.testBit_mod_two_pow (pair n v).val (Nat.clog 2 n) i
    simpa only [hmod, hi, decide_true, Bool.true_and] using hb.symm
  · rw [ite_eq_right hi]
    have hdiv : (pair n v).val / 2^Nat.clog 2 n = v.2.val := by
      simp only [pair, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt v.1.isLt, Nat.zero_add]
    have hb := Nat.testBit_shiftRight (i := Nat.clog 2 n) (j := i-Nat.clog 2 n) (pair n v).val
    simpa only [Nat.shiftRight_eq_div_pow, hdiv, Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
      using hb.symm

theorem edge_bit (n : ℕ) (v : Names (Nat.clog 2 n)) (i : Fin (hashBits n)) :
    decide (edgeInput n (pair n v) i ≠ 0) =
      if i.val < Nat.clog 2 n then v.1.val.testBit i.val
      else v.2.val.testBit (i.val-Nat.clog 2 n) := by
  rw [← Hash.numeral_testBit]
  change (ranks _ (edgeInput n (pair n v))).val.testBit i.val = _
  rw [edgeInput, padNumber_rank, pair_bit]

theorem turn_result {u : ℕ} (x y : Addr u) :
    sweep (fun (v : Names u) g => listen v.2 (specialize v.1 g)) (x,y) (turn u) (quiet false) =
      quiet (decide (y.val < x.val)) := by
  have hr := congrArg Prod.fst (orientation_run (x,y) (clear (k := 0) (d := 0)) false)
  have hs := sweep_map Switch.act ((x,y) : Names u) Switch.compare
    (fun g => listen y (specialize x g))
    (fun z => (z,clear (k := 0) (d := 0),false)) (fun _ _ => rfl) (turn u) (quiet false)
  rw [orientation, hs] at hr
  exact hr

end PathPrinting.Forest.Screen
