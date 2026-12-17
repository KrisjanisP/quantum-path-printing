module

public import PathPrinting.GrantSum

@[expose] public section
namespace PathPrinting.Electrical.Ten

private theorem twice_le_pow (q : ℕ) : 2*q ≤ 2^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [pow_succ]
    by_cases h : q = 0
    · subst q
      decide
    · omega

theorem grantShift_le (n : ℕ) (v : Coupons n) (i : Fin 10) :
    grantShift n v i ≤ 515*size n := by
  let q := Nat.clog 2 (Nat.clog 2 (2*n))
  have hq : 2*q ≤ size n := twice_le_pow q
  have hi : 279+55*i.val ≤ 774 := by omega
  have hv : (v i).val ≤ 128*size n := Nat.le_of_lt_succ (v i).isLt
  have hmul := Nat.mul_le_mul_left q hi
  change q*(279+55*i.val) + (v i).val ≤ 515*size n
  omega

theorem numerator_room (n : ℕ) (v : Coupons n) :
    numerator n v + 3 < 2^(520*size n) := by
  have hN : 0 < size n := by unfold size; positivity
  let P := 2^(515*size n)
  have hP : 0 < P := by unfold P; positivity
  have hsum : numerator n v ≤ 10*P := by
    calc
      numerator n v ≤ ∑ _i : Fin 10, P :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (grantShift_le n v i)
      _ = 10*P := by simp
  calc
    numerator n v + 3 ≤ 13*P := by omega
    _ < 32*P := Nat.mul_lt_mul_of_pos_right (by decide) hP
    _ = 2^(5+515*size n) := by rw [pow_add]; rfl
    _ ≤ 2^(520*size n) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Add ten one-hot words and round up by adding three before dropping two bits. -/
def payoutWord (n : ℕ) (v : Coupons n) : BitVec (520*size n) :=
  ((List.ofFn fun i : Fin 10 => (1 : BitVec (520*size n)) <<< grantShift n v i).sum +
    BitVec.ofNat _ 3) >>> (2 : ℕ)

private theorem sum_map_ofNat (w : ℕ) (l : List ℕ) :
    (l.map (BitVec.ofNat w)).sum = BitVec.ofNat w l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, BitVec.ofNat_add]

theorem payoutWord_val (n : ℕ) (v : Coupons n) : (payoutWord n v).toNat = payout n v := by
  have hw : 0 < 520*size n := by unfold size; positivity
  have hone (i : Fin 10) :
      ((1 : BitVec (520*size n)) <<< grantShift n v i) =
        BitVec.ofNat _ (2^grantShift n v i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne'), Nat.shiftLeft_eq,
      Nat.one_mul, BitVec.toNat_ofNat]
  unfold payoutWord
  simp_rw [hone]
  have hmap := List.map_ofFn (g := BitVec.ofNat (520*size n))
    (f := fun i : Fin 10 => 2^grantShift n v i)
  simp only [Function.comp_def] at hmap
  rw [← hmap, sum_map_ofNat, List.sum_ofFn, ← numerator, ← BitVec.ofNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (numerator_room n v), Nat.shiftRight_eq_div_pow]
  rfl

end PathPrinting.Electrical.Ten
