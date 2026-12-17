module

public import PathPrinting.GrantDigits

@[expose] public section
namespace PathPrinting.Electrical.Ten
open Paid

/-- Multiply by the common exchange N^20+1 using one public shift and
one addition. Both the unscaled and scaled operands fit the timer. -/
def scaledWord (n : ℕ) (v : Coupons n) : BitVec (830*size n) :=
  let a := (payoutWord n v).setWidth (830*size n)
  (a <<< (Nat.clog 2 (Nat.clog 2 (2*n))*20)) + a

theorem scaled_room (n : ℕ) (v : Coupons n) : exchange n * payout n v < 2^(830*size n) := by
  have hN : 0 < size n := Nat.one_le_pow _ _ (by decide)
  have hm : payout n v < 2^(520*size n) :=
    lt_of_le_of_lt (Nat.div_le_self _ 4) (numerator_room n v)
  have hx : exchange n ≤ 2^(20*size n) := by
    rw [exchange,Nat.mul_comm 20,pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  have ht := Nat.mul_lt_mul_of_le_of_lt hx hm (by positivity)
  rw [← pow_add] at ht
  exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem scaledWord_val (n : ℕ) (v : Coupons n) :
    (scaledWord n v).toNat = exchange n * payout n v := by
  let s := Nat.clog 2 (Nat.clog 2 (2*n))*20
  have he : exchange n = 2^s+1 := by rw [exchange,size,← pow_mul]
  have hx := scaled_room n v
  rw [he,Nat.add_mul,one_mul,Nat.mul_comm (2^s)] at hx ⊢
  have hv : payout n v < 2^(830*size n) := by omega
  have hs : payout n v*2^s < 2^(830*size n) := by omega
  dsimp only [s] at hs hx ⊢
  simp only [scaledWord,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,
    payoutWord_val,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hx]

theorem scaledWord_law (R : Rules) (g n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → ℕ) (x y : V) (z : (driver R g n).A.Setting) :
    (coupons R g n G c x y z).send (fun v => (scaledWord n v).toNat) =
      ((driver R g n).issue G c x y z).send (fun m => exchange n * m) := by
  rw [← payout_law,send_send]
  simp only [scaledWord_val]

end PathPrinting.Electrical.Ten
