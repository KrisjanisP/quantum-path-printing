module

public import PathPrinting.PortalSeat

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Electrical SimpleGraph Balls Paid Inspection

/-- Dyadic bounds for the budget and remaining replay ticks in a desk. -/
theorem stage_sizes {c : Sheet} {n : ℕ} (hf : c.Fits n) :
    c.B+1 ≤ 2^(32*c.h) ∧ c.ticks n+1 ≤ 2^(40*c.h) := by
  let X : ℕ := 2^c.h
  have hX : 256 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) hf.wide
  have hh : c.h ≤ X := Nat.lt_two_pow_self.le
  have hpow {i j : ℕ} (hij : i ≤ j) : X^i ≤ X^j := by
    exact pow_le_pow_right₀ (by omega) hij
  have hsum {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) : X^i+X^j ≤ X^(k+1) := by
    calc
      X^i+X^j ≤ X^k+X^k := Nat.add_le_add (hpow hi) (hpow hj)
      _ = X^k*2 := (Nat.mul_two _).symm
      _ ≤ X^k*X := Nat.mul_le_mul_left _ (by omega)
      _ = X^(k+1) := (pow_succ _ _).symm
  have hscale {m : ℕ} (hm : m ≤ X) : m*c.h ≤ X^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hm hh
  have hslack : Sheet.slackCap c.h ≤ X^10 := by
    calc
      Sheet.slackCap c.h ≤ X^2*(X^2*(X^2)^2*X^2) := by
        unfold Sheet.slackCap
        have h4 : 4*c.h ≤ X^2 := hscale (by omega)
        have h32 : 32*c.h ≤ X^2 := hscale (by omega)
        have h33 : 33*c.h ≤ X^2 := hscale (by omega)
        gcongr
      _ = X^10 := by ring
  have hw : 3*c.w+1 ≤ X^2 := by
    calc
      3*c.w+1 ≤ 3*(c.w+1) := by omega
      _ ≤ X*X := Nat.mul_le_mul (by omega) hf.rank
      _ = X^2 := (pow_two _).symm
  have hB : c.B ≤ X^13 := by
    calc
      c.B ≤ 5*Sheet.spanCap c.w c.h := hf.span.2
      _ ≤ X*(X^2*X^10) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hw hslack)
      _ = X^13 := by ring
  have hB' : c.B+1 ≤ X^14 :=
    (Nat.add_le_add hB (show 1 ≤ X^0 by rw [pow_zero])).trans
      (hsum (by decide : 13 ≤ 13) (by decide : 0 ≤ 13))
  have hB'' : 2*c.B+1 ≤ X^15 := by
    calc
      2*c.B+1 ≤ 2*(c.B+1) := by omega
      _ ≤ X*X^14 := Nat.mul_le_mul (by omega) hB'
      _ = X^15 := by ring
  have hl : c.l ≤ X := hf.depth.trans hh
  have hwork : c.l*(2*c.B+1)+1 ≤ X^17 := by
    calc
      c.l*(2*c.B+1)+1 ≤ X*X^15+X^0 :=
        Nat.add_le_add (Nat.mul_le_mul hl hB'') (by rw [pow_zero])
      _ = X^16+X^0 := by ring
      _ ≤ X^17 := hsum (by decide) (by decide)
  have ht : c.ticks n+1 ≤ X^19 := by
    calc
      c.ticks n+1 = (c.l*(2*c.B+1)+1)*n+2 := rfl
      _ ≤ X^17*X+X^1 := Nat.add_le_add (Nat.mul_le_mul hwork hf.pins) (by rw [pow_one]; omega)
      _ = X^18+X^1 := by ring
      _ ≤ X^19 := hsum (by decide) (by decide)
  refine ⟨hB'.trans ((hpow (by decide : 14 ≤ 32)).trans_eq ?_),
    ht.trans ((hpow (by decide : 19 ≤ 40)).trans_eq ?_)⟩ <;>
    dsimp [X] <;> rw [← pow_mul, Nat.mul_comm c.h]

end PathPrinting.Blocks.Portal
