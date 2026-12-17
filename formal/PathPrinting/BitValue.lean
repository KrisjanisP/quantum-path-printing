module

public import PathPrinting.BitWord
public import PathPrinting.ClockArithmetic

@[expose] public section
namespace PathPrinting.Bits

open Comparison

/-- The circuit input is a variable clock. The precision and the
requested power index determine the wiring. -/
abbrev ClockIn (b : ℕ) := {J : ℕ // 2 ≤ J ∧ J ≤ 2^b}

def width (b : ℕ) := 2*b+2

def clock (b : ℕ) : Word (ClockIn b) (width b) :=
  fun j => BitVec.ofNat _ j.val

def base (b : ℕ) : BitVec (width b) := BitVec.ofNat _ (2^b)

def initPower (b : ℕ) : Word (ClockIn b) (width b) :=
  fun j => ((clock b j - 1) <<< b) / clock b j

def power (b : ℕ) : ℕ → Word (ClockIn b) (width b)
  | 0 => initPower b
  | i+1 => fun j => (power b i j * power b i j) >>> b

def threshold (b i : ℕ) : Word (ClockIn b) (width b) :=
  fun j => (power b i j <<< b) / (base b + power b i j)

theorem width_pos (b : ℕ) : 0 < width b := by unfold width; omega

private theorem product_room (b : ℕ) : 2^(2*b) ≤ 2^width b :=
  Nat.pow_le_pow_right (by decide) (by unfold width; omega)

private theorem sum_room (b : ℕ) : 2^(b+1) ≤ 2^width b :=
  Nat.pow_le_pow_right (by decide) (by unfold width; omega)

theorem grid_room (b : ℕ) : 2^b < 2^width b :=
  Nat.pow_lt_pow_right (by decide) (by unfold width; omega)

theorem clock_val (b : ℕ) (j : ClockIn b) : (clock b j).toNat = j.val := by
  rw [clock,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (j.property.2.trans_lt (grid_room _))]

theorem clock_pos (b : ℕ) (j : ClockIn b) : 0 < clock b j := by
  rw [BitVec.lt_def,clock_val]
  simpa using (show 0 < j.val from Nat.lt_of_lt_of_le (by decide) j.property.1)

theorem power_val (b i : ℕ) (j : ClockIn b) :
    (power b i j).toNat = integerPower b j.val i := by
  have hg := gridFits b j.val j.property.1 j.property.2
  induction i with
  | zero =>
    have h1 : (1 : BitVec (width b)).toNat = 1 := by
      rw [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      exact Nat.one_lt_two_pow (width_pos b).ne'
    have hle : (1 : BitVec (width b)) ≤ clock b j := by
      rw [BitVec.le_def, h1,clock_val]
      exact Nat.le_trans (by decide) j.property.1
    rw [power,initPower,BitVec.toNat_udiv,BitVec.toNat_shiftLeft,
      BitVec.toNat_sub_of_le hle,clock_val,h1,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt ((hg 0).2.2.1.trans_le (product_room b)),integerPower]
  | succ i ih =>
    rw [power,BitVec.toNat_ushiftRight,BitVec.toNat_mul,ih,
      Nat.mod_eq_of_lt ((hg i).2.2.2.1.trans_le (product_room b)),
      Nat.shiftRight_eq_div_pow,integerPower,sq]

theorem denom_val (b i : ℕ) (j : ClockIn b) :
    (base b + power b i j).toNat = 2^b + integerPower b j.val i := by
  have hg := gridFits b j.val j.property.1 j.property.2 i
  rw [BitVec.toNat_add,base,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (grid_room b),
    power_val,Nat.mod_eq_of_lt (hg.2.2.2.2.2.1.trans_le (sum_room b))]

theorem denom_pos (b i : ℕ) (j : ClockIn b) : 0 < base b + power b i j := by
  rw [BitVec.lt_def,denom_val]
  exact Nat.add_pos_left (by positivity) _

theorem threshold_val (b i : ℕ) (j : ClockIn b) :
    (threshold b i j).toNat = integerThreshold b j.val i := by
  have hg := gridFits b j.val j.property.1 j.property.2 i
  rw [threshold,BitVec.toNat_udiv,denom_val,BitVec.toNat_shiftLeft,power_val,
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt (hg.2.2.2.2.1.trans_le (product_room b)),
    integerThreshold]

end PathPrinting.Bits
