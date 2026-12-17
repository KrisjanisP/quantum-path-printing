module

public import PathPrinting.SerialMask
public import Mathlib.Data.FinEnum

@[expose] public section
namespace PathPrinting.Forest

open Hash SeedWalk

/-- A conservative simultaneous register space for the streamed cut scan and
tag probe: the current cut torus point with carries, cut flags, 4u- and 10u-bit
hash targets, both comparison labels, the nonzero label, and answer bits.
The Ripple labels include their input register, carry bank and output bit; the
nonzero input duplicates the packed flags, and the two output bits may also
duplicate the answer. This is a count of these register values only. It does
not include the read-only mask/tape, endpoints, classical parameters, control,
or scratch needed to implement the tests, moves, packing or decoding, and
does not establish an evaluation procedure or scratch bound. -/
abbrev MaskScanSpace (n a : ℕ) :=
  Ladder.Frame (halfSeed n) × (Fin (listSize n (a+5)) → Bool) ×
    Bits (hashBits n) × Ripple.Label (hashBits n+1) ×
    Ripple.Label (listSize n (a+5)) ×
    Bits (Direction.width n) × Ripple.Label (Direction.width n+1) × (Fin 3 → Bool)

theorem maskScanSpace_card (n a : ℕ) :
    Fintype.card (MaskScanSpace n a) =
      2^(3*halfSeed n + 1 + listSize n (a+5) + hashBits n +
         (2*(hashBits n+1)+2) + (2*listSize n (a+5)+2) + 1 +
         Direction.width n + (2*(Direction.width n+1)+2) + 2) := by
  have hcard (u : ℕ) : Fintype.card (BitVec u) = 2^u :=
    (Fintype.card_congr (register u).symm).trans (ZMod.card _)
  simp only [MaskScanSpace, Ladder.Frame, Ladder.Bank, Bits, Ripple.Label,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card,hcard]
  simp only [← pow_succ, ← pow_add]
  congr 1
  omega

theorem maskScanSpace_le (n a : ℕ) (ha : a+22 ≤ Nat.clog 2 n) :
    Fintype.card (MaskScanSpace n a) ≤
      2^((3*a+133)*Nat.clog 2 n) := by
  rw [maskScanSpace_card]
  apply Nat.pow_le_pow_right (by decide)
  have hl := listSize_linear n (a+2) ha
  have hu : 22 ≤ Nat.clog 2 n := by omega
  simp only [halfSeed, hashBits, Direction.width]
  nlinarith

end PathPrinting.Forest
