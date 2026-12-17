module

public import PathPrinting.ArborFoldCheck

@[expose] public section
namespace PathPrinting.Physical.Halo
open Blocks.Triad Forest

/-- Scratch for the six tests and their temporary outputs: mark, pin,
vertex-in-range, short-slot, slot-zero, and spectators-zero. -/
abbrev Bank (N p q d r l : ℕ) :=
  Beacon.Store (Direction.width N) × PinPhase.Bank d × Hear (Nat.clog 2 N + 1) ×
    Hear (p+q+1) × Hear (p+q) × Hear (d+(r+l*r)) × Word 6

theorem card_bank (N p q d r l : ℕ) (hu : 22 ≤ Nat.clog 2 N)
    (hd : d ≤ 27*Nat.clog 2 N) (hp : p+q ≤ 27*Nat.clog 2 N) :
    Fintype.card (Bank N p q d r l) ≤ 2^(270*Nat.clog 2 N+r*(l+1)) := by
  have hHear (u : ℕ) : Fintype.card (Hear u) = 2^(u+2) := by
    simp only [Hear, SeedWalk.Ladder.Bank, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, ← pow_succ]
  have hWord : Fintype.card (Word 6) = 2^6 := by
    simp only [Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  unfold Bank
  rw [Fintype.card_prod, Beacon.card_store, Fintype.card_prod, PinPhase.card_bank,
    Fintype.card_prod, hHear, Fintype.card_prod, hHear, Fintype.card_prod, hHear,
    Fintype.card_prod, hHear, hWord]
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Direction.width, Nat.mul_add r l 1, Nat.mul_one, Nat.mul_comm r l]
  omega

end PathPrinting.Physical.Halo
