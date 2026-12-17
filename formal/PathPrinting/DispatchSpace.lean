module

public import PathPrinting.TimedStream
public import PathPrinting.CallWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph CutPlan Hash SeedWalk

set_option synthInstance.maxSize 512

def dispatchBits (n a : ℕ) := (a+11804)*Nat.clog 2 n

def dispatchWidth (a : ℕ) :=
  streamWidth a + tapeWidth (a+5) + (a+11804) + 402

/-- Persistent registers together with an optional pending request and its
own residual within-tick budget, distinct from the original deadline. -/
abbrev DispatchState (V : Type) [Fintype V] (a K M : ℕ) :=
  Registers V a K M × Option (Option (PairSlot V a) ×
    Register (dispatchBits (Fintype.card V) a) ×
    Fin (powerCutoff (Fintype.card V) K M+1))

/-- This only counts states; it does not implement dispatch or bound its cost. -/
theorem dispatch_bits {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (a K M : ℕ)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    Nonempty (DispatchState V a K M ↪
      Register (dispatchWidth a * Nat.clog 2 (Fintype.card V))) := by
  let u := Nat.clog 2 (Fintype.card V)
  have hu : 20 ≤ u := by dsimp [u]; omega
  have one : Room (2^u) 1 0 := Room.of_bits (by omega) (by simp)
  have regs : Room (2^u) (Fintype.card (Registers V a K M)) (streamWidth a) :=
    Room.of_bits (by omega) (registers_card p a K M ha hk hm)
  have pair : Room (2^u) (Fintype.card (PairSlot V a)) (tapeWidth (a+5)) := by
    apply Room.of_bits (by omega)
    have ht := tape_card p 0 (a+5) (by omega)
    change Fintype.card (Coins (halfSeed (Fintype.card V))
      (spacing (2^baseLog (Fintype.card V))) (listSize (Fintype.card V) (a+5)) ×
      DirectionTape (Fintype.card V) (a+5)) ≤ _ at ht
    simpa only [PairSlot, CurrentPair, show a+2+3 = a+5 by omega, u] using ht
  have optpair : Room (2^u) (Fintype.card (Option (PairSlot V a)))
      (tapeWidth (a+5)+1) := by
    rw [Fintype.card_option]
    exact (pair.add one).relax (by omega)
  have bits : Room (2^u) (Fintype.card (Register (dispatchBits (Fintype.card V) a)))
      (a+11804) := by
    apply Room.of_bits (by omega)
    change Fintype.card (Fin (dispatchBits (Fintype.card V) a) → Bool) ≤ _
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  have clock : Room (2^u) (Fintype.card (Fin (powerCutoff (Fintype.card V) K M+1))) 400 := by
    apply Room.of_bits (by omega)
    rw [Fintype.card_fin]
    exact Nat.succ_le_of_lt (powerCutoff_bits hu hk hm)
  have pending := (optpair.mul (bits.mul clock)).add one
  have all := regs.mul pending
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  apply (show Fintype.card (DispatchState V a K M) ≤
      2^((streamWidth a + ((tapeWidth (a+5)+1 + ((a+11804)+400)) + 1))*u) from by
        simpa [DispatchState, Fintype.card_prod, Fintype.card_option] using all.bits).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold dispatchWidth
  dsimp [u]
  nlinarith

end PathPrinting.Forest
