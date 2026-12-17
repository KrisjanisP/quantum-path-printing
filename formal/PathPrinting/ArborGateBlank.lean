module

public import PathPrinting.ArborGateField
public import PathPrinting.ArborLamp

@[expose] public section
namespace PathPrinting.Physical.LocalBit

namespace Circuit

variable {X G Z I J : Type} [DecidableEq J]
  {f : Halo.Test X G Z} {input : X → Bits I} {bank : Z ≃ Bits J}

def sample (c : Circuit f input bank) (x : X) : Bool :=
  run (input x) c.code (join bank single (f.seed, false)) (.inr ())

theorem sample_eq (c : Circuit f input bank) (x : X) : c.sample x = f.bit x := by
  rw [sample, c.capture]
  rfl

end Circuit

def blankJoin : Gate (Fin 2) Unit :=
  Gate.binary () (.input 0) (.input 1) (· && ·) (by simp) (by simp)

def blankCheck {b k : ℕ} (z : Slots.Ancillas b k) : Bool :=
  let slotZero := (zeroCircuit k).signal (indexBits k z.1)
  let clockZero := (zeroCircuit b).signal z.2
  blankJoin.act (fun i => if i = 0 then slotZero else clockZero) (single false) ()

theorem blankCheck_eq {b k : ℕ} (z : Slots.Ancillas b k) :
    blankCheck z = Halo.accepted z := by
  rw [blankCheck, blankJoin, Gate.binary_act, Function.update_self]
  simp [Source.get, single, zeroSignal_eq, Halo.accepted]

def blankPrice (b k : ℕ) : ℕ :=
  (zeroCircuit k).code.length + (zeroCircuit b).code.length + 1

theorem blankPrice_eq (b k : ℕ) : blankPrice b k = Halo.acceptanceCost b k := by
  simp only [blankPrice, Circuit.length, Halo.acceptanceCost]

end PathPrinting.Physical.LocalBit
