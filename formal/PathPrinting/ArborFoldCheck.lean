module

public import PathPrinting.ArborBeacon
public import PathPrinting.ArborPinPhase

@[expose] public section
namespace PathPrinting.Physical.Halo
open Blocks.Triad Forest

/-- A preparation with a Boolean readout. `capture` explicitly unwinds
the entire preparation; its output bit need not be clean. -/
structure Test (X G Z : Type) where
  gates : List G
  act : X → G → Z → Z
  inv : ∀ x g, Function.Involutive (act x g)
  seed : Z
  flag : Z → Bool

variable {X G Z : Type} {n u p q d : ℕ}

namespace Test
variable (f : Test X G Z)

def capture (x : X) (z : Z) (b : Bool) : Z × Bool :=
  let t := Blocks.Triad.sweep f.act x f.gates z
  (Blocks.Triad.sweep f.act x f.gates.reverse t,b ^^ f.flag t)

def bit (x : X) := (f.capture x f.seed false).2

def cost := f.gates.length + 1 + f.gates.reverse.length

theorem capture_eq (x : X) (z : Z) (b : Bool) :
    f.capture x z b = (z,b ^^ f.flag (Blocks.Triad.sweep f.act x f.gates z)) := by
  rw [capture,sweep_back _ _ (f.inv x)]

theorem bit_eq (x : X) :
    f.bit x = f.flag (Blocks.Triad.sweep f.act x f.gates f.seed) := by
  rw [bit,capture_eq,Bool.false_xor]

theorem clean (x : X) (b : Bool) :
    f.capture x f.seed b = (f.seed,b ^^ f.bit x) := by rw [capture_eq,bit_eq]

theorem restore (x : X) (z : Z) (b : Bool) :
    let t := f.capture x z b
    f.capture x t.1 t.2 = (z,b) := by
  simp [capture_eq]

theorem cost_eq : f.cost = 2*f.gates.length+1 := by
  rw [cost,List.length_reverse]
  omega

end Test

def pins (s : Fin 2 → Option (Fin (2^d))) :
    Test (Word d) (PinPhase.Gate d) (PinPhase.Bank d) :=
  ⟨PinPhase.program s,PinPhase.Gate.act,PinPhase.Gate.inv,PinPhase.fresh d,
    fun z => !Screen.different (z 0) || !Screen.different (z 1)⟩

theorem pins_bit (h : n ≤ 2^u) (p q : ℕ) (s : Fin 2 → Option (Fin n))
    (x : Word (u+1+(p+q))) :
    (pins (PinPhase.labels h p q s)).bit x = busPin h p q s x := by
  rw [Test.bit_eq]
  exact PinPhase.program_busPin h p q s x

def targets (n : ℕ) (f : TagFields n) (w : ℕ) :
    Test (IdWord n) (Beacon.Gate (Direction.width n)) (Beacon.Store (Direction.width n)) :=
  let a := Beacon.plan n f
  ⟨a.gates w,fun x => Beacon.Gate.act (Beacon.taps n x),
    fun x => Beacon.Gate.inv (Beacon.taps n x),Beacon.start _,a.flag⟩

theorem targets_bit (n : ℕ) (f : TagFields n) (w : ℕ) (x : IdWord n) :
    (targets n f w).bit x = TagFields.scan n f w x := by
  rw [Test.bit_eq]
  exact Beacon.flag_run n f w x

/-- One extra high zero includes the public cutoff 2^u. -/
def below (u : ℕ) (k : ℕ) : Test (Fin (2^u)) (Ripple.Gate (u+1)) (Hear (u+1)) :=
  let a : Fin (2^u) → Fin (2^(u+1)) := Fin.castLE (by rw [pow_succ]; omega)
  ⟨Ripple.program _ (Ripple.borrow k),fun x => listen (a x),
    fun x => listen_inv (a x),quiet false,Prod.snd⟩

theorem below_bit {k : ℕ} (hk : k ≤ 2^u) (x : Fin (2^u)) :
    (below u k).bit x = decide (x.val < k) := by
  have hr : k < 2^(u+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos u
    omega
  let a := Fin.castLE (show 2^u ≤ 2^(u+1) by rw [pow_succ]; omega) x
  rw [Test.bit_eq]
  change (Blocks.Triad.sweep listen a (Ripple.program (u+1) (Ripple.borrow k))
    (quiet false)).2 = _
  rw [listen_run]
  change ((Ripple.program (u+1) (Ripple.borrow k)).run (Ripple.blank a false)).2.2 = _
  rw [Ripple.compare_run hr,Bool.false_xor]
  rfl

def empty (u : ℕ) : Test (Fin (2^u)) (Ripple.Gate u) (Hear u) :=
  ⟨Ripple.program u Ripple.nonzero,listen,listen_inv,quiet false,fun z => !z.2⟩

theorem empty_bit (x : Fin (2^u)) : (empty u).bit x = decide (x = 0) := by
  rw [Test.bit_eq]
  change (!(Blocks.Triad.sweep listen x (Ripple.program u Ripple.nonzero) (quiet false)).2) = _
  rw [listen_run]
  change (!((Ripple.program u Ripple.nonzero).run (Ripple.blank x false)).2.2) = _
  rw [Ripple.nonzero_run]
  simp [Ripple.blank]

end PathPrinting.Physical.Halo
