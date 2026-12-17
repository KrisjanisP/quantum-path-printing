module

public import PathPrinting.ArborGateLift

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {I J K : Type}

/-- Read a constant or one wire with optional negation. Negations
are absorbed by the same five-bit table, not by a preprocessing pass. -/
structure Link (I : Type) where
  src : Option I
  flip : Bool

def Link.bit (i : I) : Link I := ⟨some i,false⟩
def Link.const (b : Bool) : Link I := ⟨none,b⟩
def Link.read (x : Bits I) (t : Link I) : Bool := ((t.src.map x).getD false) ^^ t.flip

theorem Link.read_bit (x : Bits I) (i : I) : (bit i).read x = x i := Bool.xor_false _
theorem Link.read_const (x : Bits I) (b : Bool) : (const b).read x = b := Bool.false_xor _

def linked (v : I → Link K) (x : Bits K) : Bits I := fun i => (v i).read x

def polarity (f : I → Bool) : Source I J → Bool
  | .input i => f i
  | _ => false

def Gate.tint (f : I → Bool) (g : Gate I J) : Gate I J where
  dst := g.dst
  probe := ⟨g.probe.tap,fun y => g.probe.table fun k => y k ^^ polarity f (g.probe.tap k)⟩
  safe := g.safe

def Gate.link (v : I → Link K) (g : Gate I J) : Gate K J :=
  (g.tint (fun i => (v i).flip)).mount (feed _ fun i => (v i).src)

variable [DecidableEq J]

theorem Gate.tint_act (f : I → Bool) (g : Gate I J) (x : Bits I) (z : Bits J) :
    (g.tint f).act x z = g.act (fun i => x i ^^ f i) z := by
  have h : (g.tint f).probe.value x z = g.probe.value (fun i => x i ^^ f i) z := by
    apply congrArg g.probe.table
    funext k
    change ((g.probe.tap k).get x z ^^ polarity f (g.probe.tap k)) =
      (g.probe.tap k).get (fun i => x i ^^ f i) z
    cases g.probe.tap k <;> simp [polarity,Source.get]
  rw [Gate.act,Gate.act,h]
  rfl

theorem Gate.link_act (v : I → Link K) (g : Gate I J) (x : Bits K) (z : Bits J) :
    (g.link v).act x z = g.act (linked v x) z := by
  let w := fun i => ((v i).src.map x).getD false
  exact ((feed_fits (J := J) (fun i => (v i).src) w x (fun i => rfl)).act
    (g.tint (fun i => (v i).flip)) z).trans (g.tint_act _ w z)

end PathPrinting.Physical.LocalBit
