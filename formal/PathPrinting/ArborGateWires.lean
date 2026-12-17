module

public import PathPrinting.ArborGateWire

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {b : ℕ} {H : Type}

/-- Use the flag as the copy target, leaving the label's old target intact. -/
def markWave (p : Ripple.Code b) (e : Bool) (x : Bool → Ripple.Label b → H) (q : Bool) :
    Ripple.Label b → H :=
  fun y => scanWave p e (fun z => x z.2.2 (z.1, z.2.1, y.2.2)) (y.1, y.2.1, q)

theorem markWave_eq (p : Ripple.Code b) (e : Bool) (x : Bool → Ripple.Label b → H) (q : Bool) :
    markWave p e x q = if e then Ripple.mark p x q else x q := by
  funext y
  cases e <;> simp [markWave, scanWave_eq, Ripple.mark]

/-- Toggle the destination precisely when enabled and the flag is clear. -/
def advance (e q a : Bool) : Bool :=
  let g : Gate (Unit ⊕ Unit) Unit :=
    Gate.binary () (.input (.inl ())) (.input (.inr ())) (fun b c => b && !c)
      (by simp) (by simp)
  g.act (glue (single e) (single q)) (single a) ()

theorem advance_eq (e q a : Bool) : advance e q a = (a ^^ (e && !q)) := by
  rw [advance, Gate.binary_act, Function.update_self]
  rfl

end PathPrinting.Physical.LocalBit
