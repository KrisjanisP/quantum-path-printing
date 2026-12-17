module

public import PathPrinting.ArborGateBank
public import PathPrinting.ArborGateSwap

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 4096

/-- Mount the sector-controlled exchange only on the two word banks. -/
def shiftCode (M G : Type) (u p q d r l : ℕ) : List (Gate Unit (Rack M G u p q d r l)) :=
  ((exchangeCode d).map (Gate.mount (left Unit (Fin d ⊕ Fin d) (ReplyRail r l)))).map
    (Gate.mount (left _ _ _))

theorem shift_length (M G : Type) (u p q d r l : ℕ) :
    (shiftCode M G u p q d r l).length = 3*d := by
  simp only [shiftCode, List.length_map, exchangeCode_length]

variable {Z M R G : Type} [DecidableEq M] [DecidableEq G] {u p q d r l : ℕ}

theorem shift_eval (e : Z ≃ Bits M) (f : R ≃ Bits G)
    (O : Ingress.Socket Z R u p q → Word r) (b : Bool) :
    (Deck.script (rack u p q d r l e f) (Deck.bits (shiftCode M G u p q d r l))).eval O b =
      (exchangeScript _ d r l).eval O b := by
  apply Equiv.ext
  rintro ⟨⟨⟨x,v⟩,ys⟩,z,w,a,t⟩
  apply (rack u p q d r l e f).injective
  rw [Deck.bits_eval, exchangeScript_eval, rack_apply, shiftCode,
    (left_fits _ _).program, (left_fits _ _).program, run_exchangeCode]
  cases b <;> rfl

end PathPrinting.Physical.LocalBit
