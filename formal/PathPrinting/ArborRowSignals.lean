module

public import PathPrinting.ArborRowSource

@[expose] public section
namespace PathPrinting.Bits.Flat

variable {w b : ℕ}

/-- A flat six-word deck with its current source bank. -/
abbrev Store (w : ℕ) := Bool × Flat 6 w

def liveDeck (a : Store w) : Deck 6 w :=
  (a.1, view a.2)

def fire (p : Schedule w) (t : ℕ) (a : Store w) : Store w :=
  (parity a.1 t, run (p.dispatch t a.1) (t * 6 * w) a.2)

theorem fire_eq (p : Schedule w) (t : ℕ) (a : Store w) :
    liveDeck (fire p t a) = p.fire t (liveDeck a) := by
  simp only [liveDeck, fire, Schedule.fire, run_view]

def reset (s : ClockIn b) (a : Store (width b)) : Store (width b) :=
  (false, run (immediate.resetWrite s) (6 * width b) a.2)

theorem reset_eq (s : ClockIn b) (a : Store (width b)) :
    liveDeck (reset s a) = immediate.resetFast s (liveDeck a) := by
  simp only [liveDeck, reset, immediate.resetFast, run_view]

theorem flat_card (d w : ℕ) : Nat.card (Flat d w) = 2 ^ (2 * (d * w)) := by
  let e : Flat d w ≃ (Fin (2 * (d * w)) → Bool) :=
    { toFun := fun v i => v[i.val]'(i.isLt)
      invFun := Vector.ofFn
      left_inv := fun _ => Vector.ofFn_getElem
      right_inv := fun _ => funext fun i => Vector.getElem_ofFn i.isLt }
  rw [Nat.card_congr e, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

theorem store_card (w : ℕ) : Nat.card (Store w) = 2 ^ (1 + 2 * (6 * w)) := by
  rw [Nat.card_prod, flat_card, pow_add]
  simp [Nat.card_eq_fintype_card]

end PathPrinting.Bits.Flat
