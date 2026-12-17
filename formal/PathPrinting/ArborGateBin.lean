module

public import PathPrinting.ArborGatePins
public import PathPrinting.ArborGateSwitch
public import PathPrinting.ArborReverse

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {J L : Type} {u : ℕ}

theorem glue_update_left [DecidableEq J] [DecidableEq L]
    (a : Bits J) (b : Bits L) (i : J) (v : Bool) :
    Function.update (glue a b) (.inl i) v = glue (Function.update a i v) b := by
  funext j
  rcases j with j | j
  · by_cases h : j = i
    · subst j
      simp [glue]
    · rw [Function.update_of_ne (show Sum.inl j ≠ Sum.inl i from fun e => h (Sum.inl.inj e))]
      simp [glue, h]
  · rw [Function.update_of_ne (by simp)]
    rfl

theorem glue_update_right [DecidableEq J] [DecidableEq L]
    (a : Bits J) (b : Bits L) (i : L) (v : Bool) :
    Function.update (glue a b) (.inr i) v = glue a (Function.update b i v) := by
  funext j
  rcases j with j | j
  · rw [Function.update_of_ne (by simp)]
    rfl
  · by_cases h : j = i
    · subst j
      simp [glue]
    · rw [Function.update_of_ne (show Sum.inr j ≠ Sum.inr i from fun e => h (Sum.inr.inj e))]
      simp [glue, h]

def popWireGate : Reciprocal.PopWire u → Gate (Fin (1+u) ⊕ Fin (1+u)) (SwitchRail (1+u))
  | .first i => Gate.unary (.inl i) (.input (.inl i)) id (by simp)
  | .second i => Gate.unary (.inr (.inl i)) (.input (.inr i)) id (by simp)
  | .flag => Gate.unary (.inr (.inr (.inr ()))) .low (fun _ => true) (by simp)

theorem popWire_act (a b : Word (1+u)) (g : Reciprocal.PopWire u)
    (z : Switch.Label (1+u)) :
    (popWireGate g).act (glue a b) (switchBank _ z) =
      switchBank _ (g.act a b z) := by
  obtain ⟨x,y,c,t⟩ := z
  cases g <;> rw [popWireGate, Gate.unary_act] <;>
    simp only [switchBank, rail, join, Equiv.coe_fn_mk, Equiv.refl_apply,
      glue_update_right, glue_update_left] <;> rfl

end PathPrinting.Physical.LocalBit
