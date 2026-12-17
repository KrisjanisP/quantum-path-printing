module

public import PathPrinting.ArborGateArray

@[expose] public section
namespace PathPrinting.Physical.LocalBit

/-- Every tap after the zeroth reads the same source as tap one. -/
def Gate.Dual {I J : Type} (g : Gate I J) : Prop :=
  ∀ k : Fin 5, g.probe.tap k = g.probe.tap (if k = 0 then 0 else 1)

variable {I J K M : Type} {r L : ℕ}

theorem Gate.Dual.mount {g : Gate I J} (h : g.Dual) (p : Place I J K M) :
    (g.mount p).Dual :=
  fun k => congrArg p.wire (h k)

theorem Gate.unary_dual (j : J) (u : Source I J) (f : Bool → Bool)
    (h : u ≠ .work j) : (Gate.unary j u f h).Dual :=
  fun _ => rfl

theorem Gate.binary_dual (j : J) (u v : Source I J) (f : Bool → Bool → Bool)
    (h : u ≠ .work j) (e : v ≠ .work j) : (Gate.binary j u v f h e).Dual := by
  intro k
  change (if k = 0 then u else v) = (if (if k = 0 then 0 else 1) = 0 then u else v)
  refine if hk : k = 0 then ?_ else ?_
  · subst k
    rfl
  · simp only [ite_eq_right hk, ite_eq_right (show (1 : Fin 5) ≠ 0 by decide)]

theorem ripple_dual (g : Ripple.Gate r) : (ripple g).Dual := by
  cases g with
  | step i f =>
    exact Gate.binary_dual _ _ _ _ ((ripple (.step i f)).safe 0) ((ripple (.step i f)).safe 1)
  | copy => exact Gate.unary_dual _ _ _ _

theorem wide_dual (g : Ripple.Gate (r+1)) : (wide g).Dual :=
  (ripple_dual g).mount _

theorem skip_dual (g : Forest.Screen.Skip r) : (skipGate g).Dual := by
  cases g with
  | lower g => exact (wide_dual g).mount _
  | upper g => exact (wide_dual g).mount _

theorem tap_dual (s : Hash.Seed r) (t : Hash.Tap r) : (tapGate s t).Dual := by
  unfold tapGate
  cases tapSrc t <;> exact Gate.unary_dual _ _ _ _

theorem row_dual (g : Forest.Screen.Row r) : (rowGate g).Dual := by
  cases g with
  | tap s t => exact (tap_dual s t).mount _
  | test j w g => exact (ripple_dual g).mount _

theorem array_dual (g : Forest.Screen.Stage (Forest.Screen.Row r) L) :
    (arrayGate g).Dual := by
  cases g with
  | one i g => exact (row_dual g).mount _
  | gather g => exact (ripple_dual g).mount _

end PathPrinting.Physical.LocalBit
