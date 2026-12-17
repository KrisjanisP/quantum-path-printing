module

public import PathPrinting.ArborGateView
public import PathPrinting.ArborGateRipple

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest.Screen
variable {r : ℕ}

def hashBank (r : ℕ) : Hash.Bits r ≃ Bits (Fin r) where
  toFun := hashWord
  invFun v i := if v i then 1 else 0
  left_inv x := by
    have h (z : ZMod 2) : (if decide (z ≠ 0) then 1 else 0 : ZMod 2) = z := by
      fin_cases z <;> rfl
    exact funext fun i => h (x i)
  right_inv v := by
    have h (b : Bool) : decide ((if b then 1 else 0 : ZMod 2) ≠ 0) = b := by
      cases b <;> rfl
    exact funext fun i => h (v i)

def tapGate (s : Hash.Seed r) (t : Hash.Tap r) : Gate (Fin r) (Fin r) :=
  match tapSrc t with
  | none => Gate.unary (tapDst t) .low (fun _ => tapFlag s t) (by simp)
  | some i => Gate.unary (tapDst t) (.input i) (fun b => tapFlag s t && b) (by simp)

theorem tap_act (s : Hash.Seed r) (t : Hash.Tap r) (x y : Hash.Bits r) :
    (tapGate s t).act (hashWord x) (hashWord y) = hashWord (y + Hash.contribution t s x) := by
  rw [hashWord_contribution,tapGate]
  cases tapSrc t with
  | none => rw [Gate.unary_act]; simp
  | some i => rfl

abbrev RowRail (r : ℕ) := Fin r ⊕ Rail (r+1)

def rowBank (r : ℕ) : RowStore r × Bool ≃ Bits (RowRail r) :=
  (Equiv.prodAssoc _ _ _).trans (join (hashBank r) (rail (r+1)))

def windowPlace (r j w : ℕ) : Place (Fin (r+1)) (Rail (r+1)) (Fin r) (RowRail r) where
  put := .inr
  inj := Sum.inr_injective
  view i := (windowSrc r j w i).elim .low fun k => .work (.inl k)
  sep i l := by cases windowSrc r j w i <;> simp

theorem window_fits (x y : Hash.Bits r) (j w : ℕ) :
    (windowPlace r j w).Fits (binaryWord (Hash.window y j w)) (hashWord x)
      (glue (hashWord y)) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i z
    change _ = (Hash.window y j w).val.testBit i.val
    rw [window_bit]
    dsimp only [windowPlace]
    cases windowSrc r j w i <;> rfl
  · rintro a b (i|l) h
    · rfl
    · exact False.elim (h l rfl)

def rowGate : Row r → Gate (Fin r) (RowRail r)
  | .tap s t => (tapGate s t).mount (left _ _ _)
  | .test j w g => (ripple g).mount (windowPlace r j w)

theorem row_act (x : Hash.Bits r) (g : Row r) (z : RowStore r × Bool) :
    (rowGate g).act (hashWord x) (rowBank r z) = rowBank r (g.act x z) := by
  obtain ⟨⟨y,c⟩,b⟩ := z
  cases g with
  | tap s t =>
    exact ((left_fits (hashWord x) (rail (r+1) (c,b))).act (tapGate s t) (hashWord y)).trans
      (congrArg (fun v => glue v (rail (r+1) (c,b))) (tap_act s t x y))
  | test j w g =>
    exact ((window_fits x y j w).act (ripple g) (rail (r+1) (c,b))).trans
      (congrArg (glue (hashWord y)) (ripple_act _ _ _))

end PathPrinting.Physical.LocalBit
