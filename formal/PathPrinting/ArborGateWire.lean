module

public import PathPrinting.ArborGateTap

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Blocks.Triad

variable {b : ℕ} {H : Type}

def scanCode (p : Ripple.Code b) : List (Gate (Unit ⊕ Fin b) (Rail b)) :=
  p.map gatedRipple

def scanLength (p : Ripple.Code b) : ℕ :=
  (scanCode p).length

theorem scanLength_eq (p : Ripple.Code b) : scanLength p = p.length :=
  List.length_map gatedRipple

theorem scanCode_run (p : Ripple.Code b) (e : Bool) (j : Fin (2 ^ b)) (z : Hear b) :
    run (scanInput e j) (scanCode p) (rail b z) =
      rail b (if e then (p.run (j, z)).2 else z) := by
  induction p generalizing z with
  | nil => cases e <;> rfl
  | cons g p ih =>
    change run (scanInput e j) (scanCode p) ((gatedRipple g).act (scanInput e j) (rail b z)) =
      rail b (if e then (Ripple.Code.run p (g.act (j, z))).2 else z)
    rw [gatedRipple_act]
    cases e with
    | false => exact ih z
    | true =>
      change run (scanInput true j) (scanCode p) ((ripple g).act (binaryWord j) (rail b z)) =
        rail b (Ripple.Code.run p (g.act (j, z))).2
      rw [ripple_act, ← listen_eq]
      exact ih (listen j g z)

private theorem run_name (p : Ripple.Code b) (y : Ripple.Label b) : (p.run y).1 = y.1 := by
  induction p generalizing y with
  | nil => rfl
  | cons g p ih =>
    change (Ripple.Code.run p (g.act y)).1 = y.1
    rw [ih]
    rcases y with ⟨j, s, t⟩
    cases g <;> rfl

/-- Pull back along the inverse circuit. The read-only name is unchanged. -/
def scanWave (p : Ripple.Code b) (e : Bool) (x : Ripple.Label b → H) : Ripple.Label b → H :=
  fun y => x (y.1, (rail b).symm
    (run (scanInput e y.1) (scanCode p).reverse (rail b y.2)))

theorem scanWave_eq (p : Ripple.Code b) (e : Bool) (x : Ripple.Label b → H) :
    scanWave p e x = if e then p.wave x else x := by
  funext y
  unfold scanWave
  have hr : (scanCode p).reverse = scanCode p.reverse := List.map_reverse.symm
  rw [hr, scanCode_run, Equiv.symm_apply_apply]
  cases e with
  | false => rfl
  | true =>
    change x (y.1, (Ripple.Code.run p.reverse y).2) = x (Ripple.Code.run p.reverse y)
    exact congrArg x (Prod.ext (run_name p.reverse y).symm rfl)

end PathPrinting.Physical.LocalBit
