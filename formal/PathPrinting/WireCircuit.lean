module

public import PathPrinting.WireBranch

@[expose] public section
noncomputable section
namespace PathPrinting.Ripple
open Comparison
variable {b k : ℕ} {H : Type} [NormedAddCommGroup H]

/-- One incoming enable bit, one continuation bit per stage, and the
flag, comparison, carry, walk-control and slot registers in `Frame`. -/
abbrev Bank (b k : ℕ) (H : Type) := Bool → (Fin k → Bool) → Frame b k H

def pack (x : Bool → Wave b k H) : Bank b k H :=
  fun e a => if a = (fun _ => false) then liftFrame (x e) else 0

theorem lift_zero : liftFrame (0 : Wave b k H) = 0 := by
  funext f
  exact load_zero

private theorem clear_cons (l : Bool) (a : Fin k → Bool) :
    (Fin.cons l a : Fin (k+1) → Bool) = (fun _ => false) ↔
      l = false ∧ a = (fun _ => false) := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0,funext (fun i => by simpa using congrFun h i.succ)⟩
  · rintro ⟨rfl,rfl⟩
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i

variable [InnerProductSpace ℝ H]

/-- The incoming enable controls only this stage. XOR `enable AND
NOT output_flag` into the next enable and pass that wire to the tail.
Here `l` indexes its value after the XOR. -/
def Stage.enter (p : Stage b) (U : H →L[ℝ] H) (x : Bank b (k+1) H)
    (e q : Bool) : Bank b k H := fun l a =>
  let v := x e (Fin.cons (l ^^ (e && !q)) a)
  if e then p.run U v q else fun f => v (Fin.cons q f)

def route (m : ℕ) (U : H →L[ℝ] H) (x : Bool → Wave b (k+1) H)
    (e q l : Bool) : Wave b k H :=
  if l = (e && !q) then
    if e then branch b m k U q (x e) else fun f => x e (Fin.cons q f)
  else 0

private theorem stage_zero {m : ℕ} (hm : m < 2^b) (U : H →L[ℝ] H) (q : Bool) :
    (stage b m k).run U (0 : Frame b (k+1) H) q = 0 := by
  simpa only [lift_zero,map_zero] using stage_eq hm k U 0 q

theorem enter_eq {m : ℕ} (hm : m < 2^b) (U : H →L[ℝ] H)
    (x : Bool → Wave b (k+1) H) (e q : Bool) :
    (stage b m k).enter U (pack x) e q = pack (route m U x e q) := by
  funext l a
  cases e <;> cases q <;> cases l <;> by_cases ha : a = (fun _ => false) <;>
    simp [Stage.enter,pack,clear_cons,route,ha,lift_zero,stage_zero hm,stage_eq hm] <;> rfl

/-- The active bit and the output flag don't change while executing
the tail. A second XOR therefore clears this level's continuation bit. -/
def leave (y : Bool → Bool → Bank b k H) : Bank b (k+1) H :=
  fun e a f => y e (f 0) (a 0 ^^ (e && !(f 0))) (Fin.tail a) (Fin.tail f)

def enabled (T : Wave b k H →ₗ[ℝ] Wave b k H) (x : Bool → Wave b k H)
    (e : Bool) := if e then T (x e) else x e

theorem leave_eq (m : ℕ) (U : H →L[ℝ] H) (x : Bool → Wave b (k+1) H)
    (T : Wave b k H →ₗ[ℝ] Wave b k H) :
    leave (fun e q => pack (enabled T (route m U x e q))) =
      pack (enabled (stack (branch b m k U true) (T.comp (branch b m k U false))) x) := by
  funext e a f
  obtain ⟨⟨l,a⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).surjective a
  obtain ⟨⟨q,f⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).surjective f
  change leave _ e (Fin.cons l a) (Fin.cons q f) = pack _ e (Fin.cons l a) (Fin.cons q f)
  cases e <;> cases q <;> cases l <;> by_cases ha : a = (fun _ => false) <;>
    simp [leave,pack,clear_cons,route,enabled,ha,stack,liftFrame,load_zero]

end PathPrinting.Ripple
