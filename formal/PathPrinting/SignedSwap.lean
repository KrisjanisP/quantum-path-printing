module

public import PathPrinting.EdgeProjector
public import PathPrinting.SwapQuery

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots

variable {A E D : Type} {d : ℕ}

def mate (A E D : Type) : Equiv.Perm (Idx A E D) where
  toFun
    | .inl a => .inl a
    | .inr (.inl (e, t)) => .inr (.inl (e, !t))
    | .inr (.inr s) => .inr (.inr s)
  invFun
    | .inl a => .inl a
    | .inr (.inl (e, t)) => .inr (.inl (e, !t))
    | .inr (.inr s) => .inr (.inr s)
  left_inv i := by
    rcases i with a | ⟨e, t⟩ | s
    · rfl
    · cases t <;> rfl
    · rfl
  right_inv i := by
    rcases i with a | ⟨e, t⟩ | s
    · rfl
    · cases t <;> rfl
    · rfl

theorem mate_twice (i : Idx A E D) : mate A E D (mate A E D i) = i :=
  (mate A E D).left_inv i

def pinBit : Idx A E D → Bool
  | .inl _ => true
  | .inr _ => false

def signed (f : Word d → Word d) (pin : Word d → Bool)
    (x : Word d × Word d → ℝ) : Word d × Word d → ℝ :=
  let y := Ripple.permute (exchange f) x
  fun z => if pin z.1 then y z else -y z

theorem signed_eq [Fintype A] [Fintype E] [Fintype D]
    (e : Idx A E D ↪ Word d) (f : Word d → Word d) (pin : Word d → Bool)
    (hf : ∀ i, f (e i) = e (mate A E D i))
    (hp : ∀ i, pin (e i) = pinBit i) (x : Space A E D) :
    signed f pin (Ripple.inject (clean e) (fun i => x i)) =
      Ripple.inject (clean e) (fun i => Reflection.reflect (edgeProjector A E D) x i) := by
  classical
  unfold signed
  rw [exchange_wave e f (mate A E D) mate_twice hf]
  funext z
  by_cases hz : ∃ i, clean e i = z
  · obtain ⟨i, rfl⟩ := hz
    rw [Ripple.inject_apply, Ripple.inject_apply]
    rw [show (clean e i).1 = e i from rfl, hp i]
    rcases i with a | ⟨edge, t⟩ | s
    · simp [pinBit, Ripple.permute, mate, Reflection.reflect, edgeProjector, edgeMap, edgeCoord]
      ring
    · cases t <;> simp [pinBit, Ripple.permute, mate, Reflection.reflect, edgeProjector, edgeMap, edgeCoord] <;> ring
    · simp [pinBit, Ripple.permute, mate, Reflection.reflect, edgeProjector, edgeMap, edgeCoord]
  · simp [Ripple.inject, Function.extend_apply' _ _ _ hz]

end PathPrinting.Physical
