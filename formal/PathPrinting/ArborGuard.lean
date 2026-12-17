module

public import PathPrinting.ArborController

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph CutPlan

variable {V : Type} [Fintype V] (b : Setup V) {a : ℕ} (T : ℕ) (z : Symbol V a)
    (lim : Limits) (B : ℕ) (write : Bool)

abbrev Store (V : Type) (lim : Limits) (B : ℕ) := Option (Cell V lim B)

/-- First decode and check the visit budget. A rejected visit makes
no component call. In a dry run suppress the output at the source. -/
def tick (r : Store V lim B) : Script V a (Tick V (Store V lim B)) :=
  match unpack (shape b.s T a) (names V) (tags V a) r with
  | none => .stop (.inl false)
  | some (u,n) =>
    let m := n + Calls.charge (shape b.s T a) u.visit
    if m ≤ B then
      (move b T z u).post fun o =>
        match o with
        | none => .inl true
        | some (y,out) => .inr (if write then out.head? else none,y.store lim B m)
    else .stop (.inl false)

variable {G : SimpleGraph V} (c : V → ℕ) (p : G.Walk b.s b.t)

theorem tick_eq (r : Store V lim B) :
    (tick b T z lim B write r).serve (respond b G c) =
      (loaded b p c T z).tick lim B write r := by
  unfold tick Meter.tick
  erw [lift_unpack p T a lim B r]
  cases unpack (shape b.s T a) (names V) (tags V a) r with
  | none => rfl
  | some d =>
    rcases d with ⟨u,n⟩
    dsimp only [Option.map_some,Meter.guard,Meter.stopped]
    rw [lift_charge]
    by_cases h : n + Calls.charge (shape b.s T a) u.visit ≤ B
    · rw [ite_eq_left h,ite_eq_left h,Dialogue.serve_post]
      erw [← move_eq b T z c p u,Paid.send_send,Paid.send_send]
      congr 1
      funext o
      rcases o with _ | ⟨y,out⟩
      · simp [sendMove,h]
      · cases write <;> rfl
    · rw [ite_eq_right h,ite_eq_right h,Dialogue.serve,Paid.send_ret]
      simp [h]

end PathPrinting.Forest.Arbor
