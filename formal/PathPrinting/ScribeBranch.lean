module

public import PathPrinting.ScribeTest
public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V I : Type} {S : I → Type}
  (first : Paid I) (program : ∀ i, Scribe V (S i)) (start : ∀ i, S i)

abbrev Phases (S : I → Type) := Option (Σ i, S i)

/-- A first measurement chooses the state space for the remaining ticks. -/
def branch : Scribe V (Phases S)
  | none => first.send fun i => .inr (none,some ⟨i,start i⟩)
  | some ⟨i,x⟩ => (program i x).send (liftTick fun y => some ⟨i,y⟩)

theorem branch_run (k : ℕ) :
    (branch first program start).run (k+1) none =
      first.seq (fun i => (program i).run k (start i)) := by
  rw [run_succ,branch,Paid.seq_send]
  congr 1
  funext i
  rw [respond_none]
  exact lift_run (step := program i) (step' := branch first program start)
    (fun y => some ⟨i,y⟩) (fun _ => rfl) k (start i)

def visible (w : Option Bool × List V) : Option (List V) :=
  if w.1 = some true then some w.2 else none

/-- A machine that always finishes in the unbounded law has exactly
the timed law after projecting away unfinished output. `limited` itself
preserves the prefix already written. -/
theorem visible_eq {R : Type} {step : Scribe V R} {k : ℕ} {x : R} {p : Paid (List V)}
    (h : step.run k x = p.send Retry.done) (m : ℕ) :
    (step.limited k x m).send visible = p.timeout m := by
  let g : Option (Bool × List V) → Option (List V) :=
    fun z => z.bind (fun w => if w.1 then some w.2 else none)
  have hg : (visible (V := V)) = fun w => g (observe w) := by
    funext w
    rcases w with ⟨_|(_|_),l⟩ <;> rfl
  rw [hg,← Paid.send_send,limited_eq,h,Paid.timeout_send,Paid.send_send]
  have hid : (fun z : Option (List V) => g (z.map Retry.done)) = fun z => z := by
    funext z
    cases z <;> rfl
  rw [hid,Paid.send_id]

end PathPrinting.Scribe
