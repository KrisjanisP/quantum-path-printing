module

public import PathPrinting.StreamPower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V S : Type} {G : SimpleGraph V} {s t : V} {q : Scribe V S}
  {k m : ℕ} {x : S} {u δ : ℝ}

def completed (w : Bool × List V) : List V := if w.1 then w.2 else []

theorem completed_iff (w : Option Bool × List V) :
    ShortestOutput G s t ((Scribe.observe w).map completed) ↔ Printed G s t w := by
  rcases w with ⟨_ | (_ | _), l⟩
  · simp [ShortestOutput, Printed, Scribe.observe]
  · simp only [ShortestOutput, Printed, Scribe.observe, Option.map_some, completed,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq, false_and, iff_false]
    rintro ⟨p, _, _, h⟩
    exact p.support_ne_nil h.symm
  · simp [ShortestOutput, Printed, Scribe.observe, completed]

theorem printed_of_completed
    (h : Paid.Meets (((q.run k x).send completed).timeout m)
      (ShortestOutput G s t) u δ) :
    Paid.Meets (q.limited k x m) (Printed G s t) u δ := by
  rw [Paid.timeout_send, ← Scribe.limited_eq, Paid.send_send, Paid.meets_send_iff] at h
  exact h.weaken (fun w hw => (completed_iff w).mp hw) le_rfl le_rfl

end PathPrinting.Forest
