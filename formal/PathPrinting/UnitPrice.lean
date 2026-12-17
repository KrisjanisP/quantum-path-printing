module

public import PathPrinting.QueryMenu

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Schedule.steps_pos {J : ℕ} (a : ℕ) (h : 2 ≤ J) :
    0 < Schedule.steps J a := by
  rw [Schedule.steps, Comparison.walk_steps]
  have hb := (Slots.precisionStages_bounds J a h).1
  have : 1 < J * (a + 2) := by nlinarith
  omega

namespace Forest.Search

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

omit [Fintype V] in
theorem testSteps_pos (i : Q.Test) : 0 < Q.testSteps i := by
  rcases i with t | ⟨i, t | t⟩
  · exact Schedule.steps_pos 11 (ComponentTest.atClock_ge t)
  · exact Schedule.steps_pos 11 (by have := Schedule.tick_ge i; omega)
  · exact Schedule.steps_pos 17 (longClock_ge i)

omit [Fintype V] in
theorem slotPrice_mul {r : ℕ} (n : ℕ) (i : MemberIndex Q.K r) :
    Q.slotPrice n i = n * Q.slotPrice 1 i := by
  cases i <;> simp [slotPrice]

omit [Fintype V] in
theorem slotPrice_pos {r : ℕ} (i : MemberIndex Q.K r) :
    0 < Q.slotPrice 1 i := by
  rcases i with t | ⟨i, t⟩
  · simpa [slotPrice] using Schedule.steps_pos 11 (ComponentTest.atClock_ge t)
  · simpa [slotPrice] using
      Schedule.steps_pos 11 (show 2 ≤ 4 * Schedule.tick i by
        have := Schedule.tick_ge i
        omega)

end Forest.Search
end PathPrinting
