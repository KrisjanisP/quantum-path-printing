module

public import PathPrinting.SharedBound
public import PathPrinting.Reindex

@[expose] public section
noncomputable section
namespace PathPrinting.Timetable

variable {P : Pricing} {A B C : Type} {d : ℕ}

theorem eval_follow (r : Timetable P d A) (t e i : ℕ)
    (k : Option A → ℕ → ℕ → Recipe P B) (g : B → Recipe P C) :
    (r.eval t e i k).follow g =
      r.eval t e i (fun z u a => (k z u a).follow g) := by
  induction r generalizing t e i with
  | done a => rfl
  | gap w r ih =>
    by_cases hw : t+w ≤ e
    · simp only [eval, hw, ↓reduceIte, Recipe.follow, ih]
    · simp only [eval, hw, ↓reduceIte, Recipe.follow]
  | ask p w ok f ih =>
    by_cases hw : t+w ≤ e
    · simp only [eval, hw, ↓reduceIte, Recipe.follow, ih]
    · simp only [eval, hw, ↓reduceIte, Recipe.follow]
  | call hj m child next ih ih' =>
    by_cases hw : t+1 ≤ e
    · simp only [eval, hw, ↓reduceIte, Recipe.follow]
      rw [ih]
      congr 2
      funext z u a
      split
      · exact ih' z _ _ _ k
      · rfl
    · simp only [eval, hw, ↓reduceIte, Recipe.follow]

theorem logged_eq (r : Timetable P d A) (t e : ℕ) :
    (r.logged t e).follow (fun z => Recipe.stop z.1) = r.run t e := by
  simp only [logged, run, eval_follow, Recipe.follow]

theorem logged_law (r : Timetable P d A) (t e : ℕ) :
    (r.logged t e).law.send Prod.fst = (r.run t e).law := by
  rw [← logged_eq, Recipe.law_follow]
  simp only [Recipe.law, ← Paid.seq_send, Paid.seq_ret]

end PathPrinting.Timetable
