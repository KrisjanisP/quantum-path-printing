module

public import PathPrinting.TypedTree
public import PathPrinting.TimerRunner

@[expose] public section
namespace PathPrinting.Blueprint
open Timer.Chip

variable {P : Inventory} {A B : Type} {d n w : ℕ}
  (c : Design n (w+1)) (m : ℕ)

/-- The wired timer retains the operation of each request that passes its guard. -/
def wired {d : ℕ} {A : Type} (r : Blueprint P d A) (a : Memory n (w+1)) (j : ℕ)
    (k : Option A → Memory n (w+1) → ℕ → QueueCode P B) : QueueCode P B :=
  match r with
  | .done v => k (some v) a j
  | .gap u r =>
    if u = 0 then .reserve 0 (wired r a j k)
    else
      let x := immediate w m u
      let v := c.exec .spend x a
      let i := j+c.writes .spend x a
      if answer v then .reserve u (wired r v i k)
      else .reserve (residual v) (k none v i)
  | .ask p u op f =>
    if u = 0 then .ask p u op fun z => wired (f z) a j k
    else
      let x := immediate w m u
      let v := c.exec .spend x a
      let i := j+c.writes .spend x a
      if answer v then .ask p u op fun z => wired (f z) v i k
      else .reserve (residual v) (k none v i)
  | .call _ u child next =>
    let x := immediate w m 1
    let v := c.exec .spend x a
    let i := j+c.writes .spend x a
    if answer v then
      let y := immediate w m u
      .reserve 1 (wired child (c.exec .push y v) (i+c.writes .push y v)
        fun z q l =>
          let s := c.exec .pop 0 q
          let l' := l+c.writes .pop 0 q
          if z.isSome || answer s then wired (next z) s l' k else k none s l')
    else .reserve (residual v) (k none v i)

theorem erase_wired (r : Blueprint P d A) (a : Memory n (w+1)) (j : ℕ)
    (k : Option A → Memory n (w+1) → ℕ → QueueCode P B) :
    (r.wired c m a j k).erase = r.erase.wired c m a j (fun z v i => (k z v i).erase) := by
  induction r generalizing a j with
  | done v => rfl
  | gap u r ih | ask p u op r ih =>
    by_cases hz : u = 0
    · simp only [wired,erase,Timetable.wired,hz,↓reduceIte,QueueCode.erase,ih]
    · simp only [wired,erase,Timetable.wired,hz,↓reduceIte]
      split <;> simp only [QueueCode.erase,ih]
  | call hj u child next ih ih' =>
    simp only [wired,erase,Timetable.wired]
    split
    · simp only [QueueCode.erase]
      apply congrArg (Recipe.reserve 1)
      rw [ih]
      apply congrArg (child.erase.wired c m _ _)
      funext z q l
      split <;> simp only [ih']
    · simp only [QueueCode.erase]

end PathPrinting.Blueprint
