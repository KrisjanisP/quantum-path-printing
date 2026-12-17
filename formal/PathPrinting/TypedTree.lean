module

public import PathPrinting.TypedPlan

@[expose] public section
namespace PathPrinting

/-- A recipe that retains the operation behind each random request. -/
inductive QueueCode (P : Inventory) (A : Type) : Type 1 where
  | stop (a : A)
  | reserve (w : ℕ) (next : QueueCode P A)
  | ask {X : Type} (p : PMF X) (w : ℕ) (op : P.Item X p w) (next : X → QueueCode P A)

namespace QueueCode
variable {P : Inventory} {A B : Type}

def erase : QueueCode P A → Recipe P.price A
  | .stop a => .stop a
  | .reserve w t => .reserve w t.erase
  | .ask p w op f => .ask p w (P.ok op) fun x => (f x).erase

def follow (f : A → QueueCode P B) : QueueCode P A → QueueCode P B
  | .stop a => f a
  | .reserve w t => .reserve w (t.follow f)
  | .ask p w op t => .ask p w op fun x => (t x).follow f

theorem erase_follow (t : QueueCode P A) (f : A → QueueCode P B) :
    (t.follow f).erase = t.erase.follow fun x => (f x).erase := by
  induction t with
  | stop a => rfl
  | reserve w t ih => simp only [follow,erase,Recipe.follow,ih]
  | ask p w op t ih => simp only [follow,erase,Recipe.follow,ih]

end QueueCode
end PathPrinting
