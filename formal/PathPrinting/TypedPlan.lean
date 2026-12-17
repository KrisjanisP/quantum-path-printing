module

public import PathPrinting.SharedTimer

@[expose] public section
namespace PathPrinting

/-- A request carries an operation at its declared law and price. -/
structure Inventory where
  price : Pricing
  Item : (X : Type) → PMF X → ℕ → Type
  ok : ∀ {X μ w}, Item X μ w → price X μ w

/-- A timetable that retains the operation behind each random request. -/
inductive Blueprint (P : Inventory) : ℕ → Type → Type 1 where
  | done {d A} (a : A) : Blueprint P d A
  | gap {d A} (w : ℕ) (next : Blueprint P d A) : Blueprint P d A
  | ask {d A X} (p : PMF X) (w : ℕ) (op : P.Item X p w) (next : X → Blueprint P d A) :
      Blueprint P d A
  | call {d j A X} (hj : j < d) (m : ℕ) (child : Blueprint P j X)
      (next : Option X → Blueprint P d A) : Blueprint P d A

namespace Blueprint
variable {P : Inventory}

/-- Forget each operation, keeping its price proof and every continuation. -/
def erase {d : ℕ} {A : Type} : Blueprint P d A → Timetable P.price d A
  | .done a => .done a
  | .gap w t => .gap w t.erase
  | .ask p w op f => .ask p w (P.ok op) fun x => (f x).erase
  | .call hj m child next => .call hj m child.erase fun z => (next z).erase

end Blueprint
end PathPrinting
