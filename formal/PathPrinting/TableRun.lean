module

public import PathPrinting.TableCharge
public import PathPrinting.TableFlat
public import PathPrinting.BallWorkLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

variable {V : Type} [LinearOrder V] {A R m : ℕ} {ask : Node V} {Q : Pricing}

namespace Engine
variable (E : Engine Q ask)

def timed (A R m : ℕ) : Scribe.Timed Q V (Work V A R m) :=
  fun w d => (E.cycle w).1.trim d

theorem fits (w : Work V A R m) (d : ℕ) : (E.timed A R m w d).Within d :=
  Recipe.trim_within _ _

theorem timed_law (w : Work V A R m) (d : ℕ) :
    (E.timed A R m w d).law = (tick ask A R m w).timeout d := by
  rw [timed,Recipe.trim_law,cycle_law]

theorem execute_eq (k : ℕ) (w : Work V A R m) (d : ℕ) :
    Scribe.execute (E.timed A R m) k w d = (tick ask A R m).limited k w d :=
  Scribe.execute_eq E.timed_law _ _ _

end Engine
end PathPrinting.Balls.Table
