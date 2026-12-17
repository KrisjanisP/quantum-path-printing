module

public import PathPrinting.ArborGateDeck

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {A X : Type} {r l d : ℕ}

/-- Refinement of a whole script on the same registers. Each old local
entry pays for at most five bit updates in aggregate; calls are unchanged. -/
structure Implements (s t : Script A X r l d) : Prop where
  agrees : ∀ O b, t.eval O b = s.eval O b
  bill : Script.Expands 5 s t

namespace Implements
variable {s t u v : Script A X r l d}

theorem refl (s : Script A X r l d) : Implements s s := by
  have h : s.count ≤ s.length := by
    induction s with
    | nil => exact le_rfl
    | cons g s ih => cases g <;> simp only [Script.count,List.length_cons] <;> omega
  exact ⟨fun _ _ => rfl,rfl,by omega⟩

theorem append (a : Implements s t) (b : Implements u v) : Implements (s++u) (t++v) :=
  ⟨fun O c => by rw [Script.eval_append,Script.eval_append,a.agrees,b.agrees],
    a.bill.append b.bill⟩

theorem inverse (a : Implements s t) : Implements s.inverse t.inverse := by
  refine ⟨fun O c => by rw [Script.eval_inverse,Script.eval_inverse,a.agrees],?_⟩
  simpa only [Script.Expands,Script.count_inverse,Script.length_inverse] using a.bill

theorem run (a : Implements s t) (O : A → Word r) :
    (t.run O).2.2 = (s.run O).2.2 ∧
      Reader.Within 5 ((s.run O).1,(s.run O).2.1) ((t.run O).1,(t.run O).2.1) := by
  refine ⟨?_,a.bill.within O O⟩
  funext b
  rw [Script.run_eval,Script.run_eval,a.agrees]

end Implements
end PathPrinting.Physical.LocalBit
