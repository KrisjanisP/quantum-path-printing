module

public import PathPrinting.Recipe
public import PathPrinting.PaidPrepare

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {P : Pricing}

theorem count_recipe {V : Type} {ask : V → V → Paid (Option (V × V))}
    (h : ∀ x y, Builds P (ask x y)) (y : V) (n : ℕ) (x : V) :
    Builds P (countCall ask y n x) := by
  induction n generalizing x with
  | zero => exact Builds.ret P _
  | succ n ih =>
      apply Builds.seq (h x y)
      intro a
      cases a with
      | none => exact Builds.ret P _
      | some e =>
          rcases e with ⟨u, v⟩
          exact (ih v).send _

theorem overloaded_recipe {I : Type} [DecidableEq I]
    {ask : I → Paid (ℕ × ℕ)} (h : ∀ i, Builds P (ask i))
    (b : ℕ) (l : List I) : Builds P (overloadedCall ask b l) := by
  induction l with
  | nil => exact Builds.ret P _
  | cons j l ih =>
      exact (h j).seq (fun a => ih.send (fun result =>
        (if b < a.1 then insert j result.1 else result.1, a.2 + result.2)))

namespace CutPlan

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

theorem prep_recipe (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Paid (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Paid (Option (V × V)))
    (hs : ∀ j a b, Builds P (single j a b))
    (hj : ∀ D a b, Builds P (joint D a b)) :
    Builds P (Q.prepCall x y i A single joint) := by
  unfold prepCall
  apply Builds.seq (overloaded_recipe (fun j => count_recipe (hs j) y _ x) _ _)
  intro result
  exact (count_recipe (hj _) y _ x).send _

end CutPlan
end PathPrinting.Forest
