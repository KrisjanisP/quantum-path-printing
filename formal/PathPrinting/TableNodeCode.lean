module

public import PathPrinting.TableRun

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Recipe.post_post {X Y Z : Type} {P : Pricing} (t : Recipe P X)
    (f : X → Y) (g : Y → Z) :
    (t.post f).post g = t.post (fun x => g (f x)) := by
  unfold post
  induction t with
  | stop => rfl
  | reserve _ _ ih => simp only [follow,ih]
  | ask _ _ _ _ ih => simp only [follow,ih]

namespace Balls.Table.Engine
variable {V : Type} [LinearOrder V] {A R m : ℕ} {ask : Node V} {Q : Pricing}
  (E : Engine Q ask)

/-- Structural single-node property, stronger than equality of the
reply law. The deterministic continuation cannot issue a second node. -/
def One (A : ℕ) {W : Type} (t : Recipe Q W) :=
  (∃ w, t = .stop w) ∨ ∃ X Y, X.card ≤ A ∧ Y.card ≤ A ∧
    ∃ f : Reply V → W, t = (E.node X Y).post f

theorem running_one (a : Desk V R m) (n : ℕ) (x y : V) (rest : Stream.Stack V)
    {s : State V} (hs : Live A R m s) : E.One A (E.running (A := A) a n x y rest s).1 := by
  cases s with
  | enter j X Y fs =>
    cases j with
    | zero => exact Or.inl ⟨_,rfl⟩
    | succ j =>
      obtain ⟨hx,hy,_⟩ := hs
      refine Or.inr ⟨X,Y,hx,hy,?_⟩
      simp only [running,output,combine,issue,Recipe.post_post]
      exact ⟨_,rfl⟩
  | leave g fs =>
    cases fs with
    | nil => exact Or.inl ⟨_,rfl⟩
    | cons f fs => cases f <;> exact Or.inl ⟨_,rfl⟩

theorem cycle_one (w : Work V A R m) : E.One A (E.cycle w).1 := by
  rw [cycle]
  split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · split
    · exact Or.inl ⟨_,rfl⟩
    · exact E.running_one _ _ _ _ _ (unpack_live _)

end Balls.Table.Engine
end PathPrinting
