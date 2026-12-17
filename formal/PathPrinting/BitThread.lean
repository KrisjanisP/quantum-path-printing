module

public import PathPrinting.BitTrace
public import PathPrinting.FlatRename

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
variable {V S M : Type} {P : Pricing}

def attach (S : Type) (m : M) : S ↪ S × M :=
  ⟨fun x => (x, m), fun _ _ h => congrArg Prod.fst h⟩

def Threads (r : Flat P V S) (f : S → ℕ)
    (R : Flat P V (S × M)) (F : S × M → ℕ) : Prop :=
  ∀ x m, F (x, m) = f x ∧ ∃ m', R (x, m) = relocate (attach S m') (r x)

theorem Threads.assess_eq {r : Flat P V S} {f : S → ℕ}
    {R : Flat P V (S × M)} {F : S × M → ℕ}
    (h : Threads r f R F) (k : ℕ) (x : S) (m : M) :
    assess R F k (x, m) = assess r f k x := by
  induction k generalizing x m with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hf, m', hr⟩ := h x m
    cases he : r x with
    | halt b w => simp [assess, hr, he, relocate, hf]
    | go v w y => simp [assess, hr, he, relocate, attach, hf, ih]; rfl
    | ask p w ok next => simp [assess, hr, he, relocate, attach, hf, ih]; rfl

theorem Threads.safe_iff {r : Flat P V S} {f : S → ℕ}
    {R : Flat P V (S × M)} {F : S × M → ℕ}
    (h : Threads r f R F) (k : ℕ) (x : S) (m : M) (b : ℕ) :
    Safe R k (x, m) b ↔ Safe r k x b := by
  induction k generalizing x m b with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, m', hr⟩ := h x m
    cases he : r x with
    | halt status w => simp [Safe, hr, he, relocate]
    | go v w y => simp [Safe, hr, he, relocate, attach, ih]; exact fun _ => Iff.rfl
    | ask p w ok next => simp [Safe, hr, he, relocate, attach, ih]; exact fun _ => Iff.rfl

end PathPrinting.Flat
