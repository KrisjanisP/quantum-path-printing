module

public import PathPrinting.RetryRecipe

@[expose] public section
noncomputable section
namespace PathPrinting

variable {P : Pricing} {A X Y : Type} [Fintype A] [Nonempty A]

def Seeded (P : Pricing) (A : Type) [Fintype A] [Nonempty A]
    {X : Type} (p : Paid X) : Prop :=
  Builds P p ∨ ∃ f : A → Paid X, (∀ a, Builds P (f a)) ∧
    p = (SeedWalk.uniformCall A).seq f

theorem Seeded.send {p : Paid X} (h : Seeded P A p) (g : X → Y) :
    Seeded P A (p.send g) := by
  rcases h with h | ⟨f, hf, rfl⟩
  · exact Or.inl (h.send g)
  · right
    refine ⟨fun a => (f a).send g, fun a => (hf a).send g, ?_⟩
    exact Paid.send_seq _ _ _

namespace Scribe

theorem Retry.seeded_step {V S : Type} (R : Retry V A S)
    (hr : ∀ a, Builds P (R.root a))
    (hp : ∀ a w s, Builds P (R.pass a w s))
    (x : R.State) : Seeded P A (R.step x) := by
  rcases x with ⟨i, _ | ⟨a,w,j,s⟩⟩
  · cases h : i.val with
    | zero =>
      left
      simpa [Retry.step, h] using Builds.ret P (Sum.inl true : Tick V R.State)
    | succ n =>
      right
      refine ⟨fun a => (R.root a).send (R.beginPass n a),
        fun a => (hr a).send _, ?_⟩
      simp [Retry.step, h]
  · cases h : j.val with
    | zero =>
      left
      simpa [Retry.step, h] using Builds.ret P (R.finish i.val a w false)
    | succ n =>
      left
      simpa [Retry.step, h] using (hp a w s).send (R.advance i.val a w n)

theorem seeded_branch {V I : Type} {S : I → Type} (first : Paid I)
    (program : ∀ i, Scribe V (S i)) (start : ∀ i, S i)
    (h : Builds P first) (hk : ∀ i x, Seeded P A (program i x))
    (x : Phases S) : Seeded P A (branch first program start x) := by
  rcases x with _ | ⟨i,x⟩
  · rw [branch]
    exact Or.inl (h.send _)
  · rw [branch]
    exact (hk i x).send _

end Scribe
end PathPrinting
