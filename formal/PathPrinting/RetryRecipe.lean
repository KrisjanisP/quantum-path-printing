module

public import PathPrinting.Recipe
public import PathPrinting.ScribeBranch

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {P : Pricing}

theorem Retry.build_step {V A S : Type} [Fintype A] [Nonempty A]
    (R : Retry V A S) (hc : Builds P (SeedWalk.uniformCall A))
    (hr : ∀ a, Builds P (R.root a))
    (hp : ∀ a w s, Builds P (R.pass a w s))
    (x : R.State) : Builds P (R.step x) := by
  rcases x with ⟨i, _ | ⟨a,w,j,s⟩⟩
  · cases h : i.val with
    | zero => simpa [Retry.step, h] using Builds.ret P (Sum.inl true : Tick V R.State)
    | succ n => simpa [Retry.step, h] using hc.seq (fun a => (hr a).send (R.beginPass n a))
  · cases h : j.val with
    | zero => simpa [Retry.step, h] using Builds.ret P (R.finish i.val a w false)
    | succ n => simpa [Retry.step, h] using (hp a w s).send (R.advance i.val a w n)

theorem build_branch {V I : Type} {S : I → Type} (first : Paid I)
    (program : ∀ i, Scribe V (S i)) (start : ∀ i, S i)
    (h : Builds P first) (hk : ∀ i x, Builds P (program i x))
    (x : Phases S) : Builds P (branch first program start x) := by
  rcases x with _ | ⟨i,x⟩
  · rw [branch]
    exact h.send _
  · rw [branch]
    exact (hk i x).send _

end PathPrinting.Scribe
