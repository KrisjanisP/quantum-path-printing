module

public import PathPrinting.ArborPlan
public import PathPrinting.ScribeRetry

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

/-- Retry instructions whose draws and passes are given by request dialogues. -/
structure Relay {Ω : Type} (q : Menu Ω) (V A S : Type) where
  draw : Dialogue q A
  root : A → Dialogue q Bool
  pass : A → Bool → S → Dialogue q (Tick V S)
  start : S
  source : V
  fuel : ℕ
  count : ℕ

namespace Relay

variable {Ω V A S : Type} {q : Menu Ω}

def toRetry (R : Relay q V A S) (f : ∀ i, Paid (q.Answer i)) : Retry V A S where
  root a := (R.root a).serve f
  pass a w s := (R.pass a w s).serve f
  start := R.start
  source := R.source
  fuel := R.fuel
  count := R.count

abbrev State (R : Relay q V A S) := Office A S R.count R.fuel

/-- Only the pure state updates of this retry are used. -/
def skeleton (R : Relay q V A S) : Retry V A S where
  root _ := Paid.ret false
  pass _ _ _ := Paid.ret (.inl false)
  start := R.start
  source := R.source
  fuel := R.fuel
  count := R.count

def step (R : Relay q V A S) : R.State → Dialogue q (Tick V R.State)
  | (i,none) => match i.val with
    | 0 => .stop (.inl true)
    | j+1 => R.draw.bind fun a => (R.root a).post (R.skeleton.beginPass j a)
  | (i,some (a,w,j,s)) => match j.val with
    | 0 => .stop (R.skeleton.finish i.val a w false)
    | t+1 => (R.pass a w s).post (R.skeleton.advance i.val a w t)

theorem serve_step (R : Relay q V A S) (f : ∀ i, Paid (q.Answer i))
    [Fintype A] [Nonempty A] (hd : R.draw.serve f = SeedWalk.uniformCall A)
    (z : R.State) : (R.step z).serve f = (R.toRetry f).step z := by
  rcases z with ⟨i, _ | ⟨a,w,j,s⟩⟩
  · cases hi : i.val with
    | zero => simp only [step, Retry.step, hi, Dialogue.serve]; rfl
    | succ n =>
      simp only [step, Retry.step, hi, Dialogue.serve_bind, hd]
      exact congrArg (SeedWalk.uniformCall A).seq
        (funext fun a => Dialogue.serve_post f (R.root a) (R.skeleton.beginPass n a))
  · cases hj : j.val with
    | zero => simp only [step, Retry.step, hj, Dialogue.serve]; rfl
    | succ n =>
      simp only [step, Retry.step, hj]
      exact Dialogue.serve_post f (R.pass a w s) (R.skeleton.advance i.val a w n)

end Relay
end PathPrinting.Scribe
