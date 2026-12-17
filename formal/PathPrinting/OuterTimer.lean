module

public import PathPrinting.OuterEnd
public import PathPrinting.RequestDeadline
public import PathPrinting.BallDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer.Engine
open SimpleGraph Kruskal Electrical Locality Paid Portal Balls

variable {V E : Type} [DecidableEq V] {M : E → Type} {c : Engine V E M}
  {Q : Pricing} {A B : ℕ}

theorem Runs.builds (h : Runs c Q A B)
    (hi : ∀ e x y a b z, Builds Q (c.ink e x y a b z)) (t : Work V E M) :
    Builds Q (c.step t) := by
  cases t with
  | start k x y => exact Builds.ret Q _
  | loop stack =>
    cases stack with
    | nil => exact Builds.ret Q _
    | cons f rest =>
      cases f with
      | call k x y =>
        cases k with
        | zero =>
          rw [step]
          split <;> exact Builds.ret Q _
        | succ k =>
          rw [step]
          split
          · exact Builds.ret Q _
          · exact (h.cut x y).1.send _
      | submit e x y a b => exact Builds.ret Q _
  | run stack e x y a b m z =>
    cases m with
    | zero => exact Builds.ret Q _
    | succ m =>
      rw [step]
      exact (hi e x y a b z).send _

def Installed (c : Engine V E M) {Q : Pricing} (z : Scribe.Timed Q V (Work V E M)) :=
  (∀ x m, (z x m).Within m) ∧ (∀ x m, (z x m).law = (c.step x).timeout m) ∧
    ∀ k x m, Scribe.execute z k x m = c.step.limited k x m

theorem Runs.install (h : Runs c Q A B)
    (hi : ∀ e x y a b z, Builds Q (c.ink e x y a b z)) :
    ∃ z : Scribe.Timed Q V (Work V E M), Installed c z :=
  Scribe.compile (h.builds hi)

def output (z : Scribe.Timed Q V (Work V E M)) (T k : ℕ) (x y : V) (m : ℕ) :=
  Scribe.execute z (duration T k+2) (.start k x y) m

variable {z : Scribe.Timed Q V (Work V E M)}

theorem Installed.bound (h : Installed c z) (T k : ℕ) (x y : V) (m : ℕ) :
    Bound (output z T k x y m) m := by
  rw [output,h.2.2]
  exact Scribe.limited_bound _ _ _ _

theorem Installed.meets (h : Installed c z) {G : SimpleGraph V} {s t : V} {T k m : ℕ}
    {F δ : ℝ} (hr : Meets (c.execute T k s t) (Printed G s t) F δ) (hm : F ≤ (m : ℝ)) :
    Meets (output z T k s t m) (Forest.Printed G s t) F δ := by
  rw [output,h.2.2]
  exact Balls.limit_print hr hm

end PathPrinting.Blocks.Outer.Engine
