module

public import PathPrinting.FrameTick

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid SimpleGraph Scribe

variable {V I : Type} [DecidableEq V] [Fintype V] (C : Scheme) (G : SimpleGraph V)
  (c : V → ℕ) (slots : List I) (d : ℕ) (D : SimpleGraph V) (read : Fetch V I) (x y : V)

abbrev baseline :=
  Script.runner (C.build G c slots d) (Script.fuel d) C.fee

abbrev model := runner (reference C G c slots d) C.fee

theorem writer_run (k : ℕ) :
    ((model C G c slots d).writer D read).run k ((model C G c slots d).start D x y) =
    ((baseline C G c slots d).writer D read).run k ((baseline C G c slots d).start D x y) := by
  rw [← lift_run _ (writer_step C G c slots d D read),
      ← lift_run _ (loader_step C G c slots d D read)]
  exact congrArg (fun p => (Script.step.surcharge 1).run k p)
    (render_start C G c slots d D read x y)

/-- Every failed dry run is unobservable except for its debit and
missing slip. Successful runs give the same flags and length. -/
theorem attempt_eq (n m : ℕ) :
    (model C G c slots d).attempt D read x y n m =
      (baseline C G c slots d).attempt D read x y n m := by
  funext e f j
  dsimp only [Runner.attempt]
  rw [dry_eq,dry_eq,surcharge_run,surcharge_run,writer_run]
  rfl

def source {S : Type} (r : Runner V I S) :=
  beginAt (vertices (r.writer D read)) x (r.start D x y)

/-- Equality before projection to successful runs, at every tick
fuel and every residual budget. Includes interruption of the first write. -/
theorem source_eq (k m : ℕ) :
    (source D read x y (model C G c slots d)).limited k none m =
      (source D read x y (baseline C G c slots d)).limited k none m := by
  let r := model C G c slots d
  let q := baseline C G c slots d
  have hl := lift_limited _ (lift_beginAt _
    (lift_vertices _ (writer_step C G c slots d D read)) x (r.start D x y)) k none m
  have hr := lift_limited _ (lift_beginAt _
    (lift_vertices _ (loader_step C G c slots d D read)) x (q.start D x y)) k none m
  refine hl.symm.trans (Eq.trans ?_ hr)
  change (beginAt (vertices (Script.step.surcharge 1)) x
    (render C G c slots d D read (start d x y))).limited k none m = _
  rw [render_start]
  rfl

end PathPrinting.Electrical.Spool
