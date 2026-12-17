module

public import PathPrinting.CellLaw
public import PathPrinting.ScribeTest
public import PathPrinting.LiveWord

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash SeedWalk Terminal
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L) (cut : A → Q.Seeds) (tag : A → Fin L → Seed r)
  (k T a K M : ℕ) (δ : ℝ)

def writer : Scribe.Retry V A (Option (Cell V (memory (Fintype.card V) a) (Q.N^12*T))) where
  root z := (rootCall Q (fun _ : Fin 1 => cut z) D.c T K M δ).send (fun v => v 0)
  pass z := (D.reload (cut z) (tag z)).tick (memory (Fintype.card V) a) (Q.N^12*T)
  start := (Q.start r L).store (memory (Fintype.card V) a) (Q.N^12*T) 0
  source := Q.source
  fuel := 2*(Q.N^12*T)+1
  count := k

variable [Fintype A] [Nonempty A]

theorem writer_law :
    (D.writer cut tag k T a K M δ).law k = D.online cut tag k T a K M δ := by
  let P := D.writer cut tag k T a K M δ
  have hr (z : A) (w : Bool) :
      (P.pass z w).run P.fuel P.start = (D.reload (cut z) (tag z)).run T a w :=
    (D.reload (cut z) (tag z)).tick_run T a w
  have ht : P.test = fun z => (D.reload (cut z) (tag z)).trial T a K M δ := by
    funext z
    simp only [Scribe.Retry.test,hr,trial]
    unfold P writer
    rw [Paid.seq_send]
    rfl
  have he : P.emit = fun z => (D.reload (cut z) (tag z)).emit T a := by
    funext z
    simp only [Scribe.Retry.emit,hr,emit]
    rfl
  change P.law k = _
  rw [Scribe.Retry.law,ht,he]
  rfl

theorem writer_run (f : ℕ) (hf : ((2*(Q.N^12*T)+1)+2)*k+((2*(Q.N^12*T)+1)+1) ≤ f) :
    let P := D.writer cut tag k T a K M δ
    P.step.run f (P.draw k) = (D.online cut tag k T a K M δ).send Scribe.Retry.done := by
  intro P
  rw [← D.writer_law cut tag k T a K M δ]
  exact P.run_eq hf

end PathPrinting.Forest.CutPlan.Meter
