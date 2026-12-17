module

public import PathPrinting.SingleFirst
public import PathPrinting.SearchRecipe
public import PathPrinting.TimedDraw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
open scoped GraphFlow Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]

set_option synthInstance.maxSize 512

/-- First-edge measurement plan with no lookup into a transcript or
an address cache. The price accumulator is settled at the leaf. -/
def directFirst (n k : ℕ) (x y : V) :=
  (Q.firstScan n k x y).direct (Q.drawLaw n k) (Q.draw_allowed n k) (Q.answerPrice n k) 0

theorem directFirst_law (δ : ℝ) (x y : V) :
    (Q.directFirst (Q.scanTrials δ) (Q.freshDraws δ) x y).law = Q.firstCall δ x y := by
  let n := Q.scanTrials δ
  let k := Q.freshDraws δ
  let m := ((Q.freshLaw k).map (Q.takeQuery n k)).toPMF
  let v := Q.display n k
  have hf := fun a => (Q.edge_fresh n k a).1
  have he : marginal (Q.edgeMenu n k) m v = Q.drawLaw n k := funext fun a =>
    (Q.edge_fresh n k a).2
  have ht := (Q.firstScan_once n k x y).direct_law hf (Q.answerPrice n k) 0
    (fun d => by rw [Nat.zero_add]; exact Q.firstScan_work n k x y _)
  have hh : (Q.firstScan n k x y).direct (marginal (Q.edgeMenu n k) m v)
      (marginal_allowed hf) (Q.answerPrice n k) 0 = Q.directFirst n k x y := by
    unfold directFirst
    congr 1
  rw [hh] at ht
  refine ht.trans ?_
  change _ = m.map (fun d => (Q.run (v d).1 (v d).2 x y,Q.firstBill δ x y (v d).1 (v d).2))
  congr 1
  funext d
  simp only [firstScan_eval,Nat.sub_zero,firstBill_eq]
  rfl

theorem directFirst_timed (δ : ℝ) (x y : V) (m : ℕ) :
    let t := (Q.directFirst (Q.scanTrials δ) (Q.freshDraws δ) x y).trim m
    t.Within m ∧ t.law = (Q.firstCall δ x y).timeout m :=
  ⟨Recipe.trim_within _ _, by rw [Recipe.trim_law,directFirst_law]⟩

end PathPrinting.Forest.Search
