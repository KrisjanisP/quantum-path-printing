module

public import PathPrinting.RowProduct
public import PathPrinting.FirstInvoice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph MeasureTheory Confidence Schedule
open scoped PathPrinting.GraphFlow Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]

set_option synthInstance.maxSize 512

theorem query_prob (n k : ℕ)
    (d : (Q.FreshTest k → Fin n → Bool) × (Q.FreshRow → Fin k → Option G.edgeSet)) :
    ((Q.freshLaw k).map (Q.takeQuery n k)).toPMF d =
      (∏ i, Confidence.rowPMF (Confidence.trials (Q.mean i.2) (Q.mean_range i.2)) n (d.1 i)) *
        ∏ j, ∏ t, Q.pmf j.2 (d.2 j t) := by
  rw [Measure.toPMF_apply, Measure.map_apply (Q.measurable_takeQuery n k) (measurableSet_singleton d)]
  have hset : (Q.takeQuery n k) ⁻¹' {d} =
      (takeSlots n ⁻¹' {d.1}) ×ˢ (takeSlots k ⁻¹' {d.2}) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, takeQuery]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
  rw [hset, freshLaw, Measure.prod_prod]
  rw [← Measure.map_apply (measurable_takeSlots n) (measurableSet_singleton d.1),
    ← Measure.map_apply (measurable_takeSlots k) (measurableSet_singleton d.2)]
  change ((Measure.infinitePi (fun i : Q.FreshTest k =>
    Confidence.trials (Q.mean i.2) (Q.mean_range i.2))).map (takeSlots n)).toPMF d.1 *
    ((Measure.infinitePi (fun a : Q.FreshRow =>
      Measure.infinitePi (fun _ : ℕ => (Q.pmf a.2).toMeasure))).map
        (takeSlots k)).toPMF d.2 = _
  rw [Confidence.rows_prob, Confidence.rows_prob]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Confidence.row_prob, PMF.toMeasure_toPMF]

end PathPrinting.Forest.Search
