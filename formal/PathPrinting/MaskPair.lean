module

public import PathPrinting.MaskPaid
public import PathPrinting.TreeLaunch

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Forest SeedWalk Paid Kruskal

open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem pair_risk {j l r : ℕ} (P : (Fin (j+l) → Fin r → Bool) → Prop) :
    Confidence.miss (seeds (draw j r) (draw l r)) (fun z => P (Fin.append z.1 z.2)) =
      SeedWalk.chance {w | ¬ P w} := by
  classical
  let A := Fin j → Fin r → Bool
  let B := Fin l → Fin r → Bool
  let W := Fin (j+l) → Fin r → Bool
  let e : A × B ≃ W := Fin.appendEquiv j l
  have hu (C : Type) [Fintype C] [Nonempty C] (c : C) :
      uniformSymbol C c = (Fintype.card C : ℝ≥0∞)⁻¹ := by
    let _ : MeasurableSpace C := ⊤
    let _ : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
    simp [uniformSymbol, Measure.toPMF_apply, uniformOn_univ]
  have hseeds : seeds (draw j r) (draw l r) =
      (uniformSymbol A).bind (fun a => (uniformSymbol B).map (Prod.mk a)) := by
    change _ = (uniformSymbol (Fin j → Fin r → Bool)).bind
      (fun a => (uniformSymbol (Fin l → Fin r → Bool)).map (Prod.mk a))
    rw [← draw_law j r, ← draw_law l r, PMF.bind_map]
    simp only [Kruskal.seeds, PMF.map_comp, Function.comp_def]
  have hprod : seeds (draw j r) (draw l r) = uniformSymbol (A × B) := by
    rw [hseeds]
    apply PMF.ext
    intro z
    rw [PMF.bind_apply, tsum_eq_single z.1]
    · rw [PMF.map_apply, tsum_eq_single z.2]
      · simp only [hu, Prod.mk.eta, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
        rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
      · intro b hb
        have hn : z ≠ (z.1,b) := fun h => hb (congrArg Prod.snd h).symm
        simp [hn]
    · intro a ha
      have hn (b : B) : z ≠ (a,b) := fun h => ha (congrArg Prod.fst h).symm
      simp [PMF.map_apply, hn]
  have hmap : (seeds (draw j r) (draw l r)).map e = uniformSymbol W := by
    rw [hprod]
    apply PMF.ext
    intro w
    rw [PMF.map_apply, tsum_eq_single (e.symm w)]
    · simp [hu, Fintype.card_congr e]
    · intro z hz
      have hn : w ≠ e z := fun h => hz (e.injective ((e.apply_symm_apply w).trans h)).symm
      simp [hn]
  unfold Confidence.miss
  change ((seeds (draw j r) (draw l r)).toOuterMeasure (e ⁻¹' {w | ¬ P w})).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, hmap]
  let _ : MeasurableSpace W := ⊤
  let _ : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
  unfold uniformSymbol
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, Measure.toPMF_toMeasure]
  rfl

end PathPrinting.Blocks.Thin
