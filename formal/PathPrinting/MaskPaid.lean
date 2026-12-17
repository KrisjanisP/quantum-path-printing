module

public import PathPrinting.PairDigits
public import PathPrinting.PayRow
public import PathPrinting.UniformRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Forest SeedWalk Paid Electrical SimpleGraph

def draw (l r : ℕ) : Paid (Fin l → Fin r → Bool) :=
  ticket (uniformSymbol (Fin l → Fin r → Bool)) (l*r)

theorem draw_law (l r : ℕ) :
    (draw l r).map Prod.fst = uniformSymbol (Fin l → Fin r → Bool) := by
  simp only [draw,ticket,PMF.map_comp,Function.comp_def]
  exact PMF.map_id _

theorem draw_runs {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (l r : ℕ) :
    Builds (Shot G c) (draw l r) ∧ Bound (draw l r) (l*r) := by
  constructor
  · let e : (Fin l → Fin r → Bool) ≃ (Fin (l*r) → Bool) :=
      (Equiv.curry _ _ _).symm.trans (Equiv.piCongrLeft (fun _ => Bool) finProdFinEquiv)
    have ht (n : ℕ) : Builds (Shot G c) (flipTape n) := by
      induction n with
      | zero => exact Builds.ret _ _
      | succ n ih =>
        rw [flipTape]
        exact (Builds.ask (Shot.flip (G := G) (c := c))).seq fun b =>
          ih.send (Fin.cons (α := fun _ : Fin (n+1) => Bool) b)
    have he : (flipTape (l*r)).send e.symm = draw l r := by
      rw [draw,flipTape_eq,← fairWord_decode e]
      simp only [ticket,Paid.send,PMF.map_comp]
      rfl
    rw [← he]
    exact (ht (l*r)).send e.symm
  · intro y hy
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact le_rfl

open MeasureTheory ProbabilityTheory in
theorem draw_meets {l r : ℕ} (P : (Fin l → Fin r → Bool) → Prop) {δ : ℝ}
    (h : SeedWalk.chance {w | ¬P w} ≤ δ) : Meets (draw l r) P (l*r:ℕ) δ := by
  classical
  let _ : MeasurableSpace (Fin l → Fin r → Bool) := ⊤
  let _ : MeasurableSingletonClass (Fin l → Fin r → Bool) := ⟨fun _ => trivial⟩
  unfold Meets Confidence.miss draw ticket uniformSymbol
  rw [PMF.toOuterMeasure_map_apply]
  have hs : (fun a : Fin l → Fin r → Bool => (a, l*r)) ⁻¹'
      {y : (Fin l → Fin r → Bool) × ℕ | ¬ (P y.1 ∧ (y.2 : ℝ) ≤ (l*r:ℕ))} =
      {a | ¬ P a} := by ext a; simp
  rw [hs, ← PMF.toMeasure_apply_eq_toOuterMeasure, Measure.toPMF_toMeasure]
  exact h

end PathPrinting.Blocks.Thin
