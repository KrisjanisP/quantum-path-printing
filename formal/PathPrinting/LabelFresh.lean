module

public import PathPrinting.SingleLaw
public import PathPrinting.LabelRecipe

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Confidence MeasureTheory
open scoped Classical ENNReal

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} (Q : Search G)
  {r : ℕ}

def labelDraw (T : I → LabelTask V r) (n : ℕ) :
    (i : (Q.labelMenu I r n).Index) → PMF ((Q.labelMenu I r n).Answer i) :=
  fun i => meanLaw (Q.labelMean T i) (Q.label_range T i) n

omit [Fintype I] in
theorem labelAllowed (T : I → LabelTask V r) (n : ℕ)
    (i : (Q.labelMenu I r n).Index) :
    WalkDraw V _ (Q.labelDraw T n i) ((Q.labelMenu I r n).price i) :=
  WalkDraw.label Q T i n

def labelDisplay (I : Type) (r n : ℕ) (d : Q.LabelSlot I r → Fin n → Bool) :
    Q.Reports I r := estimate n (padSlots false d)

theorem labelFresh (T : I → LabelTask V r) (n : ℕ) :
    let m := ((Q.labelLaw T).map (takeSlots n)).toPMF
    ∀ i, Fresh (WalkDraw V) (Q.labelMenu I r n) m (Q.labelDisplay I r n) i ∧
      Dialogue.marginal (Q.labelMenu I r n) m (Q.labelDisplay I r n) i =
        Q.labelDraw T n i := by
  classical
  dsimp only
  intro i
  change Q.LabelSlot I r at i
  let _ : DecidableEq (Q.LabelSlot I r) := Classical.decEq _
  let m := ((Q.labelLaw T).map (takeSlots n)).toPMF
  let p := rowPMF (trials (Q.labelMean T i) (Q.label_range T i)) n
  let put := fun (x : Fin n → Bool) (d : Q.LabelSlot I r → Fin n → Bool) =>
    Function.update d i x
  have hl : p.bind (fun x => m.map (put x)) = m := by
    apply resample _ _ (fun d => d i)
    · intros; simp [put]
    · intros; simp [put]
    · intro x d
      dsimp [m, p, put, labelLaw, batch]
      rw [rows_prob, rows_prob]
      exact factor_swap (fun j => rowPMF (trials (Q.labelMean T j) (Q.label_range T j)) n) i d x
  have hr (j : Q.LabelSlot I r) (d : Q.LabelSlot I r → Fin n → Bool) :
      (Q.labelMenu I r n).read j (Q.labelDisplay I r n d) = meanOf (d j) := rfl
  have hi (x : Fin n → Bool) d :
      (Q.labelMenu I r n).read i (Q.labelDisplay I r n (put x d)) = meanOf x := by
    simp only [hr, put, Function.update_self]
    rfl
  constructor
  · refine ⟨_, p, put, meanOf, ?_, hl, hi, ?_⟩
    · exact Q.labelAllowed T n i
    · intro j hj x d
      change Q.LabelSlot I r at j
      change j ≠ i at hj
      rw [hr, hr]
      change meanOf (Function.update d i x j) = meanOf (d j)
      exact congrArg meanOf (Function.update_of_ne hj x d)
  · exact Dialogue.marginal_eq hl hi

end PathPrinting.Forest.Search
