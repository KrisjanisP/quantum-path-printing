module

public import PathPrinting.CellSwap
public import PathPrinting.RowProduct
public import PathPrinting.Expose

@[expose] public section
noncomputable section
namespace PathPrinting

open MeasureTheory Confidence
open scoped Classical ENNReal
variable {I X : Type} [Fintype I]

theorem factor_swap (p : I → X → ℝ≥0∞) (i : I) (d : I → X) (x : X) :
    p i (d i) * (∏ j, p j (Function.update d i x j)) =
      p i x * (∏ j, p j (d j)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => p j (d j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, p j (Function.update d i x j)) =
      ∏ j ∈ Finset.univ.erase i, p j (d j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [Function.update_self,he,mul_left_comm]

def meanOf {n : ℕ} (x : Fin n → Bool) :=
  sampleMean bit n (fun j => if h : j < n then x ⟨j,h⟩ else false)

variable {Ω : Type} {n : ℕ} {P : Pricing}

theorem expose_rows (q : Menu Ω) (v : (q.Index → Fin n → Bool) → Ω)
    [Fintype q.Index] (p : q.Index → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (reply : ∀ i, (Fin n → Bool) → q.Answer i)
    (hr : ∀ i d, q.read i (v d) = reply i (d i))
    (ok : ∀ i, P (q.Answer i) ((rowPMF (trials (p i) (hp i)) n).map (reply i))
      (q.price i)) :
    Exposes P q ((batch p hp).map (takeSlots n)).toPMF v := by
  intro i
  right
  refine ⟨_,_,fun x d => Function.update d i x,reply i,ok i,?_,?_,?_⟩
  · apply resample _ _ (fun d => d i)
    · intros; simp
    · intros; simp
    · intro x d
      unfold batch
      rw [rows_prob,rows_prob]
      exact factor_swap (fun j => rowPMF (trials (p j) (hp j)) n) i d x
  · intro x d; simp only [hr,Function.update_self]
  · intro j hj x d; simp only [hr,Function.update_of_ne hj]

end PathPrinting
