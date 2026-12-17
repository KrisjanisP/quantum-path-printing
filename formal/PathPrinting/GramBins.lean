module

public import PathPrinting.BranchRead

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred

open scoped BigOperators

variable {D Y H : Type} [Fintype D] [Fintype Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Keep the history coordinates whose label is `y`. -/
def bin (k : D → Y) (y : Y) (v : Bank D H) : Bank D H :=
  letI := Classical.decEq Y
  WithLp.toLp 2 (fun d => if k d = y then v d else 0)

lemma bin_inner (k : D → Y) (v u : Bank D H) :
    ∑ y, inner ℂ (bin k y v) (bin k y u) = inner ℂ v u := by
  classical
  simp only [PiLp.inner_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ y, if k d = y then inner ℂ (v d) (u d) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hd : k d = y <;> simp [bin, hd]
    _ = _ := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [InnerProductSpace ℂ H] in
lemma bin_read {I R : Type} [Fintype I] [DecidableEq R]
    (k : D → Y) (old : D → R) (out : Y → R) (r : R)
    (h : ∀ d, old d = r → out (k d) = r) (v : I → Bank D H) :
    ‖yes old r v‖ ^ 2 ≤ ∑ y, if out y = r then ∑ i, ‖bin k y (v i)‖ ^ 2 else 0 := by
  classical
  have hbins :
      (∑ y, if out y = r then ∑ i, ‖bin k y (v i)‖ ^ 2 else 0) =
        ∑ d, if out (k d) = r then ∑ i, ‖v i d‖ ^ 2 else 0 := by
    calc
      _ = ∑ y, ∑ d, if k d = y then
          (if out (k d) = r then ∑ i, ‖v i d‖ ^ 2 else 0) else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : out y = r
        · simp only [hy, ite_true, PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : k d = y <;> simp [bin, hd, hy]
        · simp only [hy, ite_false]
          symm
          refine Finset.sum_eq_zero fun d _ => ?_
          by_cases hd : k d = y <;> simp [hd, hy]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [yes_norm, hbins]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hd : old d = r
  · simp [hd, h d hd]
  · simp only [hd, ite_false]
    split_ifs
    · exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · exact le_rfl

end PathPrinting.Deferred
