module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred

open scoped BigOperators

variable {I D H R : Type} [Fintype I] [Fintype D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Bank (D H : Type) := PiLp 2 (fun _ : D => H)

/-- Address, recorded history and residual work registers. -/
abbrev Joint (I D H : Type) := Bank I (Bank D H)

def yes (out : D → R) (r : R) (v : I → Bank D H) : Joint I D H :=
  letI := Classical.decEq R
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun d => if out d = r then v i d else 0))

def no (out : D → R) (r : R) (v : I → Bank D H) : Joint I D H :=
  letI := Classical.decEq R
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun d => if out d = r then 0 else v i d))

lemma read_inner (out : D → R) (r : R) (v u : I → Bank D H) :
    inner ℂ (yes out r v) (yes out r u) + inner ℂ (no out r v) (no out r u) =
      ∑ i, inner ℂ (v i) (u i) := by
  classical
  simp only [PiLp.inner_apply, yes, no]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : out d = r <;> simp [hd]

omit [InnerProductSpace ℂ H] in
lemma exclusive (out : D → R) (r s : R) (hne : r ≠ s) (v : I → Bank D H)
    (hv : (∑ i, ‖v i‖ ^ 2) = 1) : ‖yes out r v‖ ^ 2 + ‖yes out s v‖ ^ 2 ≤ 1 := by
  classical
  rw [← hv]
  simp only [PiLp.norm_sq_eq_of_L2, yes]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hr : out d = r
  · simp [hr, hne]
  · by_cases hs : out d = s
    · simp [hs, Ne.symm hne]
    · simp [hr, hs]

omit [InnerProductSpace ℂ H] in
lemma yes_norm [DecidableEq R] (out : D → R) (r : R) (v : I → Bank D H) :
    ‖yes out r v‖ ^ 2 = ∑ d, if out d = r then ∑ i, ‖v i d‖ ^ 2 else 0 := by
  classical
  simp only [PiLp.norm_sq_eq_of_L2, yes]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : out d = r <;> simp [hd]

end PathPrinting.Deferred
