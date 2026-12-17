module

public import PathPrinting.ReverseMove
public import PathPrinting.LongModel
public import PathPrinting.OracleWord

@[expose] public section
namespace PathPrinting.Hidden.Segment
open Physical Forest

variable {K n r : ℕ} {hk : K < n}

def labels (x : Orders hk) : List (Fin n) :=
  List.ofFn fun i : Fin (K+1) => x.val.symm ⟨i.val,by omega⟩

noncomputable def oracle (x : Orders hk) := matrixRaw (chain K x.val)

theorem valid (hK : 0 < K) (x : Orders hk) :
    Instance (chain K x.val) (first hk) (last hk) K := by
  classical
  obtain ⟨p,_⟩ := chain_path x.val (start_rank x) (end_rank x)
  refine ⟨chain_acyclic _ _,fun u => ?_,fun h => ?_,p.reachable,
    chain_dist x.val (start_rank x) (end_rank x)⟩
  · rw [ports_eq_degree]
    exact (chain_degree K x.val u).trans (by decide)
  · have e := congrArg Fin.val h
    exact hK.ne e

theorem unique (x : Orders hk) (p : (chain K x.val).Walk (first hk) (last hk)) (hp : p.IsPath) :
    p.support = labels x := by
  obtain ⟨hl,hi⟩ := chain_support x.val (start_rank x) (end_rank x) p hp
  apply List.ext_getElem
  · rw [p.length_support,hl,labels,List.length_ofFn]
  intro j hj _
  simp only [labels,List.getElem_ofFn]
  apply x.val.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (hi j hj)

theorem labels_at (x : Orders hk) (j : ℕ) (hj : j ≤ K) :
    (labels x)[j]? = some (x.val.symm ⟨j,by omega⟩) := by
  rw [List.getElem?_eq_getElem (by simp [labels]; omega)]
  simp only [labels,List.getElem_ofFn]

/-- The first position inside the reversed segment has a different label. -/
theorem different (hr : 4*r ≤ K) (x : Orders hk) (d : Cuts r) :
    labels x ≠ labels (turn hr x d) := by
  intro h
  have hj : lo d+1 ≤ K := by unfold lo; omega
  have he := congrArg (fun l : List (Fin n) => l[lo d+1]?) h
  simp only [labels_at _ _ hj,Option.some.injEq] at he
  have ha := congrArg (fun u => ((turn hr x d).val u).val) he
  rw [Equiv.apply_symm_apply,turn_val,Equiv.apply_symm_apply,rev_inner] at ha
  exact (gap d).ne ha.symm

end PathPrinting.Hidden.Segment
