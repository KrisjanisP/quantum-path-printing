module

public import PathPrinting.GramPanel

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Panel
open Filter Topology
variable {I X E A : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℕ} {o : X → I → A}

theorem closed {f : ℕ → Place I X T → E} {v : Place I X T → E}
    (h : ∀ j, Valid o (f j))
    (hl : ∀ z, Tendsto (fun j => f j z) atTop (𝓝 (v z))) : Valid o v where
  start x y i := tendsto_nhds_unique_of_eventuallyEq (hl _) (hl _)
    (Eventually.of_forall fun j => (h j).start x y i)
  mass b t x := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun i _ => (hl (b,t,x,i)).norm.pow 2) tendsto_const_nhds
    (Eventually.of_forall fun j => (h j).mass b t x)
  answer t u x y i l ho := tendsto_nhds_unique_of_eventuallyEq
    ((hl _).inner (hl _)) ((hl _).inner (hl _))
    (Eventually.of_forall fun j => (h j).answer t u x y i l ho)
  next t x y := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun i _ => (hl (true,t.castSucc,x,i)).inner (hl (true,t.castSucc,y,i)))
    (tendsto_finsetSum _ fun i _ => (hl (false,t.succ,x,i)).inner (hl (false,t.succ,y,i)))
    (Eventually.of_forall fun j => (h j).next t x y)

variable [Fintype X]

theorem select [FiniteDimensional ℂ E] (f : ℕ → Place I X T → E) (h : ∀ j, Valid o (f j)) :
    ∃ (v : Place I X T → E) (k : ℕ → ℕ), Valid o v ∧ StrictMono k ∧
      ∀ z, Tendsto (fun j => f (k j) z) atTop (𝓝 (v z)) := by
  have hb (j : ℕ) : f j ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact (h j).small
  let _ := FiniteDimensional.proper ℂ E
  obtain ⟨v,_,k,hk,hv⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  exact ⟨v,k,closed (fun j => h (k j)) (tendsto_pi_nhds.mp hv),hk,tendsto_pi_nhds.mp hv⟩

theorem score_limit {Y R : Type} [Fintype Y] [DecidableEq R]
    (out : Y → R) {f : ℕ → Place I X T → Room I X Y T} {v : Place I X T → Room I X Y T}
    (hl : ∀ z, Tendsto (fun j => f j z) atTop (𝓝 (v z))) (x : X) (r : R) :
    Tendsto (fun j => score out (f j) x r) atTop (𝓝 (score out v x r)) := by
  refine tendsto_finsetSum _ fun y _ => ?_
  by_cases hy : out y = r
  · simp only [hy,ite_true]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (((PiLp.continuous_apply 2 _ y).tendsto _).comp
      (hl (false,Fin.last T,x,i))).norm.pow 2
  · simp only [hy,ite_false]
    exact tendsto_const_nhds

end PathPrinting.Deferred.Panel
