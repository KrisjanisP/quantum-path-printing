module

public import PathPrinting.BallBase
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} [Fintype V] [LinearOrder V]

open Classical in
def localTail (G : SimpleGraph V) (limit : ℕ) (x y : V) : ℕ → List V
  | 0 => []
  | r+1 =>
    match explore G limit (fun _ => True) x r with
    | none => []
    | some S =>
      if y ∈ S then localTail G limit x y r
      else
        let N := S.filter (fun u => G.Adj u y)
        if h : N.Nonempty then localTail G limit x (N.min' h) r ++ [y]
        else []

theorem localTail_spec {G : SimpleGraph V} {limit r : ℕ} {x y : V}
    (hc : (vertices G x r).card ≤ limit) (hy : near G x r y) :
    ∃ w : G.Walk x y, w.length = G.dist x y ∧
      localTail G limit x y r = w.support.tail := by
  classical
  induction r generalizing y with
  | zero =>
    have h : y = x := by
      have hm := (mem_vertices G x 0 y).2 hy
      simpa [vertices_zero] using hm
    subst y
    exact ⟨Walk.nil, by simp, by simp [localTail]⟩
  | succ r ih =>
    have hsub : vertices G x r ⊆ vertices G x (r+1) := by
      intro z hz
      exact (mem_vertices _ _ _ _).2 (((mem_vertices _ _ _ _).1 hz).mono (by omega))
    have hc' : (vertices G x r).card ≤ limit := (Finset.card_le_card hsub).trans hc
    have he := explore_complete G limit (fun _ => True) x r hc' (by simp)
    rw [localTail, he]
    dsimp only
    by_cases hm : y ∈ vertices G x r
    · rw [ite_eq_left hm]
      exact ih hc' ((mem_vertices _ _ _ _).1 hm)
    · rw [ite_eq_right hm]
      have hex : ∃ u ∈ vertices G x r, G.Adj u y := by
        have hv : y ∈ expand G (vertices G x r) := by
          rw [expand_vertices]
          exact (mem_vertices _ _ _ _).2 hy
        simp only [expand, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hv
        exact hv.resolve_left hm
      have hn : ((vertices G x r).filter (fun u => G.Adj u y)).Nonempty :=
        Finset.filter_nonempty_iff.mpr hex
      rw [dite_eq_left hn]
      let u := ((vertices G x r).filter (fun u => G.Adj u y)).min' hn
      have hu : u ∈ vertices G x r ∧ G.Adj u y :=
        Finset.mem_filter.mp (Finset.min'_mem _ hn)
      obtain ⟨w, hw, ht⟩ := ih hc' ((mem_vertices _ _ _ _).1 hu.1)
      refine ⟨w.concat hu.2, ?_, ?_⟩
      · have hd : G.dist x y = r+1 := by
          have hnot : ¬ near G x r y := fun h => hm ((mem_vertices _ _ _ _).2 h)
          have hh := hy.2
          have hl : r < G.dist x y := by
            by_contra h
            exact hnot ⟨hy.1, by omega⟩
          omega
        have hu' := ((mem_vertices _ _ _ _).1 hu.1).2
        have hdist := G.dist_le (w.concat hu.2)
        simp only [Walk.length_concat] at hdist ⊢
        omega
      · simpa only [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil w)]
          using congrArg (fun t => t ++ [y]) ht

end PathPrinting.Balls
