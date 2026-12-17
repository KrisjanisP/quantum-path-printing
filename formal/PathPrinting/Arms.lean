module

public import PathPrinting.WireCut
public import PathPrinting.Witness

@[expose] public section

namespace PathPrinting.GraphFlow

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

/-- A consecutive stretch of new optimum vertices isolates the first step
when its final step is deleted. -/
theorem arm_bridge (p q : G.Walk x y) (hp : Witness p μ) (hμ : 0 < μ)
    (hq : q.length = G.dist x y) {i t : ℕ} (hit : i < t) (ht : t < q.length)
    (hnew : ∀ j, i < j → j ≤ t → p.getVert j ≠ q.getVert j) :
    BridgeCut (G.deleteEdges {stepEdge q t}) (q.getVert i) (q.getVert (i+1)) := by
  classical
  let s := Finset.Ioc i t
  have hw : ∀ j, ∃ g : V → ℝ, j ∈ s →
      g (q.getVert j) = 1 ∧
      (∀ k, k ≤ q.length → k ≠ j → g (q.getVert k) = 0) ∧
      (∀ ⦃u v⦄, G.Adj u v → s(u,v) ≠ stepEdge q (j-1) →
        s(u,v) ≠ stepEdge q j → g u = g v) := by
    intro j
    by_cases hj : j ∈ s
    · have hjs : i < j ∧ j ≤ t := Finset.mem_Ioc.mp hj
      obtain ⟨g,hg⟩ := wire_cut p q hp.1 hq hμ (hp.deletionCount hμ)
        (t := j) (by omega) (hnew j hjs.1 hjs.2)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => False.elim (hj h)⟩
  choose g hg using hw
  let F : V → ℝ := fun v => ∑ j ∈ s, g j v
  have hvertex (k : ℕ) (hk : k ≤ q.length) :
      F (q.getVert k) = if k ∈ s then 1 else 0 := by
    unfold F
    calc
      _ = ∑ j ∈ s, (if j = k then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j = k
        · subst j
          simp [hg k hj]
        · simp [h, (hg j hj).2.1 k hk (Ne.symm h)]
      _ = _ := by simp [eq_comm]
  have hFedge : ∀ k, i < k → k < t →
      F (q.getVert k) = F (q.getVert (k+1)) := by
    intro k hik hkt
    rw [hvertex k (by omega), hvertex (k+1) (by omega)]
    have hk : k ∈ s := Finset.mem_Ioc.mpr ⟨hik, by omega⟩
    have hk' : k+1 ∈ s := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    simp [hk, hk']
  have htransport : ∀ (k : ℕ) ⦃u v⦄, s(u,v) = stepEdge q k →
      F (q.getVert k) = F (q.getVert (k+1)) → F u = F v := by
    intro k u v he hv
    rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (q.getVert k,q.getVert (k+1)))).mp he with he | he
    · have hu := congrArg Prod.fst he
      have hv' := congrArg Prod.snd he
      change u = q.getVert k at hu
      change v = q.getVert (k+1) at hv'
      rw [hu, hv']
      exact hv
    · have hu := congrArg Prod.fst he
      have hv' := congrArg Prod.snd he
      change u = q.getVert (k+1) at hu
      change v = q.getVert k at hv'
      rw [hu, hv']
      exact hv.symm
  refine ⟨fun v => 1-F v, ?_, ?_, ?_⟩
  · dsimp only
    rw [hvertex i (by omega)]
    simp [s]
  · dsimp only
    rw [hvertex (i+1) (by omega)]
    have hi : i+1 ∈ s := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    simp [hi]
  · intro u v hadj hnotfirst
    have hadj' := SimpleGraph.deleteEdges_adj.mp hadj
    have hnotlast : s(u,v) ≠ stepEdge q t := by simpa using hadj'.2
    have hnotfirst' : s(u,v) ≠ stepEdge q i := by
      simpa [stepEdge] using hnotfirst
    have hflat : F u = F v := by
      by_cases he : ∃ k, i < k ∧ k < t ∧ s(u,v) = stepEdge q k
      · obtain ⟨k,hik,hkt,he⟩ := he
        exact htransport k he (hFedge k hik hkt)
      · unfold F
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : i < j ∧ j ≤ t := Finset.mem_Ioc.mp hj
        apply (hg j hj).2.2 hadj'.1
        · intro he'
          have hjm : i < j-1 := by
            by_contra h
            have hjm' : j-1 = i := by omega
            apply hnotfirst'
            simpa [hjm'] using he'
          exact he ⟨j-1, hjm, by omega, he'⟩
        · intro he'
          have hjt : j < t := by
            by_contra h
            have hjt' : j = t := by omega
            apply hnotlast
            simpa [hjt'] using he'
          exact he ⟨j, hj'.1, hjt, he'⟩
    dsimp only
    rw [hflat]

end PathPrinting.GraphFlow
