module

public import PathPrinting.GraphFlow
public import PathPrinting.Exit

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open scoped BigOperators
open SimpleGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- The indicator of a connected component has zero gradient on every edge. -/
private lemma component_grad_zero (G : SimpleGraph V) (a : V)
    {u v : V} (h : G.Adj u v) :
    (if G.Reachable a u then (1 : ℝ) else 0) -
      (if G.Reachable a v then 1 else 0) = 0 := by
  classical
  have hr : G.Reachable a u ↔ G.Reachable a v :=
    ⟨fun h₁ => h₁.trans h.reachable, fun h₁ => h₁.trans h.symm.reachable⟩
  split_ifs <;> simp_all

/-- Unit-flow feasibility is precisely graph reachability. -/
theorem unitFlow_iff_reachable (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) (x y : V) :
    (∃ f : G.edgeSet → ℝ, Flow.UnitFlow N x y f) ↔ G.Reachable x y := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    by_contra hn
    let p : V → ℝ := fun v => if G.Reachable x v then 1 else 0
    have hz (e : G.edgeSet) : Flow.grad N p e = 0 := by
      apply component_grad_zero
      apply G.mem_edgeSet.mp
      rw [hN e]
      exact e.property
    have hh := hf p
    simp only [hz, mul_zero, Finset.sum_const_zero] at hh
    simp [p, hn] at hh
  · rintro ⟨w⟩
    obtain ⟨t, ht, _, _, _⟩ := exists_path_flow G N hN w.bypass w.bypass_isPath
    exact ⟨t, ht⟩

/-- In a forest every two unit flows between the same endpoints coincide. -/
theorem unitFlow_unique_of_acyclic (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) (hG : G.IsAcyclic) {x y : V}
    {f t : G.edgeSet → ℝ} (hf : Flow.UnitFlow N x y f)
    (ht : Flow.UnitFlow N x y t) : f = t := by
  classical
  funext e
  have hadj : G.Adj (N.tail e) (N.head e) := by
    apply G.mem_edgeSet.mp
    rw [hN e]
    exact e.property
  let w : G.Walk (N.tail e) (N.head e) := Walk.cons hadj Walk.nil
  have hw : w.IsPath := by
    apply Walk.IsPath.cons Walk.IsPath.nil
    simpa using hadj.ne
  have hdis : ¬ (G.deleteEdges {e.val}).Reachable (N.tail e) (N.head e) := by
    intro hr
    have hh := (PathPrinting.Forest.reachable_deleteEdges_iff_path_avoids hG w hw {e.val}).mp hr
    have := hh e.val (by simp [w, hN e])
    exact this (by simp)
  let p : V → ℝ := fun v => if (G.deleteEdges {e.val}).Reachable (N.tail e) v then 1 else 0
  have he : Flow.grad N p e = 1 := by
    simp [Flow.grad, p, hdis]
  have ho (j : G.edgeSet) (hj : j ≠ e) : Flow.grad N p j = 0 := by
    apply component_grad_zero
    apply SimpleGraph.deleteEdges_adj.mpr
    constructor
    · apply G.mem_edgeSet.mp
      rw [hN j]
      exact j.property
    · rw [hN j]
      simp only [Set.mem_singleton_iff]
      intro hj'
      exact hj (Subtype.ext hj')
  have hsum (g : G.edgeSet → ℝ) : ∑ j, g j * Flow.grad N p j = g e := by
    calc
      _ = g e * Flow.grad N p e := by
        apply Finset.sum_eq_single e
        · intro j _ hj
          simp [ho j hj]
        · simp
      _ = g e := by simp [he]
  have hf' := hf p
  have ht' := ht p
  rw [hsum] at hf' ht'
  exact hf'.trans ht'.symm

/-- On a forest the electric current has exactly the path's energy and support. -/
theorem exists_electric_eq_path (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) (hG : G.IsAcyclic) {x y : V}
    (w : G.Walk x y) (hw : w.IsPath) :
    ∃ F : G.edgeSet → ℝ, Flow.Electric N x y F ∧
      Flow.energy F = (w.length : ℝ) ∧
      ∀ e, F e ^ 2 = if e.val ∈ w.edges then 1 else 0 := by
  classical
  obtain ⟨t, ht, hen, hs, hv⟩ := exists_path_flow G N hN w hw
  obtain ⟨F, hF⟩ := Flow.exists_electric ht
  have hft : F = t := unitFlow_unique_of_acyclic G N hN hG hF.1 ht
  refine ⟨F, hF, ?_, ?_⟩
  · simpa [hft] using hen
  · intro e
    rw [hft]
    by_cases he : e.val ∈ w.edges
    · have hn := (hs e).mpr he
      rcases hv e with h | h | h
      · exact (hn h).elim
      · simp [he, h]
      · simp [he, h]
    · have hz : t e = 0 := by
        by_contra hn
        exact he ((hs e).mp hn)
      simp [he, hz]

/-- The path unit flow is the unique unit flow in a forest. -/
theorem exists_path_unit_unique (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) (hG : G.IsAcyclic) {x y : V}
    (w : G.Walk x y) (hw : w.IsPath) :
    ∃ t : G.edgeSet → ℝ, Flow.UnitFlow N x y t ∧
      Flow.energy t = (w.length : ℝ) ∧
      (∀ e, t e ^ 2 = if e.val ∈ w.edges then 1 else 0) ∧
      ∀ f, Flow.UnitFlow N x y f → f = t := by
  obtain ⟨t, ht, he, hs⟩ := exists_electric_eq_path G N hN hG w hw
  exact ⟨t, ht.1, he, hs, fun _ hf => unitFlow_unique_of_acyclic G N hN hG hf ht.1⟩

end PathPrinting.GraphFlow
