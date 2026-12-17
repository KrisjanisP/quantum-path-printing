module

public import PathPrinting.Intervals

@[expose] public section
noncomputable section

namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b : V}

/-- The component of b outside the radius-i ball. Other components
of the complement stay on the source side of this cut. -/
def shore (G : SimpleGraph V) (a b : V) (i : ℕ) : Set V :=
  {v | ∃ p : G.Walk v b, ∀ z ∈ p.support, i < G.dist a z}

theorem shore_left (G : SimpleGraph V) (a b : V) (i : ℕ) : a ∉ shore G a b i := by
  rintro ⟨p, hp⟩
  simpa using hp a p.start_mem_support

theorem shore_right {i : ℕ} (hi : i < G.dist a b) : b ∈ shore G a b i := by
  refine ⟨Walk.nil, ?_⟩
  intro z hz
  simp only [Walk.support_nil, List.mem_singleton] at hz
  subst z
  exact hi

theorem shore_edge {i : ℕ} (hab : G.Reachable a b) {x y : V} (h : G.Adj x y)
    (hx : x ∉ shore G a b i) (hy : y ∈ shore G a b i) :
    G.dist a x = i ∧ G.dist a y = i + 1 ∧
      (∃ p : G.Walk a x, p.IsPath ∧ ∀ z ∈ p.support, z ∉ shore G a b i) ∧
      (∃ p : G.Walk y b, p.IsPath ∧ ∀ z ∈ p.support, z ∈ shore G a b i) := by
  classical
  obtain ⟨q, hq⟩ := hy
  have hfar : i < G.dist a y := hq y q.start_mem_support
  have hnear : G.dist a x ≤ i := by
    by_contra! hfarx
    apply hx
    refine ⟨Walk.cons h q, ?_⟩
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hfarx
    · exact hq z hz
  have hupper := h.reachable.dist_triangle_right a
  rw [dist_eq_one_iff_adj.mpr h] at hupper
  have hdx : G.dist a x = i := by omega
  have hdy : G.dist a y = i + 1 := by omega
  refine ⟨hdx, hdy, ?_, ?_⟩
  · have hxb : G.Reachable x b := ⟨Walk.cons h q⟩
    have hax := hab.trans hxb.symm
    obtain ⟨p, hp, hlen⟩ := hax.exists_path_of_dist
    refine ⟨p, hp, ?_⟩
    intro z hz
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rintro ⟨r, hr⟩
    have hfarz := hr (p.getVert j) r.start_mem_support
    rw [GraphFlow.prefix_dist p hlen hj] at hfarz
    omega
  · refine ⟨q.bypass, q.bypass_isPath, ?_⟩
    intro z hz
    refine ⟨q.bypass.dropUntil z hz, ?_⟩
    intro w hw
    exact hq w (q.support_bypass_subset_support (q.bypass.support_dropUntil_subset_support hz hw))

end PathPrinting.Blocks
