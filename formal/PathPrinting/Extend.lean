module

public import PathPrinting.Witness

@[expose] public section
noncomputable section

namespace PathPrinting.GraphFlow
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {μ : ℝ}

theorem DenseMarks.nil (G : SimpleGraph V) (x : V) (μ : ℝ) :
    DenseMarks (Walk.nil : G.Walk x x) μ := by
  intro a b u hu
  have hl := Walk.length_le_of_isSubwalk hu
  simp only [Walk.length_nil] at hl
  have : u.length = 0 := by omega
  simp [this]

theorem DenseMarks.cons_of_count {x y z : V} {w : G.Walk y z}
    (hw : DenseMarks w μ) (hμ : μ ≤ 1) (h : G.Adj x y)
    (havoid : s(x,y) ∉ w.edges)
    (hc : ∀ ⦃b : V⦄ (v : G.Walk y b), v.IsSubwalk w → s(x,y) ∉ v.edges →
      (costlyEdges v).card+1 ≤ (costlyEdges (Walk.cons h v)).card) :
    DenseMarks (Walk.cons h w) μ := by
  intro a b u hu
  obtain ⟨l, r, he⟩ := hu
  cases l with
  | nil =>
    simp only [Walk.nil_append] at he
    cases u with
    | nil => simp
    | cons h' v =>
      simp only [Walk.cons_append] at he
      cases he
      have hv : v.IsSubwalk (v.append r) := Walk.isSubwalk_of_append_left rfl
      have ha : s(x,y) ∉ v.edges := by
        intro hm
        exact havoid (hv.edges_subset hm)
      have hn := hw v hv
      have hcount := hc v hv ha
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hcount' : ((costlyEdges v).card : ℝ) + 1 ≤ ((costlyEdges (Walk.cons h v)).card : ℝ) := by exact_mod_cast hcount
      linarith
  | cons h' l =>
    simp only [Walk.cons_append] at he
    cases he
    exact hw u ⟨l, r, rfl⟩

end PathPrinting.GraphFlow
