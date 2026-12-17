module

public import PathPrinting.MarkedPath

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

lemma energy_neg (f : E → ℝ) : energy (-f) = energy f := by
  simp [energy]

lemma unitFlow_reverse {G : Net V E} {x y : V} {f : E → ℝ}
    (hf : UnitFlow G x y f) : UnitFlow G y x (-f) := by
  intro p
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hf p]
  ring

lemma electric_reverse {G : Net V E} {x y : V} {f : E → ℝ}
    (hf : Electric G x y f) : Electric G y x (-f) := by
  refine ⟨unitFlow_reverse hf.1, ?_⟩
  obtain ⟨p, hp⟩ := hf.2
  refine ⟨-p, ?_⟩
  funext i
  simp only [Pi.neg_apply, hp, grad]
  ring

lemma mark_reverse {G : Net V E} {x y : V} {t : E → ℝ} {e : E}
    (hm : Mark G x y t e) : Mark G y x (-t) e := by
  intro z hz hze
  have hz' := unitFlow_reverse hz
  have he : (-z) e = 0 := by simp [hze]
  have h := hm (-z) hz' he
  simpa only [energy_neg] using h

/-- A marked edge used in either orientation has electric-current magnitude at least one half. -/
lemma marked_current_abs {G : Net V E} {x y : V} {t f : E → ℝ} {e : E}
    (ht : UnitFlow G x y t) (hte : t e = 1 ∨ t e = -1)
    (hf : Electric G x y f) (hm : Mark G x y t e) : 1 / 2 ≤ |f e| := by
  rcases hte with h | h
  · have hcur := marked_current ht h hf hm
    exact le_trans hcur (le_abs_self _)
  · have hcur := marked_current (unitFlow_reverse ht) (show (-t) e = 1 by simp [h])
      (electric_reverse hf) (mark_reverse hm)
    have hbound : -(f e) ≤ |f e| := neg_le_abs _
    simp only [Pi.neg_apply] at hcur
    exact le_trans hcur hbound

/-- The marked-mass estimate does not depend on the chosen edge orientations. -/
theorem marked_mass_abs {G : Net V E} {x y : V} {t f : E → ℝ} (marks : Finset E)
    {β : ℝ} (ht : UnitFlow G x y t) (hf : Electric G x y f) (hxy : x ≠ y)
    (hused : ∀ e ∈ marks, t e = 1 ∨ t e = -1)
    (hmark : ∀ e ∈ marks, Mark G x y t e)
    (hcount : β * energy f ≤ (marks.card : ℝ)) :
    β / 4 ≤ ∑ e ∈ marks, (f e)^2 / energy f := by
  have hp := energy_pos hf.1 hxy
  have hsum : (marks.card : ℝ) / 4 ≤ ∑ e ∈ marks, (f e)^2 := by
    calc
      _ = ∑ _e ∈ marks, (1 / 4 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e he
        have hc := marked_current_abs ht (hused e he) hf (hmark e he)
        have hab : |f e| ^ 2 = (f e)^2 := sq_abs _
        nlinarith
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hp).2
  calc
    β / 4 * energy f ≤ (marks.card : ℝ) / 4 := by linarith
    _ ≤ _ := hsum

end PathPrinting.Flow

namespace PathPrinting.GraphFlow
open scoped BigOperators
open SimpleGraph
variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Every nonempty contiguous subwalk of the given simple path has at least
    β/4 normalized electric mass on its actual marked edges, for any orientation.
    The estimate holds without requiring β to be positive. -/
theorem hereditary_marked_mass (G : SimpleGraph V)
    (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) {β : ℝ}
    (H : HereditaryMarkedCount G N p β) :
    ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
      ∃ F : G.edgeSet → ℝ, Flow.Electric N a b F ∧
        β / 4 ≤ ∑ e ∈ (Finset.univ.filter fun e : G.edgeSet =>
          e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
            z e = 0 → (w.length : ℝ) ≤ Flow.energy z),
          (F e)^2 / Flow.energy F := by
  classical
  intro a b w hw hpos
  have hpath : w.IsPath := Walk.isPath_of_isSubwalk hw hp
  have hab : a ≠ b := by
    intro hab
    subst b
    have hn := (Walk.isPath_iff_nil.mp hpath).length_eq_zero
    omega
  obtain ⟨F, hF, hcount⟩ := H w hw hpos
  obtain ⟨t, ht, henergy, hsupp, hval⟩ := exists_path_flow G N hN w hpath
  let marks := Finset.univ.filter fun e : G.edgeSet =>
    e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
      z e = 0 → (w.length : ℝ) ≤ Flow.energy z
  have hused : ∀ e ∈ marks, t e = 1 ∨ t e = -1 := by
    intro e he
    have hem := (Finset.mem_filter.mp he).2.1
    have hne := (hsupp e).mpr hem
    rcases hval e with h | h | h
    · exact (hne h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hmark : ∀ e ∈ marks, Flow.Mark N a b t e := by
    intro e he z hz hze
    have hm := (Finset.mem_filter.mp he).2.2 z hz hze
    simpa [henergy] using hm
  refine ⟨F, hF, ?_⟩
  exact Flow.marked_mass_abs marks ht hF hab hused hmark hcount
