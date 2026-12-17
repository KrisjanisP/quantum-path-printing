module

public import PathPrinting.BandFlow
public import PathPrinting.BandPassage
public import PathPrinting.BandCauchy

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ} {f : V → ℝ}
  {lo r w D : ℝ} {i j : ℕ}

/-- Use the current on the traversed edges only. The denominator can
be the whole bracket length, even when the deficit exceeds the width. -/
theorem Passage.squared (h : Passage (voltage p f) p.length r lo w i j)
    (hor : IsOrientation G N) (hp : p.length = G.dist x y) (hf : F = grad N f)
    (hw : 0 ≤ w) :
    (w/4)^2 ≤ ((j:ℝ)-i) * ∑ e ∈ portion p i j, (F e)^2 := by
  classical
  obtain ⟨q,hq,hl⟩ := segment_exists p h.lt.le h.stop
  have hd : w/4 ≤ f (p.getVert i) - f (p.getVert j) := by
    have := h.drop
    unfold voltage at this
    linarith
  have he := path_cauchy N hor q (Walk.isPath_of_isSubwalk hq (p.isPath_of_length_eq_dist hp)) f
  apply (pow_le_pow_left₀ (by positivity) hd 2).trans
  rw [← hf, hl, Nat.cast_sub h.lt.le] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast h.lt.le))
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => sq_nonneg _)
  intro e he
  exact portion_covers hp h.lt.le h.stop q hq hl (Finset.mem_filter.mp he).2

theorem Passage.current (h : Passage (voltage p f) p.length r lo w i j)
    (hor : IsOrientation G N) (hp : p.length = G.dist x y) (hf : F = grad N f)
    (hw : 0 ≤ w) (hD : 0 < D) (hlen : (j:ℝ)-i ≤ D) :
    w^2/(16*D) ≤ ∑ e ∈ portion p i j, (F e)^2 := by
  apply (div_le_iff₀ (by positivity : 0 < 16*D)).mpr
  have hs := (h.squared hor hp hf hw).trans (mul_le_mul_of_nonneg_right hlen
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith

theorem Passage.loop_current (h : Passage (voltage p f) p.length r lo w i j)
    (hor : IsOrientation G N) (hp : p.length = G.dist x y) (hf : F = grad N f)
    (hw : 0 < w) (hd : (p.length:ℝ)-r ≤ w/2) :
    w/16 ≤ ∑ e ∈ portion p i j, (F e)^2 := by
  have hl : (j:ℝ)-i ≤ w := by linarith [h.length]
  exact le_trans (by field_simp; exact le_rfl) (h.current hor hp hf hw.le hw hl)

end PathPrinting.Electrical
