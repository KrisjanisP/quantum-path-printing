module

public import PathPrinting.EdgeProjector
public import PathPrinting.Events

@[expose] public section
noncomputable section
namespace PathPrinting.Slots
open scoped BigOperators

def edgeTag (A E D : Type) : Idx A E D → Option E
  | .inl _ => none
  | .inr (.inl (e, _)) => some e
  | .inr (.inr _) => none

def edgeLaw {E : Type} [Fintype E] (h : ℝ) (F : E → ℝ) (S : Set (Option E)) : ℝ := by
  classical
  exact (∑ e, if some e ∈ S then h * (F e)^2 / (h + Flow.energy F)^2 else 0) +
    if none ∈ S then 1 - ∑ e, h * (F e)^2 / (h + Flow.energy F)^2 else 0

/-- An edge event omitting null has mass proportional to its energy. -/
theorem edgeLaw_finset {E : Type} [Fintype E] (h : ℝ) (F : E → ℝ) (M : Finset E) :
    edgeLaw h F (some '' (↑M : Set E)) = h/(h+Flow.energy F)^2 * ∑ e ∈ M, (F e)^2 := by
  classical
  have hset (e : E) : some e ∈ (some '' (↑M : Set E)) ↔ e ∈ M := by simp
  have hnone : none ∉ (some '' (↑M : Set E)) := by simp
  simp only [edgeLaw, hset, hnone, ↓reduceIte, add_zero, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

variable {V A E D : Type} [Fintype A] [Fintype E] [Fintype D]

private lemma outcome_no_null (w : Space A E D) (S : Set (Option E)) (hn : none ∉ S) :
    Events.outcome (edgeTag A E D) w S = (by
      classical
      exact ∑ e, if some e ∈ S then
        w (.inr (.inl (e, true)))^2 + w (.inr (.inl (e, false)))^2 else 0) := by
  classical
  rw [Events.outcome_eq_sum]
  simp only [Finset.sum_filter, hn, ↓reduceIte, add_zero, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [edgeTag, hn, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hm : some e ∈ S <;> simp [hm, add_comm]

theorem Layout.outcome_edgeLaw (L : Layout V A E D) (h α : ℝ) (b : A → ℝ)
    (r : V → ℝ) (F : E → ℝ) (S : Set (Option E)) (hα : α^2 = 1/2)
    (hh : 0 < h) (hg : ∀ e, Flow.grad L.G r e = 2 / (h + Flow.energy F) * F e) :
    Events.outcome (edgeTag A E D) (L.residual h α b r) S = edgeLaw h F S := by
  classical
  have hp (e : E) :
      (L.residual h α b r (.inr (.inl (e, true))))^2 +
      (L.residual h α b r (.inr (.inl (e, false))))^2 =
        h * (F e)^2 / (h + Flow.energy F)^2 := by
    rw [L.residual_tail, L.residual_head, hg e]
    have hs := Real.sq_sqrt (le_of_lt hh)
    have hd : h + Flow.energy F ≠ 0 := ne_of_gt (by linarith [Flow.energy_nonneg F])
    field_simp
    ring_nf
    rw [hs, hα]
    ring
  have he (T : Set (Option E)) (hn : none ∉ T) :
      Events.outcome (edgeTag A E D) (L.residual h α b r) T =
        ∑ e, if some e ∈ T then h * (F e)^2 / (h + Flow.energy F)^2 else 0 := by
    rw [outcome_no_null _ T hn]
    simp_rw [hp]
  by_cases hn : none ∈ S
  · have hc := he Sᶜ (by simpa using hn)
    rw [Events.outcome_compl] at hc
    simp only [Set.mem_compl_iff] at hc
    unfold edgeLaw
    simp only [hn, ↓reduceIte]
    have hsum : (∑ e, if some e ∈ S then h * (F e)^2 / (h + Flow.energy F)^2 else 0) +
        (∑ e, if some e ∉ S then h * (F e)^2 / (h + Flow.energy F)^2 else 0) =
        ∑ e, h * (F e)^2 / (h + Flow.energy F)^2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hm : some e ∈ S <;> simp [hm]
    linarith
  · rw [he S hn]
    simp [edgeLaw, hn]

theorem edgeLaw_singleton (h : ℝ) (F : E → ℝ) (e : E) :
    edgeLaw h F {some e} = h * (F e)^2 / (h + Flow.energy F)^2 := by
  classical
  simp [edgeLaw]

theorem edgeLaw_null (h : ℝ) (F : E → ℝ) :
    edgeLaw h F {none} = 1 - ∑ e, h * (F e)^2 / (h + Flow.energy F)^2 := by
  classical
  simp [edgeLaw]
