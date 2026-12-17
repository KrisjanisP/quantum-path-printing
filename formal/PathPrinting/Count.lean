module

public import PathPrinting.GapChain
public import PathPrinting.MarkedMass
public import PathPrinting.MarkVoltage

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
attribute [local instance] Classical.propDecidable

/-- Cuts are counted only on the indicated interval. The test quantifies over
all avoiding flows, so a disconnecting deletion passes without a convention
for an infinite value of resistance. -/
def marks (N : Net V G.edgeSet) (w : G.Walk x y) : Finset G.edgeSet :=
  Finset.univ.filter fun e => e.val ∈ w.edges ∧
    ∀ z, UnitFlow N x y z → z e = 0 → (w.length : ℝ) ≤ energy z

lemma marks_selected (N : Net V G.edgeSet) (w : G.Walk x y) :
    selected (marks N w) w = marks N w := by
  apply Finset.filter_true_of_mem
  intro e he
  exact (Finset.mem_filter.mp he).2.1

omit [Fintype V] in
lemma shorter_gap {a b : V} {w : G.Walk x y} {q : G.Walk a b}
    {S : Finset G.edgeSet} (hw : (selected S w).Nonempty)
    (hq : q.IsSubwalk w) (hg : selected S q = ∅) : q.length < w.length := by
  refine lt_of_le_of_ne (Walk.length_le_of_isSubwalk hq) ?_
  intro heq
  have he : q.edges = w.edges :=
    hq.edges_isInfix.sublist.eq_of_length (by simp [heq])
  have h : selected S w = ∅ := by simpa [selected, he] using hg
  exact hw.ne_empty h

/-- Close the induction step using all separators simultaneously. The
separator cost is only paid on the complement of the full marked set. -/
theorem count_step (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (w : G.Walk x y) (hw : w.IsPath) (hpos : 0 < w.length)
    {F : G.edgeSet → ℝ} (hf : Electric N x y F)
    {β : ℝ} (hβ : 0 < β) (hm : β * energy F ≤ (marks N w).card)
    (hc : Cuts N (marks N w) (16 / w.length) ∅ w)
    (ih : ∀ ⦃a b⦄ (q : G.Walk a b), q.IsSubwalk w → q.length < w.length →
      ∃ g : Gap N a b, (q.length : ℝ) ≤ lengthFactor β * g.drop) :
    (w.length : ℝ) ≤ lengthFactor β * energy F := by
  classical
  have hxy : x ≠ y := by
    intro he
    subst y
    exact (Nat.ne_of_gt hpos) (Walk.isPath_iff_nil.mp hw).length_eq_zero
  have hr := energy_pos hf.1 hxy
  have hn : (selected (marks N w) w).Nonempty := by
    rw [marks_selected, Finset.card_pos.symm]
    exact_mod_cast (mul_pos hβ hr).trans_le hm
  have hk : (0 : ℝ) ≤ 16 / w.length := by positivity
  have hd := gap_chain N (marks N w) _ _ hk hβ ∅ w hw hc
    (fun {_ _} q hq hg => ih q hq (shorter_gap hn hq hg))
  rw [marks_selected] at hd
  obtain ⟨d, ht, he⟩ := hd
  have hm' : ∀ e ∈ marks N w, N.tail e ∈ vertices w ∧ N.head e ∈ vertices w ∧
      (grad N d.p e)^2 = 1 := by
    intro e he'
    have hmem : s(N.tail e, N.head e) ∈ w.edges := by
      rw [hN]
      exact (Finset.mem_filter.mp he').2.1
    refine ⟨w.fst_mem_support_of_mem_edges hmem, w.snd_mem_support_of_mem_edges hmem, ?_⟩
    have hs := he e he'
    rw [← hN e, PathEnergy.dropSq_mk] at hs
    exact hs
  have henergy := d.energy_bound (marks N w) hk w.start_mem_support w.end_mem_support hm' hf.1
  apply count_scalar hβ hr hm ht
  convert henergy using 1
  ring

lemma cuts_of_marks (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (w : G.Walk x y) (hw : w.IsPath) {F : G.edgeSet → ℝ} (hf : Electric N x y F)
    (hsmall : 16 * energy F ≤ (w.length : ℝ)) :
    Cuts N (marks N w) (16 / w.length) ∅ w := by
  classical
  intro u v l h r e hpath he hm
  subst w
  obtain ⟨f, hb, hs⟩ := mark_voltage N hN l h r hw e he F hf hsmall (Finset.mem_filter.mp hm).2.2
  refine ⟨f, by rw [Set.empty_union]; exact hs, ?_⟩
  have hsub : (marks N (l.append (Walk.cons h r)))ᶜ ⊆ ({e} : Finset G.edgeSet)ᶜ := by
    intro i hi
    simp only [Finset.mem_compl, Finset.mem_singleton] at hi ⊢
    rintro rfl
    exact hi hm
  have hb' : (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (grad N f i)^2) ≤
      1 / ((l.append (Walk.cons h r)).length : ℝ) := by
    convert hb using 1
    congr 5
    exact Subsingleton.elim _ _
  have hcost := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sq_nonneg (grad N f i))).trans hb'
  simpa only [traceCost, grad, mul_one_div] using
    mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 16)

/-- Every subinterval obeys the length bound. Induct on the interval rather
than choosing a maximizer of the ratio. An unmarked gap is strictly shorter,
because the count supplies at least one mark on the current interval. -/
theorem hereditary_length_bound (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (p : G.Walk x y) (hp : p.IsPath) {β : ℝ} (hβ : 0 < β)
    (H : HereditaryMarkedCount G N p β) {a b : V} (w : G.Walk a b)
    (hw : w.IsSubwalk p) (F : G.edgeSet → ℝ) (hf : Electric N a b F) :
    (w.length : ℝ) ≤ lengthFactor β * energy F := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing a b w F with
  | ind n ih =>
    have hpath := Walk.isPath_of_isSubwalk hw hp
    have hnon := energy_nonneg F
    have hfac := lengthFactor_ge hβ
    rw [← hn]
    by_cases hsmall : 16 * energy F ≤ (w.length : ℝ)
    · by_cases hpos : 0 < w.length
      · obtain ⟨f, hfe, hm⟩ := H w hw hpos
        have he : energy F ≤ energy f := by
          linarith [residual_identity hf hfe.1, energy_nonneg (fun e => f e - F e)]
        have hm' : β * energy F ≤ (marks N w).card :=
          (mul_le_mul_of_nonneg_left he hβ.le).trans hm
        apply count_step N hN w hpath hpos hf hβ hm' (cuts_of_marks N hN w hpath hf hsmall)
        intro i j q hq hlt
        have hqp := hq.trans hw
        obtain ⟨z, hz, _⟩ := exists_electric_le_path G N hN q (Walk.isPath_of_isSubwalk hqp hp)
        obtain ⟨g, hg⟩ := Gap.of_electric hz
        refine ⟨g, ?_⟩
        rw [hg]
        exact ih q.length (hlt.trans_eq hn) q hqp z hz rfl
      · rw [Nat.eq_zero_of_not_pos hpos, Nat.cast_zero]
        exact mul_nonneg (by linarith) hnon
    · nlinarith

/-- Counting expensive deletions: shortestness and both inequalities on every
nonempty interval, with the original constant and no supplied voltages,
separators or resistance comparisons. -/
theorem counting_expensive_deletions (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (p : G.Walk x y) (hp : p.IsPath) {β : ℝ} (hβ : 0 < β)
    (H : HereditaryMarkedCount G N p β) :
    p.length = G.dist x y ∧
      ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
        ∃ F : G.edgeSet → ℝ, Electric N a b F ∧
          β / 4 ≤ ∑ e ∈ marks N w, (F e)^2 / energy F ∧
          (w.length : ℝ) / energy F ≤ 1 + 32 * (1 + β) / β := by
  refine ⟨length_eq_dist_of_hereditaryMarkedCount G N hN p hp hβ H, ?_⟩
  intro a b w hw hpos
  have hab : a ≠ b := by
    intro h
    subst b
    exact (Nat.ne_of_gt hpos) (Walk.isPath_iff_nil.mp
      (Walk.isPath_of_isSubwalk hw hp)).length_eq_zero
  obtain ⟨F, hf, hm⟩ := hereditary_marked_mass G N hN p hp H w hw hpos
  refine ⟨F, hf, hm, (div_le_iff₀ (energy_pos hf.1 hab)).mpr ?_⟩
  exact hereditary_length_bound N hN p hp hβ H w hw F hf

end PathPrinting.GraphFlow
