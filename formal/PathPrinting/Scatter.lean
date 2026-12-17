module

public import PathPrinting.Cones
public import PathPrinting.Displacement

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

variable {u : ℕ} (F : Torus u → ℂ)

def massOn (A : Finset (Torus u)) : ℝ := ∑ p ∈ A, ‖F p‖^2
def movement (k : ℕ) : ℝ := ∑ p, ‖F (skew k p) - F p‖^2
def drift (p : Torus u) : ℝ := (chord p.1)^2 * ‖F p‖^2

lemma skew_mass (k : ℕ) : 2*massOn F (cone u) ≤
    3*massOn F ((cone u).image (skew k)) + 6*movement F k := by
  have h : (∑ p ∈ cone u, ‖F (skew k p) - F p‖^2) ≤ movement F k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _)
  unfold massOn
  rw [Finset.sum_image (skew_inj k).injOn,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  let a := F (skew k p)
  let b := F p
  have ht : ‖b‖ ≤ ‖a‖ + ‖a-b‖ := by
    simpa using norm_sub_le a (a-b)
  have hsq := pow_le_pow_left₀ (norm_nonneg b) ht 2
  change 2*‖b‖^2 ≤ 3*‖a‖^2 + 6*‖a-b‖^2
  nlinarith [sq_nonneg (‖a‖ - 2*‖a-b‖)]

/-- Two disjoint images of the same low-frequency cone cost at most
one sector of Fourier mass, plus the squared shear displacements. -/
lemma scatter : 4*massOn F (cone u) ≤ 3*massOn F (sector u) + 270*movement F 1 := by
  have hs : (cone u).image (skew 3) ∪ (cone u).image (skew 6) ⊆ sector u := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact skew_sector hq _ (.inl rfl)
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact skew_sector hq _ (.inr rfl)
  have hsum : massOn F ((cone u).image (skew 3)) + massOn F ((cone u).image (skew 6)) ≤
      massOn F (sector u) := by
    unfold massOn
    rw [← Finset.sum_union (skew_disjoint u)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have h3 : movement F 3 ≤ 9 * movement F 1 := by
    simpa [movement,show (3:ℝ)^2 = 9 by norm_num] using skew_cost F 3
  have h6 : movement F 6 ≤ 36 * movement F 1 := by
    simpa [movement,show (6:ℝ)^2 = 36 by norm_num] using skew_cost F 6
  linarith [skew_mass F 3,skew_mass F 6]

def flip (p : Torus u) := F p.swap

lemma flip_sum (g : Torus u → ℝ) : ∑ p : Torus u, g p.swap = ∑ p, g p :=
  Equiv.sum_comp (Equiv.prodComm _ _) g

lemma sector_cover : massOn F (sector u) + massOn (flip F) (sector u) ≤
    massOn F Finset.univ := by
  classical
  have h : massOn (flip F) (sector u) =
      ∑ p : Torus u, if chord p.2 < chord p.1 then ‖F p‖^2 else 0 := by
    rw [← flip_sum (fun p : Torus u => if chord p.2 < chord p.1 then ‖F p‖^2 else 0)]
    simp only [massOn,sector,flip,Finset.sum_filter,Prod.fst_swap,Prod.snd_swap]
  rw [h]
  simp only [massOn,sector,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h h' <;> first | exact (h.not_ge h'.le).elim | simp

lemma cone_cover (hz : F 0 = 0) : massOn F Finset.univ ≤
    massOn F (cone u) + massOn (flip F) (cone u) +
    100 * ((∑ p, drift F p) + ∑ p, drift (flip F) p) := by
  classical
  rw [← flip_sum (drift (flip F))]
  have h : massOn (flip F) (cone u) =
      ∑ p : Torus u, if p.swap ∈ cone u then ‖F p‖^2 else 0 := by
    rw [← flip_sum (fun p : Torus u => if p.swap ∈ cone u then ‖F p‖^2 else 0)]
    simp only [Prod.swap_swap, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, massOn, flip]
  rw [h,show massOn F (cone u) = ∑ p, if p ∈ cone u then ‖F p‖^2 else 0 by
    simp [massOn]]
  simp only [massOn,← Finset.sum_add_distrib,Finset.mul_sum,drift,flip,Prod.swap_swap,
    Prod.fst_swap]
  apply Finset.sum_le_sum
  intro p _
  have ha : 0 ≤ chord p.1 := norm_nonneg _
  have hb : 0 ≤ chord p.2 := norm_nonneg _
  have he := sq_nonneg ‖F p‖
  have hmul := mul_nonneg (sq_nonneg (chord p.1)) he
  have hmul' := mul_nonneg (sq_nonneg (chord p.2)) he
  by_cases h0 : p = 0
  · simp [h0,hz]
  by_cases h1 : chord p.1 ≤ 1/10 ∧ chord p.2 ≤ 1/10
  · have hc : p ∈ cone u ∨ p.swap ∈ cone u := by
      have hne : 0 < chord p.1 ∨ 0 < chord p.2 := by
        by_contra! h
        exact h0 (Prod.ext ((chord_zero _).mp (le_antisymm h.1 ha))
          ((chord_zero _).mp (le_antisymm h.2 hb)))
      rcases le_total (chord p.2) (chord p.1) with hl | hl
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hne with h|h <;>
          exact ⟨by linarith,h1.1,hl⟩⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change 0 < chord p.2 ∧ _
          rcases hne with h|h <;> exact ⟨by linarith,h1.2,hl⟩⟩)
    split_ifs <;> first | linarith | tauto
  have hf : 1 ≤ 100 * ((chord p.1)^2 + (chord p.2)^2) := by
    rcases not_and_or.mp h1 with h|h <;>
      nlinarith [sq_nonneg (chord p.1),sq_nonneg (chord p.2)]
  split_ifs <;> nlinarith [mul_le_mul_of_nonneg_right hf he]

theorem transport (hz : F 0 = 0) : massOn F Finset.univ ≤
    400 * ((∑ p, drift F p) + ∑ p, drift (flip F) p) +
    270 * (movement F 1 + movement (flip F) 1) := by
  linarith [cone_cover F hz,sector_cover F,scatter F,scatter (flip F)]

end PathPrinting.SeedWalk
