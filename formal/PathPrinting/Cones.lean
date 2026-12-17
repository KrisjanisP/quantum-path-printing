module

public import PathPrinting.Chords

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

variable {m : ℕ} [NeZero m] {u : ℕ}

lemma chord_zero (a : ZMod m) : chord a = 0 ↔ a = 0 := by
  rw [chord,norm_eq_zero,sub_eq_zero,← (ZMod.stdAddChar (N := m)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff]

lemma chord_sub (a b : ZMod m) : chord (a-b) ≤ chord a + chord b := by
  have h : ‖ZMod.stdAddChar b‖ = 1 := by rw [ZMod.stdAddChar_apply]; simp
  unfold chord
  rw [← mul_one ‖ZMod.stdAddChar (a-b) - 1‖,← h,← norm_mul,sub_mul,one_mul,
    ← AddChar.map_add_eq_mul,sub_add_cancel]
  exact norm_sub_le_norm_sub_add_norm_sub _ 1 _ |>.trans_eq
    (by rw [norm_sub_rev (1:ℂ)])

/-- On a small arc the third and sixth powers more than double the
chord. This avoids choosing integer representatives near the seam. -/
lemma widen (a : ZMod m) (ha : 0 < chord a) (hs : chord a ≤ 1/10) :
    2*chord a < chord (3 • a) ∧ 2*chord a < chord (6 • a) := by
  let z := ZMod.stdAddChar a
  have hz : ‖z‖ = 1 := by simp [z,ZMod.stdAddChar_apply]
  change 0 < ‖z-1‖ at ha
  change ‖z-1‖ ≤ 1/10 at hs
  have h2 : ‖z^2-1‖ ≤ 2*‖z-1‖ := by
    rw [show z^2-1 = z*(z-1)+(z-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz,one_mul,two_mul]
  have h3 : ‖z^3-1‖ ≤ 3*‖z-1‖ := by
    rw [show z^3-1 = z*(z^2-1)+(z-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz]
    linarith
  have hc : 2*‖z-1‖ < ‖z^3-1‖ := by
    have h : 2 < ‖z^2+z+1‖ := by
      have h' := norm_sub_le (z^2+z+1) ((z^2-1)+(z-1))
      rw [show z^2+z+1-((z^2-1)+(z-1)) = 3 by ring] at h'
      norm_num at h'
      linarith [norm_add_le (z^2-1) (z-1)]
    rw [show z^3-1 = (z^2+z+1)*(z-1) by ring,norm_mul]
    exact mul_lt_mul_of_pos_right h ha
  have hd : 1 ≤ ‖z^3+1‖ := by
    have h' := norm_sub_le (z^3+1) (z^3-1)
    rw [show z^3+1-(z^3-1) = 2 by ring] at h'
    norm_num at h'
    linarith
  simp only [chord,AddChar.map_nsmul_eq_pow]
  refine ⟨hc, hc.trans_le ?_⟩
  change ‖z^3-1‖ ≤ ‖z^6-1‖
  rw [show z^6-1 = (z^3-1)*(z^3+1) by ring,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) hd

lemma skew_sector {p : Torus u} (hp : p ∈ cone u) (k : ℕ) (hk : k = 3 ∨ k = 6) :
    skew k p ∈ sector u := by
  classical
  obtain ⟨_,h0,h1,h2⟩ := Finset.mem_filter.mp hp
  have h : 2*chord p.1 < chord (k • p.1) := by
    rcases hk with rfl | rfl
    · exact (widen _ h0 h1).1
    · exact (widen _ h0 h1).2
  have ht := chord_sub (p.2 + k • p.1) p.2
  rw [add_sub_cancel_left] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change chord p.1 < chord (p.2 + k • p.1)
    linarith⟩

lemma skew_disjoint (u : ℕ) :
    Disjoint ((cone u).image (skew 3)) ((cone u).image (skew 6)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z h3 h6
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h3
  obtain ⟨q,hq,h⟩ := Finset.mem_image.mp h6
  rw [show (6:ℕ) = 3+3 by decide,skew_add] at h
  have hs := skew_sector hq 3 (.inl rfl)
  rw [skew_inj 3 h] at hs
  exact (Finset.mem_filter.mp hs).2.not_ge (Finset.mem_filter.mp hp).2.2.2

end PathPrinting.SeedWalk
