module

public import PathPrinting.BandProfile

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

theorem Profile.passage {g : ℕ → ℝ} {n : ℕ} {r lo w : ℝ}
    (p : Profile g n r) (h : Internal r lo w) :
    ∃ i j : ℕ, Passage g n r lo w i j := by
  classical
  have hex : ∃ k : ℕ, lo + 3*w/4 ≤ g k := by
    refine ⟨n, ?_⟩
    rw [p.finish]
    linarith [h.wide, h.right]
  let t := Nat.find hex
  have ht : lo + 3*w/4 ≤ g t := Nat.find_spec hex
  have htn : t ≤ n := Nat.find_min' hex (by rw [p.finish]; linarith [h.wide, h.right])
  have hfirst : ∀ k, k < t → g k < lo + 3*w/4 := by
    intro k hk
    exact lt_of_not_ge (Nat.find_min hex hk)
  have htpos : 0 < t := by
    by_contra hn
    have : t = 0 := by omega
    rw [this, p.start] at ht
    linarith [h.left, h.wide]
  let s := (Finset.range t).filter (fun k => g k ≤ lo+w/4)
  have hs : s.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [s, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact htpos
    · rw [p.start]
      linarith [h.left, h.wide]
  let l := s.max' hs
  have hlmem : l ∈ s := Finset.max'_mem s hs
  have hl : l < t ∧ g l ≤ lo+w/4 := by
    simpa only [s, Finset.mem_filter, Finset.mem_range] using hlmem
  have hlast : ∀ k, l < k → k < t → lo+w/4 < g k := by
    intro k hlk hkt
    by_contra hn
    have hks : k ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_range]
      exact ⟨hkt, le_of_not_gt hn⟩
    have := Finset.le_max' s k hks
    omega
  have hgap : l + 2 < t := by
    have hp := (p.loss l t hl.1.le htn).2
    by_contra hn
    have hle : t ≤ l + 2 := by omega
    have hc : (t : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast hle
    linarith [h.wide]
  let i := l + 1
  let j := t - 1
  have hij : i < j := by dsimp [i, j]; omega
  have hjt : j < t := by dsimp [j]; omega
  have hli : l < i := by dsimp [i]; omega
  have hit : i < t := by omega
  have hstep₁ := (p.loss l i hli.le (le_trans hit.le htn)).2
  have hstep₂ := (p.loss j t hjt.le htn).2
  have hci : (i : ℝ) = (l : ℝ) + 1 := by dsimp [i]; push_cast; ring
  have hcj : (t : ℝ) = (j : ℝ) + 1 := by
    have : j + 1 = t := by dsimp [j]; omega
    exact_mod_cast this.symm
  have hdrop : w/4 ≤ g j - g i := by
    linarith [h.wide]
  refine ⟨i, j, ⟨hij, le_trans hjt.le htn, ?_, ?_, hdrop, ?_⟩⟩
  · intro k hik hkj
    have hkl : l < k := by omega
    have hkt : k < t := by omega
    exact ⟨(hlast k hkl hkt).le, (hfirst k hkt).le⟩
  · intro k hkj
    exact hfirst k (by omega)
  · have hp := (p.loss i j hij.le (le_trans hjt.le htn)).1
    have hi := hlast i hli hit
    have hj := hfirst j hjt
    linarith

end PathPrinting.Electrical
