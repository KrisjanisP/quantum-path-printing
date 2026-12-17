module

public import PathPrinting.Calibration

@[expose] public section

noncomputable section

namespace PathPrinting.Locality

open SimpleGraph PathEnergy

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def PinnedMin (G : SimpleGraph V) (S : Set V) (f : V → ℝ) : Prop :=
  ∀ g : V → ℝ, (∀ v ∈ S, g v = f v) → energy G f ≤ energy G g

theorem pinned_exists (G : SimpleGraph V) (S : Set V) (f : V → ℝ)
    (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) :
    ∃ g : V → ℝ, (∀ v, g v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v ∈ S, g v = f v) ∧ energy G g ≤ energy G f ∧ PinnedMin G S g := by
  classical
  let bounds : V → Set ℝ := fun v =>
    if v ∈ S then Set.Icc (f v) (f v) else Set.Icc 0 1
  let K := Set.univ.pi bounds
  have hk : IsCompact K := isCompact_univ_pi (fun v => by
    dsimp [bounds]
    split_ifs <;> exact isCompact_Icc)
  have hfK : f ∈ K := by
    intro v _
    by_cases hv : v ∈ S
    · simp [bounds, hv]
    · simpa [bounds, hv] using hf v
  have he : Continuous (energy G) := by
    unfold energy
    apply continuous_finsetSum
    intro e _
    induction e using Sym2.ind with | _ a b =>
      simp only [dropSq_mk]
      fun_prop
  obtain ⟨g, hg, hmin⟩ := hk.exists_isMinOn ⟨f, hfK⟩ he.continuousOn
  have hpin : ∀ v ∈ S, g v = f v := by
    intro v hv
    have h := hg v (Set.mem_univ v)
    simpa [bounds, hv] using h
  refine ⟨g, ?_, hpin, hmin hfK, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · rw [hpin v hv]
      exact hf v
    · have h := hg v (Set.mem_univ v)
      simpa [bounds, hv] using h
  · intro k hkp
    let k' := fun v => Calibration.clip (k v)
    have hk' : k' ∈ K := by
      intro v _
      by_cases hv : v ∈ S
      · have hvf := hf v
        have hclip : Calibration.clip (f v) = f v := by
          simp [Calibration.clip, max_eq_right hvf.1, min_eq_right hvf.2]
        simp [bounds, hv, k', hkp v hv, hpin v hv, hclip]
      · simpa [bounds, hv, k'] using Calibration.clip_mem (k v)
    have hclipEnergy : energy G k' ≤ energy G k := by
      unfold energy
      apply Finset.sum_le_sum
      intro e _
      induction e using Sym2.ind with | _ a b =>
        simpa [k'] using Calibration.clip_sq_sub (k a) (k b)
    exact (hmin hk').trans hclipEnergy

end PathPrinting.Locality
