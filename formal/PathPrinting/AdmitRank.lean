module

public import PathPrinting.LightBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

structure Ranked {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℝ) (v : ℝ) : Prop where
  attained : ∃ t : Finset ι, t ⊆ s ∧ t.card = k ∧ ∀ i ∈ t, f i ≤ v
  least : ∀ (u : Finset ι), u ⊆ s → k ≤ u.card → ∀ w : ℝ,
    (∀ i ∈ u, f i ≤ w) → v ≤ w

noncomputable def rankAt {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℝ) : Option ℝ := by
  classical
  exact if h : ∃ v, Ranked s k f v then some (Classical.choose h) else none

theorem Ranked.of_top {ι : Type*} {s t : Finset ι} {k : ℕ} {f : ι → ℝ} {m : ι}
    (ht : Top s t (fun i => -f i) k) (hm : m ∈ t) (hmax : ∀ i ∈ t, f i ≤ f m) :
    Ranked s k f (f m) := by
  classical
  obtain ⟨hsub,hcard,htop⟩ := ht
  refine ⟨⟨t,hsub,hcard,hmax⟩,?_⟩
  intro u hus huc w hw
  by_cases hut : u ⊆ t
  · have heq : u = t := Finset.eq_of_subset_of_card_le hut (by rw [hcard]; exact huc)
    exact hw m (heq ▸ hm)
  · obtain ⟨j, hju, hjt⟩ := Finset.not_subset.mp hut
    exact (neg_le_neg_iff.mp (htop m hm j (hus hju) hjt)).trans (hw j hju)

theorem ranked_exists {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℝ)
    (hk : 0 < k) (hs : k ≤ s.card) : ∃ v, Ranked s k f v := by
  obtain ⟨t,ht⟩ := exists_top s (fun i => -f i) k hs
  have hn : t.Nonempty := Finset.card_pos.mp (by rw [ht.2.1]; exact hk)
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image t f hn
  exact ⟨f m,Ranked.of_top ht hm hmax⟩

theorem rankAt_spec {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℝ)
    (hk : 0 < k) (hs : k ≤ s.card) :
    ∃ v, rankAt s k f = some v ∧ Ranked s k f v := by
  classical
  have h := ranked_exists s k f hk hs
  exact ⟨Classical.choose h, by simp [rankAt, h], Classical.choose_spec h⟩

theorem Ranked.close {ι : Type*} {s : Finset ι} {k : ℕ} {f g : ι → ℝ}
    {v w ε : ℝ} (hf : Ranked s k f v) (hg : Ranked s k g w)
    (h : ∀ i ∈ s, |f i - g i| ≤ ε) : |v - w| ≤ ε := by
  obtain ⟨t, hts, htc, htf⟩ := hf.attained
  obtain ⟨u, hus, huc, hug⟩ := hg.attained
  have hv : v ≤ w + ε := hf.least u hus (by omega) _ (by
    intro i hi
    have := (abs_le.mp (h i (hus hi))).2
    have := hug i hi
    linarith)
  have hw : w ≤ v + ε := hg.least t hts (by omega) _ (by
    intro i hi
    have := (abs_le.mp (h i (hts hi))).1
    have := htf i hi
    linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PathPrinting.Electrical
