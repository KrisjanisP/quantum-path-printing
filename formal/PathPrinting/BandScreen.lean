module

public import PathPrinting.BandDraw
public import PathPrinting.BandReport
public import PathPrinting.FirstChance

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.BandTest
open SimpleGraph GraphFlow Flow Confidence

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {T : BandTest V S}
  {g : ℕ → ℝ} {w lo r η : ℝ} {i j : ℕ} {μ : PMF (Option G.edgeSet)}

def genuine (N : Net V G.edgeSet) (p : G.Walk x y) (g : ℕ → ℝ)
    (lo w : ℝ) : Set (G.edgeSet × Bool) :=
  {z | z.1.val ∈ p.edges ∧ ∃ k, Hit g p.length lo w k ∧ endpoint N z.1 z.2 = p.getVert k}

def zone (N : Net V G.edgeSet) (p : G.Walk x y) (i j : ℕ) : Set (G.edgeSet × Bool) :=
  {z | z.1.val ∈ p.edges ∧ ∃ k, i ≤ k ∧ k ≤ j ∧ endpoint N z.1 z.2 = p.getVert k}

theorem accepts (hor : IsOrientation G N) (q : Passage g p.length r lo w i j)
    (T : BandTest V S) (s : S) {z : Report G}
    (he : source z ∈ liveSet (portion p i j)) (ha : Accurate N p g w z) :
    T.decideAt N lo w s z ∈ Sum.inr '' zone N p i j := by
  rcases z with _ | ⟨e,b,a⟩
  · simp [source,liveSet] at he
  have hm : e ∈ portion p i j := by simpa [source,liveSet] using he
  obtain ⟨hp,k,hl,hr,hk⟩ := portion_endpoint hor hm b
  have h := q.accepts hl hr (ha k (hr.trans q.stop) hk)
  exact ⟨(e,b), ⟨hp,k,hl,hr,hk⟩, by simp [decideAt,h]⟩

theorem rejects_bad (hor : IsOrientation G N) (T : BandTest V S) (s : S) {z : Report G}
    (ha : Accurate N p g w z)
    (hb : T.decideAt N lo w s z ∈ Sum.inr '' (genuine N p g lo w)ᶜ) :
    source z ∈ liveSet (outside p) := by
  classical
  rcases z with _ | ⟨e,b,a⟩
  · simp [decideAt] at hb
  by_cases hm : e.val ∈ p.edges
  · obtain ⟨k,hk,hke⟩ := edge_index p hm
    by_cases h : lo ≤ a ∧ a ≤ lo+w
    · have hnot : (e,b) ∉ genuine N p g lo w := by simpa [decideAt,h] using hb
      exfalso
      apply hnot
      refine ⟨hm,?_⟩
      rcases endpoint_at hor e b hke with he|he
      · exact ⟨k,⟨hk.le,a,ha k hk.le he,h⟩,he⟩
      · exact ⟨k+1,⟨hk,a,ha (k+1) hk he,h⟩,he⟩
    · simp [decideAt,h] at hb
  · exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩

omit [Fintype V] in
theorem report_source (T : BandTest V S) (N : Net V G.edgeSet)
    (μ : PMF (Option G.edgeSet)) (s : S) (M : Set (Option G.edgeSet)) :
    chance (T.report N μ s) (source ⁻¹' M) = chance μ M := by
  rw [chance,← PMF.toOuterMeasure_map_apply,marginal]
  rfl

omit [Fintype V] in
theorem trial_chance (T : BandTest V S) (N : Net V G.edgeSet) (μ : PMF (Option G.edgeSet))
    (lo w : ℝ) (s : S) (U : Set (S ⊕ (G.edgeSet × Bool))) :
    chance (T.trial N μ lo w s) U = chance (T.report N μ s) (T.decideAt N lo w s ⁻¹' U) := by
  rw [chance,trial,PMF.toOuterMeasure_map_apply]
  rfl

/-- Every crossing edge works with either endpoint, so randomizing
the endpoint costs no factor of two. Reading errors are paid separately. -/
theorem Reliable.zone_mass (h : T.Reliable p g w η) (hp : p.length = G.dist x y)
    (hor : IsOrientation G N) (he : 0 ≤ η) (q : Passage g p.length r lo w i j)
    (μ : PMF (Option G.edgeSet)) (s : S) :
    chance μ (liveSet (portion p i j)) - η ≤
      chance (T.trial N μ lo w s) (Sum.inr '' zone N p i j) := by
  rw [trial_chance,← report_source T N μ s]
  have hsub : source ⁻¹' liveSet (portion p i j) ⊆
      T.decideAt N lo w s ⁻¹' (Sum.inr '' zone N p i j) ∪ {z | ¬ Accurate N p g w z} := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun hn => accepts hor q T s hz (not_not.mp hn)
  have ha : chance (T.report N μ s) {z | ¬ Accurate N p g w z} ≤ η :=
    h.report hp he N μ s
  exact sub_le_iff_le_add.mpr (((chance_mono hsub).trans (chance_union _ _ _)).trans
    (add_le_add le_rfl ha))

theorem Reliable.bad_mass (h : T.Reliable p g w η) (hp : p.length = G.dist x y)
    (hor : IsOrientation G N) (he : 0 ≤ η) (μ : PMF (Option G.edgeSet)) (lo : ℝ) (s : S) :
    chance (T.trial N μ lo w s) (Sum.inr '' (genuine N p g lo w)ᶜ) ≤
      chance μ (liveSet (outside p)) + η := by
  rw [trial_chance,← report_source T N μ s]
  have hsub : T.decideAt N lo w s ⁻¹' (Sum.inr '' (genuine N p g lo w)ᶜ) ⊆
      source ⁻¹' liveSet (outside p) ∪ {z | ¬ Accurate N p g w z} := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun hn => rejects_bad hor T s (not_not.mp hn) hz
  exact ((chance_mono hsub).trans (chance_union _ _ _)).trans
    (add_le_add le_rfl (h.report hp he N μ s))

end PathPrinting.Electrical.BandTest
