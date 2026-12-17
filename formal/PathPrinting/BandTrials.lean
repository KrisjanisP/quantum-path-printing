module

public import PathPrinting.BandChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence BandTest

def hitRate (γ w n : ℝ) := γ*w/(2048*n)
def lossRate (γ w n r ε : ℝ) := 2048*((n-r)+ε*n)/(γ*w)

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {T : BandTest V S}
  {F : G.edgeSet → ℝ} {f : V → ℝ} {μ : PMF (Option G.edgeSet)}
  {lo w γ ε η : ℝ}

/-- The first bad return has the ratio bound, independently of the
retry cap. The separate exhaustion bound decays geometrically. -/
theorem Bracket.contamination (h : Bracket p N F f T μ w γ ε η)
    (hi : Internal (energy F) lo w) (hd : (p.length:ℝ)-energy F ≤ w/2)
    (he : ε + η ≤ hitRate γ w p.length) (m : ℕ) (s : S) :
    chance (T.select N μ lo w m s) (some '' (genuine N p (voltage p f) lo w)ᶜ) ≤
        lossRate γ w p.length (energy F) (ε+η) ∧
      chance (T.select N μ lo w m s) {none} ≤ (1-hitRate γ w p.length)^m := by
  obtain ⟨i,j,q⟩ := h.profile.passage hi
  have hw : 0 < w := by linarith [hi.wide]
  have hg := h.samples.rate
  have hn := h.samples.pos
  have ha : 0 < hitRate γ w p.length := by unfold hitRate; positivity
  have hl (t : S) : hitRate γ w p.length ≤
      chance (T.trial N μ lo w t) (Sum.inr '' zone N p i j) := by
    have heq : γ*w^2/(1024*p.length*w) = 2*hitRate γ w p.length := by
      unfold hitRate
      field_simp
      norm_num
    apply le_trans _ (h.zone_lower q hw.le hw (by linarith [q.length]) t)
    linarith
  have hj : ((p.length - energy F)/p.length + ε + η)/hitRate γ w p.length =
      lossRate γ w p.length (energy F) (ε+η) := by
    unfold hitRate lossRate
    field_simp
    ring
  rw [← hj]
  exact h.trials ha hl m s

theorem Bracket.miss_band (h : Bracket p N F f T μ w γ ε η)
    (hi : Internal (energy F) lo w) (hd : (p.length:ℝ)-energy F ≤ w/2)
    (he : ε + η ≤ hitRate γ w p.length) (m : ℕ) (s : S) :
    miss (T.select N μ lo w m s) (fun z => z ∈ some '' genuine N p (voltage p f) lo w) ≤
      lossRate γ w p.length (energy F) (ε+η) + (1-hitRate γ w p.length)^m := by
  obtain ⟨hb,hn⟩ := h.contamination hi hd he m s
  have hsub : {z | z ∉ some '' genuine N p (voltage p f) lo w} ⊆
      (some '' (genuine N p (voltage p f) lo w)ᶜ) ∪ {none} := by
    rintro (_|a) ha
    · exact Or.inr rfl
    · exact Or.inl ⟨a,fun h => ha ⟨a,h,rfl⟩,rfl⟩
  exact ((chance_mono hsub).trans (chance_union _ _ _)).trans (add_le_add hb hn)

end PathPrinting.Electrical
