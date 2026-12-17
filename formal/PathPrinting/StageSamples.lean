module

public import PathPrinting.ExceptionalChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Slots MeasureTheory Confidence

local instance poolOption {E : Type} : MeasurableSpace (Option E) := ⊤

/-- Before the adaptive scale and top-k tie choice, one measured row
supplies the conditional light-stage candidate, with multiplicities. -/
theorem sample_pool {V A : Type} [Fintype V] [Fintype A]
    {G : SimpleGraph V} (L : Layout V Bool G.edgeSet A) (ho : IsOrientation G L.G)
    {p : G.Walk (L.pin true) (L.pin false)} {μ γ ε D ξ δ R : ℝ} {n k K : ℕ}
    (hp : Witness p μ) (hl : 0 < p.length) (hm : 0 < μ) (hg : 0 < γ)
    (hd : 0 ≤ D) (hx : 0 < ξ)
    (hH : (p.length:ℝ) ≤ (2:ℝ)^K) (hu : (2:ℝ)^K ≤ 16*p.length/γ)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c ((2:ℝ)^K))
    (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState ((2:ℝ)^K) J 1‖ + 2/(2:ℝ)^a ≤ ε)
    (he : ε ≤ quota μ γ/16) (he' : ε < 1/24) (hδ : 0 < δ)
    (hn : 1 ≤ quota μ γ*n) (hlog : Real.log (4/δ) ≤ 2*(n:ℝ)*(quota μ γ/16)^2)
    (hk : k = ⌈quota μ γ*n⌉₊)
    (hr : IsResistance G (L.pin true) (L.pin false) R) (cost : ℕ) :
    Paid.Meets (chargedRow (L.edgeDraw J a hJ ((2:ℝ)^K)).toMeasure n cost)
      (fun d => Pool p L.G D ξ (quota μ γ) R ε K n k (batchStream d))
      ((n:ℝ)*cost) (((K:ℝ)+2)*δ) := by
  have hw := sample_choice L ho hp hl hm hg hH hu J a hJ hv hc herr he he' hδ hn hlog hk hr cost
  have hq : 0 < quota μ γ := by unfold quota; positivity
  have hn' : 0 < n := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hn
  have hlog' := (Real.log_le_log (by positivity : 0 < 2/δ)
    (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hδ.le)).trans hlog
  obtain ⟨F,hF,_⟩ := exists_electric_le_path G L.G ho p (p.isPath_of_length_eq_dist hp.1)
  have hr' := electric_resistance L.G ho hr.2.1.distinct hF
  have heq : energy F = R := le_antisymm (hr.2.2 _ hr'.2.1) (hr'.2.2 _ hr.2.1)
  have hs := scarce_row L ho hp.1 hl hF hd hx hq hg hH hu J a hJ hv hc herr he hδ hn'
    hlog' hk K cost
  apply (hw.also hs).weaken _ le_rfl (by linarith)
  rintro d ⟨⟨_,hchoice⟩,hscarce⟩ z hz
  obtain ⟨ht,hall⟩ := hchoice z hz
  refine ⟨ht,?_⟩
  intro t htop
  obtain ⟨m,hm,hmin,hB,hcap⟩ := hall t htop
  refine ⟨m,hm,hmin,hB,?_⟩
  intro hsmall
  exact (hscarce (by rwa [heq])).retained htop m rfl hcap

end PathPrinting.Electrical
