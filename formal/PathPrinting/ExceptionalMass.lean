module

public import PathPrinting.ExceptionalSet

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Slots MeasureTheory

def lightRate (q D ξ : ℝ) := min (q/16) (q/16*ξ/(2*D+1))

theorem lightRate_pos {D ξ q : ℝ} (hd : 0 ≤ D) (hx : 0 < ξ) (hq : 0 < q) :
    0 < lightRate q D ξ := by unfold lightRate; positivity

variable {V A : Type} [Fintype V] [Fintype A] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ} {D B ξ q γ ε H : ℝ}

private theorem sum_square_union {E : Type} [DecidableEq E] (f : E → ℝ) (s t : Finset E) :
    ∑ e ∈ s ∪ t, (f e)^2 ≤ (∑ e ∈ s, (f e)^2) + ∑ e ∈ t, (f e)^2 := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem spoiled_energy (ho : IsOrientation G N) (hp : p.length = G.dist x y)
    (hF : Electric N x y F) (hd : 0 ≤ D) (hb : 1 ≤ B) (hξ : 0 < ξ) (hq : 0 < q)
    (hs : (p.length:ℝ)-energy F ≤ lightRate q D ξ*p.length) :
    ∑ e ∈ spoiled p N D B ξ q, (F e)^2 ≤ (q/16 + 2*(q/1024) + q/16)*p.length := by
  classical
  have hl := mul_le_mul_of_nonneg_right (min_le_left (q/16) (q/16*ξ/(2*D+1)))
    (Nat.cast_nonneg p.length)
  have hr := mul_le_mul_of_nonneg_right (min_le_right (q/16) (q/16*ξ/(2*D+1)))
    (Nat.cast_nonneg p.length)
  have hsmall : (2*D+1)*((p.length:ℝ)-energy F) ≤ q/16*p.length*ξ := by
    have h := hs.trans hr
    rw [div_mul_eq_mul_div] at h
    linarith [(le_div_iff₀ (by linarith : 0 < 2*D+1)).mp h]
  have hoff : ∑ e ∈ outside p, (F e)^2 ≤ q/16*p.length :=
    (off_path_energy_le_deficit N ho p (p.isPath_of_length_eq_dist hp) hF).trans (hs.trans hl)
  have he (s : Finset G.edgeSet) : ∑ e ∈ s, (F e)^2 ≤ s.card := by
    calc
      _ ≤ ∑ _e ∈ s, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        nlinarith [electric_current_abs_le_one hF e,sq_abs (F e),abs_nonneg (F e)]
      _ = _ := by simp
  let t := indexed p (exceptions p N D B ξ)
  have hidx := (he t).trans (small_exceptions ho hp hF hd hb hξ hsmall)
  have hcent := (he _).trans (noncentral_card p (q/1024) (by positivity))
  apply (sum_square_union F (outside p) (noncentral p (q/1024) ∪ t)).trans
  apply (add_le_add hoff (sum_square_union F (noncentral p (q/1024)) t)).trans
  linarith

local instance massOption {E : Type} : MeasurableSpace (Option E) := ⊤

/-- Use the measurement allowance once on the combined event. Nulls
are excluded before counting bad trial occurrences. -/
theorem spoiled_mass (L : Layout V Bool G.edgeSet A) (ho : IsOrientation G L.G)
    {p : G.Walk (L.pin true) (L.pin false)}
    (hp : p.length = G.dist (L.pin true) (L.pin false)) (hl : 0 < p.length)
    (hF : Electric L.G (L.pin true) (L.pin false) F)
    (hd : 0 ≤ D) (hb : 1 ≤ B) (hξ : 0 < ξ) (hq : 0 < q)
    (hs : (p.length:ℝ)-energy F ≤ lightRate q D ξ*p.length)
    (hg : 0 < γ) (hH : (p.length:ℝ) ≤ H) (hu : H ≤ 16*p.length/γ)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState H J 1‖ + 2/(2:ℝ)^a ≤ ε) (he : ε ≤ q/16) :
    (L.edgeDraw J a hJ H).toMeasure.real (liveSet (spoiled p L.G D B ξ q)) ≤ q/4 := by
  classical
  have hn : (0:ℝ) < p.length := by exact_mod_cast hl
  have hr := sub_nonneg.mp (path_deficit_nonneg L.G ho p (p.isPath_of_length_eq_dist hp) hF)
  have hfac := (prefactor hn hg hH hu (energy_nonneg F) hr).2
  have hb' := spoiled_energy ho hp hF hd hb hξ hq hs
  have hmass := mul_le_mul hfac hb' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [show 1/(p.length:ℝ)*((q/16 + 2*(q/1024) + q/16)*p.length) =
    q/16 + 2*(q/1024) + q/16 by field_simp] at hmass
  have ha := (L.edgeDraw_error J a hJ (hn.trans_le hH) hv hc hF
    (liveSet (spoiled p L.G D B ξ q))).trans herr
  unfold liveSet at ha ⊢
  rw [edgeLaw_finset] at ha
  linarith [(abs_le.mp ha).2]

end PathPrinting.Electrical
