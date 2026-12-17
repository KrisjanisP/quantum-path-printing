module

public import PathPrinting.Probe
public import PathPrinting.FirstCost
public import PathPrinting.SpanCost
public import PathPrinting.ProfileMass

@[expose] public section
noncomputable section
namespace PathPrinting.Locality
open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G H : SimpleGraph V} {x y : V}
  {q : G.Walk x y} {U σ γ : ℝ} {f : Span q.length → V → ℝ}

/-- Coefficient for one calibrated probe, counting controlled walk
powers in the doubling prefix and one follow-up at the selected clock. -/
def rate (a n : ℕ) (U θ : ℝ) : ℝ :=
  n * (12 * ((a:ℝ)+2) * Real.sqrt (4*U/θ))

def allowance (a n : ℕ) (U θ : ℝ) (c : V → ℝ) {d : ℕ}
    (f : Span d → V → ℝ) (I : Span d) : ℝ :=
  rate a n U θ * Real.sqrt (I.len * OnePin.normSq c (f I))

theorem Profiles.level_cost (p : Profiles q U σ γ f)
    (a n : ℕ) (θ : ℝ) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (s : Finset (Span q.length)) (hs : Separate s) :
    ∑ I ∈ s, allowance a n U θ c f I ≤
      rate a n U θ * (Real.sqrt q.length *
        Real.sqrt (overlap (Fintype.card V) U σ γ * OnePin.mass (cut G x c))) := by
  unfold allowance
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (span_cost s hs (fun I => OnePin.normSq c (f I))
    (fun I => OnePin.norm_nonneg _ _ hc) (p.mass s hs c hc)) (by unfold rate; positivity)

lemma Profiles.budget_in (p : Profiles q U σ γ f) (I : Span q.length)
    (hHG : H ≤ G) {h θ : ℝ} (hh : 0 < h) (hh' : h ≤ U*I.len)
    (hσ : 0 < σ) (hσ' : 4*σ ≤ θ) : PathEnergy.energy H (f I) ≤ θ/(4*h) := by
  have hl := hh.trans_le hh'
  apply ((ClockReuse.energy_mono H G _ hHG).trans (p.budget I)).trans
  apply (div_le_div_iff₀ hl (by positivity : 0 < 4*h)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hh' hσ.le, mul_le_mul_of_nonneg_right hσ' hl.le]

/-- A fixed path profile suffices for arbitrary further edge deletions
and either choice of pin in the original ball. The cap only uses the
original component mass. A successful outcome includes the local charge. -/
theorem Profiles.probe_failure (p : Profiles q U σ γ f) (I : Span q.length)
    (L : Layout V Bool H.edgeSet D) (hHG : H ≤ G) (K a n : ℕ) (c : V → ℝ)
    (h θ η : ℝ) (hU : 1 ≤ U) (hσ : 0 < σ) (hσ' : 4*σ ≤ θ) (hθ' : θ ≤ 1)
    (hh : 0 < h) (hh' : h ≤ U*I.len) (hc : ∀ v, 1 ≤ c v)
    (hv : L.Valid c h) (hor : GraphFlow.IsOrientation H L.G)
    (hpins : ∀ b, ClockReuse.Ball G (q.getVert I.left) (L.pin b) (U*I.len))
    (hcap : 4*U/θ * (q.length*OnePin.mass (cut G x c)) ≤ (Calibration.clock K)^2)
    (hprec : 2/(2:ℝ)^a ≤ θ/8) (hn : 0 < n) (hη : 0 < η)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*(θ/8)^2) :
    (Confidence.batch (L.probeP K a h) (L.probeP_mem K a h)).real
      {ω | ¬ (L.ProbeSuccess K a h θ (Confidence.estimate n ω) ∧
        ∀ i, first (Confidence.estimate n ω) (θ/2) = some i →
          (work a 1 n i : ℝ) ≤ allowance a n U θ c f I)} ≤
      Fintype.card (Index K) * η := by
  have hθ : 0 < θ := by linarith
  have hc' : ∀ v, 0 ≤ c v := fun v => zero_le_one.trans (hc v)
  let M := 4*U/θ * (I.len * OnePin.normSq c (f I))
  have hm := p.uniform_cap hU I c hc hθ hθ'
  have he := p.budget_in I hHG hh hh' hσ hσ'
  have hx := p.ball _ _ (hpins true)
  have hy := p.ball _ _ (hpins false)
  have hmass (j : ℕ) (hj : M ≤ (Calibration.clock j)^2) :
      4*h*OnePin.normSq c (f I) ≤ θ*(Calibration.clock j)^2 := by
    calc
      _ ≤ 4*(U*I.len)*OnePin.normSq c (f I) :=
        mul_le_mul_of_nonneg_right (by gcongr) (OnePin.norm_nonneg _ _ hc')
      _ = θ*M := by unfold M; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hj hθ.le
  apply Confidence.batch_spec (L.probeP K a h) (L.probeQ K h) (L.probeP_mem K a h)
    (θ/8) (θ/8) η n hn (by positivity) hη (L.probe_bias K a h θ hprec) hlog
    (fun est => L.ProbeSuccess K a h θ est ∧
      ∀ i, first est (θ/2) = some i → (work a 1 n i : ℝ) ≤ allowance a n U θ c f I)
  intro est hacc
  have ha (j : Index K) : |est j - L.probeQ K h j| ≤ θ/4 :=
    (hacc j).trans (by linarith)
  refine ⟨L.probe_success K a c (f I) h θ est hh hθ hc' hv hor hx hy he
    (hmass K (hm.2.trans hcap)) ha, ?_⟩
  intro i hi
  have hstop (j : Fin (K+1)) (hj : M ≤ (Calibration.clock j)^2) : est (j,false) ≤ θ/2 := by
    have hs := L.profile_quarter c (f I) h (Calibration.clock j) θ hh
      (Calibration.clock_ge_two j) hc' hv hor hx hy hθ he (hmass j hj)
    have hu := (abs_le.mp (ha (j,false))).2
    simp only [Layout.probeQ,probeSign, Bool.false_eq_true, ite_false] at hu
    linarith
  apply (first_cost est (θ/2) i hi M hm.1 hstop a n).trans
  unfold allowance rate M
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4*U/θ)]
  exact le_of_eq (by ring)

end PathPrinting.Locality
