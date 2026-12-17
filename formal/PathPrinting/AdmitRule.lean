module

public import PathPrinting.LightRoot
public import PathPrinting.AdmitStage

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Paid

/-- Accuracy for the score gap can be chosen after the public relative
deficit target, before either graph or any of the samples. -/
theorem admission_plan {R : Rules} {g : ℕ} {ζ ε : ℝ} (hf : R.Fixed)
    (hg : R.γ = (1/2:ℝ)^g) (hz : 0 < ζ) (he : 0 < ε)
    (n : ℕ) (M : ℝ) (draw run : ℕ) :
    ∃ A : Kit, A.Fits R M (ε/2) ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run ∧
      4*(5*A.P.θ) < R.γ*ζ/64 := by
  have := hf.fit.gamma
  obtain ⟨A,h,h₁,h₂,h₃,hθ⟩ := fine_plan hf hg
    (by positivity : 0 < R.γ*ζ/2560) (half_pos he) n M draw run
  exact ⟨A,h,h₁,h₂,h₃,by linarith [mul_pos hf.fit.gamma hz]⟩

namespace Kit
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {A : Kit} {R : Rules} {M ε T Z μ ζ : ℝ} {c : V → ℕ}

def screen (A : Kit) (G D : SimpleGraph V) (c : V → ℕ) (x y : V) (R : Rules) :
    Paid (A.Setting × ((V × V) ⊕ (Fin A.b.count → Option D.edgeSet))) :=
  (A.assess G D c x y R).seq fun
    | (z,some s) => ret (z,Sum.inl s)
    | (z,none) => ((A.dial c z.1 z.2).admission D x y R (A.batch z.1)).send
        fun d => (z,Sum.inr d)

def Screened (A : Kit) (p : D.Walk x y) (R : Rules) (Z ζ : ℝ) :
    (V × V) ⊕ (Fin A.b.count → Option D.edgeSet) → Prop
  | .inl s => Forward p R s
  | .inr d => lightRate R.q R.D R.ξ*p.length < (p.length:ℝ)-Z ∧ Admitted p R.q ζ d

def screenPrice (A : Kit) (T : ℝ) := A.price T + 2*Dial.rowTime A.b T

omit [Fintype V] in
theorem Fits.extra_risk (h : A.Fits R M ε) (c : V → ℕ) (z : A.Setting) :
    2*(A.dial c z.1 z.2).rowRisk (A.batch z.1) A.δ ≤ ε := by
  have hK : 4 ≤ (A.b.K:ℝ) := by exact_mod_cast (show 4 ≤ A.b.K by rw [h.ceiling]; omega)
  have hδ := h.positive
  have hη := h.precise.risk
  have hbatch := h.batch_nonneg
  have h₁ : 4*A.δ ≤ ε/2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ.le) h.trials
    linarith [Nat.cast_nonneg (α := ℝ) A.b.count]
  have h₂ : A.b.count*2*A.P.η ≤ ε/2 := by
    apply le_trans _ h.probes
    apply le_add_of_nonneg_of_le (by positivity)
    gcongr
    linarith
  simp only [dial,batch,Dial.rowRisk]
  linarith only [h₁,h₂]

/-- Conditional use of the two new rows only on abstention. The fresh
laws may depend on the clock and main exponent chosen in the first stage. -/
theorem Fits.screen_meets (h : A.Fits R M (ε/2)) (he : 0 < ε)
    (hp : Witness p μ) (hm : 0 < μ) (hq : R.q = quota μ R.γ) (hT : 0 ≤ T)
    (hz : 0 < ζ) (hz' : ζ < 1) (hgap : 4*(5*A.P.θ) < R.γ*ζ/64)
    (ha : Meets (A.assess G D c x y R)
      (fun z => A.Live G c p R T z.1 ∧ Dial.Outcome p R Z z.2) (A.price T) (ε/2)) :
    Meets (A.screen G D c x y R)
      (fun z => A.Live G c p R T z.1 ∧ A.Screened p R Z ζ z.2) (A.screenPrice T) ε := by
  refine Meets.weaken ?_ (fun _ hz => hz) le_rfl (le_of_eq (add_halves ε))
  apply ha.seq (half_pos he).le
  rintro ⟨z,(_|s)⟩ ⟨hl,ho⟩
  · have hb := hl.2.1.admission_meets hl.2.2 hp hm hq hz hz' hgap
    apply (hb.weaken (fun _ hh => hh) le_rfl (h.extra_risk c z)).send
    exact fun _ hh => ⟨hl,ho,hh⟩
  · exact ret_meets ⟨hl,ho⟩ (by unfold Dial.rowTime; positivity) (half_pos he).le

end Kit
end PathPrinting.Electrical
