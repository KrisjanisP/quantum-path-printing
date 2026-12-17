module

public import PathPrinting.AdmitSuccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

variable {R : Rules} {A : Kit} {ζ η M ε : ℝ}

/-- Select one precision before seeing the graph. The score gap alone
would not give the needed comparison margin at the largest main scale. -/
theorem orient_plan {g : ℕ} (hf : R.Fixed) (hg : R.γ = (1/2:ℝ)^g)
    (hz : 0 < ζ) (he : 0 < ε) (n : ℕ) (M : ℝ) (draw run : ℕ) :
    ∃ A : Kit, A.Fits R M (ε/2/2) ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run ∧
      4*(5*A.P.θ) < R.γ*ζ/64 ∧ A.P.θ ≤ R.γ*ζ/4096 := by
  have := hf.fit.gamma
  obtain ⟨A,h,h₁,h₂,h₃,hθ⟩ := fine_plan hf hg
    (by positivity : 0 < R.γ*ζ/4096) (half_pos (half_pos he)) n M draw run
  exact ⟨A,h,h₁,h₂,h₃,by linarith [mul_pos hf.fit.gamma hz],hθ⟩

theorem orient_gap {θ H d γ : ℝ} (hd : 0 ≤ d) (hg : 0 < γ) (hH : H ≤ 16*d/γ)
    (hz : 0 < ζ) (hη : 5*ζ ≤ η) (hθ : θ ≤ γ*ζ/4096) (hpos : 0 ≤ θ) :
    192*H*(5*θ) ≤ (η-ζ)*d := by
  calc
    _ ≤ 192*(16*d/γ)*(5*(γ*ζ/4096)) := by gcongr
    _ = 15/4*ζ*d := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd

theorem Kit.orient_scale (A : Kit) (k : ℕ) : 16*2^k ≤ A.heightCap k := by
  rw [show (16:ℕ) = 2^4 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4+k ≤ 10+k+A.P.exponent)

theorem Kit.Fits.orient_risk (h : A.Fits R M (ε/2/2)) (he : 0 < ε) :
    A.b.count*(9*A.P.η) ≤ ε/2 := by
  have hK : 4 ≤ (A.b.K:ℝ) := by exact_mod_cast (show 4 ≤ A.b.K by rw [h.ceiling]; omega)
  have hη := h.precise.risk
  have hbatch := h.batch_nonneg
  rw [← mul_assoc]
  apply le_trans _ (h.probes.trans (by linarith : ε/2/2/2 ≤ ε/2))
  apply le_add_of_nonneg_of_le (by positivity)
  gcongr
  linarith

end PathPrinting.Electrical
