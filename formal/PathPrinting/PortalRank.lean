module

public import PathPrinting.PortalTry

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection

/-- Uniform in the selected distance scale. T is the coefficient of
a full calibration and A that of one scan or one replay. -/
def price (w h U : ℕ) (D : ℝ) (P : Settings) :=
  let T := Locality.rate P.bits P.shots D P.θ
  let A := Sheet.tariff w h U P*Real.sqrt D
  T+(tests w*(T+(h*(((348*h^2:ℕ):ℝ)+T)+A))+width w*A)

def hazard (w h : ℕ) (P : Settings) :=
  P.batchRisk + (tests w*(2/2^h:ℝ) + width w*(1/(2:ℝ)^(20*h)))

theorem price_nonneg (w h U : ℕ) (D : ℝ) (P : Settings) : 0 ≤ price w h U D P := by
  have := Sheet.tariff_nonneg w h U P
  unfold price Locality.rate
  positivity

theorem hazard_nonneg {P : Settings} (hp : Precision P) (w h : ℕ) : 0 ≤ hazard w h P := by
  have := batch_nonneg hp
  unfold hazard
  positivity

variable {c : Sheet} {n U : ℕ} {G : SimpleGraph (Fin n)} {s t a b : Fin n}
    {p : G.Walk s t} {D σ γ : ℝ} {f : Span p.length → Fin n → ℝ}
    {P : Settings} {d : Fin n → ℕ}

theorem World.local_le (h : World p P d D σ γ f) (I : Span p.length)
    (hf : c.Fits n) (U : ℕ) (hh : (c.H:ℝ) ≤ D*I.len) :
    localCost c n (Locality.allowance P.bits P.shots D P.θ (weight d) f I)
      (Sheet.tariff c.w c.h U P * Real.sqrt (c.H*OnePin.normSq (weight d) (f I))) ≤
      price c.w c.h U D P * loadAt d f I := by
  let m := OnePin.normSq (weight d) (f I)
  let T := Locality.rate P.bits P.shots D P.θ
  let A := Sheet.tariff c.w c.h U P * Real.sqrt D
  let L := loadAt d f I
  have hm : 0 ≤ m := OnePin.norm_nonneg _ _ (weight_nonneg _)
  have hL : 1 ≤ L := h.load_ge I
  have ha : Sheet.tariff c.w c.h U P * Real.sqrt (c.H*m) ≤ A*L := by
    rw [show A*L = Sheet.tariff c.w c.h U P * Real.sqrt (D*(I.len*m)) by
      rw [Real.sqrt_mul (zero_le_one.trans h.wide),← mul_assoc]; rfl]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [← mul_assoc]; gcongr))
      (Sheet.tariff_nonneg ..)
  have ht : (c.tape n:ℝ) ≤ ((348*c.h^2:ℕ):ℝ)*L :=
    ((Nat.cast_le (α := ℝ)).mpr hf.cap).trans (le_mul_of_one_le_right (by positivity) hL)
  calc
    _ ≤ T*L+(tests c.w*(T*L+(c.h*(((348*c.h^2:ℕ):ℝ)*L+T*L)+A*L))+width c.w*(A*L)) := by
      unfold localCost cost Sheet.cost
      gcongr <;> exact le_rfl
    _ = _ := by unfold price; dsimp only [T,A,L]; ring

theorem risk_le (hf : c.Fits n) (hp : Precision P) (hu : c.Limits n U P) :
    P.batchRisk+risk c n P ≤ hazard c.w c.h P := by
  have := (hf.errors hp hu.precise).2
  unfold risk hazard
  gcongr

end PathPrinting.Blocks.Portal
