module

public import PathPrinting.BudgetWindow
public import PathPrinting.BudgetProduct

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Locality SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {U θ γ : ℝ} {c : V → ℝ} {f : Span p.length → V → ℝ}
  {S : Finset (Span p.length)} {X : Span p.length → ℝ}

/-- Cauchy-Schwarz with the actual selected length, not the length of
the whole path. This is the saving used by each shifted clock. -/
theorem meter_sum {n : ℕ} (A : Finset (Span n)) (Y m : Span n → ℝ)
    (hm : ∀ I, 0 ≤ m I) (hU : 0 ≤ U) (hy : ∀ I ∈ A, 0 ≤ Y I)
    (hb : ∀ I ∈ A, (Y I)^2 ≤ 16*U*I.len*m I) :
    (∑ I ∈ A, Y I)^2 ≤ 16*U*(∑ I ∈ A, (I.len:ℝ))*(∑ I ∈ A, m I) := by
  have hsum : ∑ I ∈ A, Y I ≤ Real.sqrt (16*U) *
      (Real.sqrt (∑ I ∈ A, (I.len:ℝ)) * Real.sqrt (∑ I ∈ A, m I)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.sum_sqrt_mul_sqrt_le A (fun I => Nat.cast_nonneg I.len) hm) (Real.sqrt_nonneg _))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I hI
    rw [← mul_assoc,← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (hb I hI)
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg hy) hsum 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hm i)),← mul_assoc] at hsq
  exact hsq

def OnSpans (p : G.Walk s t) (c : V → ℝ) (U θ : ℝ) (S : Finset (Span p.length))
    (X : Span p.length → ℝ) :=
  ∀ I ∈ S, Meter G c (p.getVert I.left) (p.getVert I.right) I.len U θ (X I)

theorem OnSpans.sum (hx : OnSpans p c U θ S X) (hu : 1 ≤ U) (hc : ∀ v, 0 ≤ c v)
    (g : Span p.length → V → ℝ) (hg : ∀ I ∈ S,
      g I (p.getVert I.left) = 1 ∧ g I (p.getVert I.right) = 1 ∧
      PathEnergy.energy G (g I) ≤ θ/(4*(U*I.len))) :
    (∑ I ∈ S, X I)^2 ≤ 16*U*(∑ I ∈ S, (I.len:ℝ))*
      (∑ I ∈ S, OnePin.normSq c (g I)) :=
  meter_sum S X (fun I => OnePin.normSq c (g I)) (fun _ => OnePin.norm_nonneg _ _ hc)
    (zero_le_one.trans hu) (fun I hi => (hx I hi).positive.le)
    (fun I hi => (hx I hi).upper _ (hg I hi).1 (hg I hi).2.1 (hg I hi).2.2)

theorem OnSpans.global (hx : OnSpans p c U θ S X) (hu : 1 ≤ U) (hc : ∀ v, 0 ≤ c v)
    (ht : 0 < θ) (hf : Profiles p U (θ/16) γ f) (hs : Separate S) :
    (∑ I ∈ S, X I)^2 ≤ 16*U*p.length*(overlap (Fintype.card V) U (θ/16) γ *
      OnePin.mass (Slots.cut G s c)) := by
  have hu' := zero_lt_one.trans_le hu
  have hsum := hx.sum hu hc f (fun I _ => ⟨(span_pins hf hu I).1,(span_pins hf hu I).2,
    hf.budget_in I le_rfl (by have := I.pos; positivity) le_rfl (by positivity) (by linarith)⟩)
  have hl : ∑ I ∈ S, (I.len:ℝ) ≤ p.length := by exact_mod_cast span_length S hs
  exact hsum.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) (hf.mass S hs c hc)
    (Finset.sum_nonneg (fun I _ => OnePin.norm_nonneg _ _ hc)) (by positivity))

end PathPrinting.Electrical
