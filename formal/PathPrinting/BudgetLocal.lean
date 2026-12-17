module

public import PathPrinting.BudgetSum

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Locality SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V} {p : G.Walk s t}
  {U θ γ τ b Z : ℝ} {d : ℕ} {c : V → ℝ} {f : Span p.length → V → ℝ}
  {S : Finset (Span p.length)} {X : Span p.length → ℝ}

/-- Localize to a parent ball. The per-interval requirement is a
comparison between the parent tolerance and the child's energy budget.
The multiplier `b` is one for ordinary work and η N^32 for abstentions. -/
theorem OnSpans.localized (hx : OnSpans p c U θ S X) (hu : 1 ≤ U) (hc : ∀ v, 0 ≤ c v)
    (ht : 0 < θ) (hf : Profiles p U (θ/16) γ f) (hs : Separate S)
    (hp : Meter G c x y d U τ Z) (hd : 0 < d) (hb : 0 < b)
    (hpin : ∀ I ∈ S, ClockReuse.Ball G x (p.getVert I.left) d ∧
      ClockReuse.Ball G x (p.getVert I.right) d)
    (hscale : 256*U*τ ≤ b*θ) (hl : b*(∑ I ∈ S, (I.len:ℝ)) ≤ d) :
    b*(∑ I ∈ S, X I)^2 ≤ 256*U*overlap (Fintype.card V) U (θ/16) γ * Z^2 := by
  have hu' := zero_lt_one.trans_le hu
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨q,hq,hball,he,hm⟩ := hp.parent
  let g (I : Span p.length) (v : V) := q v * f I v
  have hg (I : Span p.length) (hi : I ∈ S) :
      g I (p.getVert I.left) = 1 ∧ g I (p.getVert I.right) = 1 ∧
      PathEnergy.energy G (g I) ≤ θ/(4*(U*I.len)) := by
    obtain ⟨ha,hc'⟩ := span_pins hf hu I
    refine ⟨by simp [g,hball _ (hpin I hi).1,ha],
      by simp [g,hball _ (hpin I hi).2,hc'],?_⟩
    have hlen : b*I.len ≤ (d:ℝ) := (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun J : Span p.length => (J.len:ℝ))
        (fun _ _ => Nat.cast_nonneg _) hi) hb.le).trans hl
    have hbound : 256*U*τ*I.len ≤ θ*d := calc
      _ ≤ b*θ*I.len := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
      _ = θ*(b*I.len) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlen ht.le
    have hpos := I.pos
    have hparent : 2*(16*τ/d) ≤ θ/(8*(U*I.len)) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hd' (by positivity)).mpr
      linarith only [hbound]
    apply (product_energy G q _ hq (hf.range I)).trans
    calc
      _ ≤ 2*(16*τ/d) + 2*((θ/16)/(U*I.len)) := by gcongr; exact hf.budget I
      _ ≤ θ/(8*(U*I.len)) + 2*((θ/16)/(U*I.len)) := by gcongr
      _ = _ := by ring
  let O := overlap (Fintype.card V) U (θ/16) γ
  have ho : 0 ≤ O := by unfold O overlap; positivity
  have hmass : ∑ I ∈ S, OnePin.normSq c (g I) ≤ O*(16*Z^2/d) :=
    (product_mass S c q f hc (hf.pointwise S hs)).trans (mul_le_mul_of_nonneg_left hm ho)
  let L := ∑ I ∈ S, (I.len:ℝ)
  have hnn : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ b*(16*U*L*(∑ I ∈ S, OnePin.normSq c (g I))) :=
      mul_le_mul_of_nonneg_left (hx.sum hu hc g hg) hb.le
    _ = 16*U*(b*L)*(∑ I ∈ S, OnePin.normSq c (g I)) := by ring
    _ ≤ 16*U*d*(O*(16*Z^2/d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hmass
        (Finset.sum_nonneg fun _ _ => OnePin.norm_nonneg _ _ hc) (by positivity)
    _ = 256*U*O*Z^2 := by field_simp; ring

end PathPrinting.Electrical
