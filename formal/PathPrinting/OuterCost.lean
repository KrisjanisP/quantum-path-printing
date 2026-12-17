module

public import PathPrinting.OuterReady
public import PathPrinting.OuterTimer
public import PathPrinting.OuterWorld
public import PathPrinting.OuterError

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

def coefficient (n w b U : ℕ) (D : ℝ) (P : Settings) : ℝ :=
  (levels w b:ℝ)*((cutPrice n w b D P+Portal.price w (bits b) U D P)*
    Real.sqrt (overlap n D (P.θ/16) (1/((w:ℝ)+1))))

theorem coefficient_nonneg (n w b U : ℕ) (D : ℝ) (P : Settings) :
    0 ≤ coefficient n w b U D P :=
  mul_nonneg (by positivity) (mul_nonneg
    (add_nonneg (cut_nonneg ..) (Portal.price_nonneg ..)) (Real.sqrt_nonneg _))

variable {n w b U k T : ℕ} {D M : ℝ} {P : Settings}
    {G : SimpleGraph (Fin n)} {s t : Fin n} {d : Fin n → ℕ} {p : G.Walk s t}
    {f : Span p.length → Fin n → ℝ}

theorem level (h : World p P d D (P.θ/16) (1/((w:ℝ)+1)) f)
    (hm : OnePin.mass (Slots.cut G s (weight d)) ≤ M)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (S : Finset (Span p.length)) (hs : Separate S) :
    ∑ I ∈ S, (a*loadAt d f I + c*loadAt d f I) ≤
      ((a+c)*Real.sqrt (overlap n D (P.θ/16) (1/((w:ℝ)+1))))*Real.sqrt (p.length*M) := by
  have ho : 0 ≤ overlap n D (P.θ/16) (1/((w:ℝ)+1)) := by
    have := h.precise.pos
    have hD : 0 < D := zero_lt_one.trans_le h.wide
    unfold overlap
    positivity
  have hmass := h.profile.mass S hs (weight d) (weight_nonneg _)
  rw [Fintype.card_fin] at hmass
  have hsum := span_cost S hs (fun I => OnePin.normSq (weight d) (f I))
    (fun I => OnePin.norm_nonneg _ _ (weight_nonneg d))
    (hmass.trans (mul_le_mul_of_nonneg_left hm ho))
  simp only [← add_mul,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (add_nonneg ha hc)).trans_eq ?_
  rw [Real.sqrt_mul ho,Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

variable [NeZero n]

/-- Sum the actual charged intervals with a single profile family.
The cap on mass need only hold in the source component. -/
theorem Menu.prints (z : Menu n w b) (r : Rules n w b U D P)
    (h : World p P d D (P.θ/16) (1/((w:ℝ)+1)) f) (hw : Bounded (core G s t) w)
    (hne : s ≠ t) (hm : OnePin.mass (Slots.cut G s (weight d)) ≤ M)
    (ht : ∀ e, (z.engine P d G).limit e ≤ T)
    (hn : n ≤ 2^k) (hr : w+1 ≤ 2^k) (hk : 5*k ≤ b)
    (hp : P.batchRisk ≤ 1/(2:ℝ)^(bits b)) :
    Meets ((z.engine P d G).execute T (levels w b) s t) (Engine.Printed G s t)
      (coefficient n w b U D P*Real.sqrt (G.dist s t*M)) (1/(2:ℝ)^b) := by
  have hl : 0 < p.length := by
    rw [h.shortest]
    exact Nat.pos_of_ne_zero (dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne,p.reachable⟩)
  have hf : p.length ≤ n := by simpa using (p.isPath_of_length_eq_dist h.shortest).length_lt.le
  have he : p.length*(cutRisk b P+Portal.hazard w (bits b) P) ≤ 1/(2:ℝ)^b :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf)
      (add_nonneg (cutRisk_nonneg h.precise _) (Portal.hazard_nonneg h.precise _ _))).trans
      (failure_le hr hn hk hp)
  rw [coefficient,mul_assoc,← h.shortest]
  exact ((z.reliable r h hw).execute ht hl (hf.trans r.pins)
    (level h hm (cut_nonneg ..) (Portal.price_nonneg ..))).weaken (fun _ x => x) le_rfl he

end PathPrinting.Blocks.Outer
