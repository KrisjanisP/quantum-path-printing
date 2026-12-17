module

public import PathPrinting.InspectBudget
public import PathPrinting.InspectMarks

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal Electrical SimpleGraph Balls Finset

variable {V : Type} [Fintype V] {D G T : SimpleGraph V} {a b : V}
    {p : T.Walk a b} {c : V → ℕ} {P : Settings} {H L N W : ℕ}
    {g : V → ℝ} {F : ℕ → V → ℝ} {s : Finset ℕ}

/-- Cost of one level after summing the products with the outer
profile. The level's length budget is |s| H, not |s| L. -/
theorem Lantern.cauchy (h : Lantern D p P H s N F) (hP : Precision P)
    (c : V → ℕ) (g : V → ℝ) (hw : s.card*H ≤ W*L) :
    ∑ i ∈ s, unitFee P c H g F i ≤ effort P (((W*N:ℕ):ℝ)*load P c L g) := by
  have hm := product_mass s (weight c) g F (weight_nonneg _) h.overlap
  have hθ := hP.pos
  let M := fun i => load P c H (layered g F i)
  have htotal : (s.card:ℝ)*(∑ i ∈ s, M i) ≤ ((W*N:ℕ):ℝ)*load P c L g := by
    have hw' : (s.card:ℝ)*H ≤ W*(L:ℝ) := by exact_mod_cast hw
    have hn := OnePin.norm_nonneg _ g (weight_nonneg c)
    calc
      _ = (s.card:ℝ)*H*(16/P.θ)*(∑ i ∈ s, OnePin.normSq (weight c) (layered g F i)) := by
        simp only [M,load,← mul_sum]
        ring
      _ ≤ (W:ℝ)*L*(16/P.θ)*(N*OnePin.normSq (weight c) g) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hw' (by positivity)) hm
          (sum_nonneg fun _ _ => OnePin.norm_nonneg _ _ (weight_nonneg _)) (by positivity)
      _ = _ := by rw [Nat.cast_mul,load]; ring
  have hs : (∑ i ∈ s, Real.sqrt (M i)) ≤ Real.sqrt (((W*N:ℕ):ℝ)*load P c L g) := by
    apply Real.le_sqrt_of_sq_le
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    simp only [M,Real.sq_sqrt (load_nonneg hP _ _ _)]
    exact htotal
  unfold unitFee effort
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)

def fee (P : Settings) (c : V → ℕ) (size : ℕ → ℕ) (p : T.Walk a b) (g : V → ℝ)
    (F : ℕ → ℕ → V → ℝ) (j : ℕ) (x : V) :=
  unitFee P c (size j) g (F j) (index p x)

def rowCharge (B d : ℕ) (X : ℝ) := (B:ℝ)*(B*((d+1:ℝ)*X)+(d+1:ℝ)*X)

namespace Chart
variable [DecidableEq V] {E : SimpleGraph V} {z : Chart V} {p : (tree E z.key).Walk a b}
    {n : ℕ}

/-- The lamp families need exist only for the fixed realized path.
They never appear in the algorithm, even for replay. -/
theorem bill (hb : z.Bands n p) (hP : Precision P)
    (hc : Capacity G c) (hd : D ≤ G) (he : E ≤ D)
    (hg : Canopy G P c L g) (ho : ∀ v ∈ p.support, g v = 1)
    (hl : ∀ i < n, z.size i ≤ L)
    (hw : ∀ i < n, (marks z.key (z.cut (i+1)) p).card*z.size i ≤ W*L)
    (hf : ∀ i < n, ∃ F, Lantern D p P (z.size i) (marks z.key (z.cut (i+1)) p) N F) :
    z.Bill P c D E n p (n*rowCharge z.budget z.d (effort P (((W*N:ℕ):ℝ)*load P c L g))) := by
  choose! F hF using hf
  let u := fee P c z.size p g F
  have ht := (tree_le E z.key).trans he
  have hLit : z.Lit P c D n p u := by
    refine ⟨fun _ _ => by unfold u fee unitFee effort; positivity,?_⟩
    intro i hi x y q hq h
    exact (hF i hi).shade hP hc hd ht (hb.pos i) (hl i hi) hg ho q hq (hb.pieces i hi q hq h).1
  refine ⟨u,hLit,?_⟩
  rw [Gauge.due,toll]
  apply le_trans (sum_le_sum (g := fun _ => rowCharge z.budget z.d
    (effort P (((W*N:ℕ):ℝ)*load P c L g))) ?_)
  · rw [sum_const,card_range,nsmul_eq_mul]
  intro i hi
  have hi' := mem_range.mp hi
  let S := marks z.key (z.cut (i+1)) p
  have hs := (hF i hi').cauchy hP c g (hw i hi')
  have hu : ∑ j ∈ S, u i (p.getVert j) ≤ effort P (((W*N:ℕ):ℝ)*load P c L g) := by
    apply le_trans _ hs
    refine sum_le_sum fun j hj => ?_
    simp only [u,fee,index_at hb.simple (marks_le hj),le_refl]
  rw [charge_marks]
  change (∑ j ∈ S, rowCharge z.budget z.d (u i (p.getVert j))) ≤ _
  unfold rowCharge
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  gcongr

end Chart
end PathPrinting.Blocks.Inspection
