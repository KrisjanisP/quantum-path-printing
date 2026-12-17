module

public import PathPrinting.InspectBound

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Chart
open Kruskal Electrical SimpleGraph Balls Paid
open scoped GraphFlow

def uniformCharge {V : Type} (z : Chart V) (n N : ℕ) (A : ℝ) :=
  (n:ℝ)*N*((z.budget:ℝ)*(z.budget*z.price A+z.price A))

variable {V : Type} [Fintype V] [DecidableEq V] {D E : SimpleGraph V} {c : V → ℕ}
    {P : Settings} {z : Chart V} {n L : ℕ} {a b : V} {p : (tree E z.key).Walk a b}
    {M : ℝ} {f : V → ℝ}

/-- Baseline pricing from one profile shared by all eligible subwalks. -/
theorem common (hb : z.Bands n p) (hP : Precision P) (hL : ∀ i < n, z.size i ≤ L)
    (hf : ∀ v ∈ p.support, f v = 1) (he : PathEnergy.energy D f ≤ P.θ/(16*L))
    (hm : 1 ≤ M) (hc : 16*(L:ℝ)*OnePin.normSq (weight c) f ≤ P.θ*M)
    (hcap : M ≤ (Calibration.clock P.clocks)^2) :
    z.Bill P c D E n p (z.uniformCharge n (Fintype.card V) (effort P M)) := by
  have ha : 0 ≤ effort P M := by unfold effort; positivity
  have hl : z.Lit P c D n p (fun _ _ => effort P M) := by
    refine ⟨fun _ _ => ha, ?_⟩
    intro i hi x y q hq _
    have hsize : (z.size i : ℝ) ≤ L := by exact_mod_cast hL i hi
    have hpos : (0 : ℝ) < z.size i := by exact_mod_cast hb.pos i
    have hscale : 16*(z.size i:ℝ) ≤ 16*L :=
      mul_le_mul_of_nonneg_left hsize (by norm_num)
    refine ⟨f,M,fun v hv => hf v (hq.support_subset hv),?_,hm,?_,hcap,le_rfl⟩
    · exact he.trans (div_le_div_of_nonneg_left hP.pos.le (by positivity) hscale)
    · exact (mul_le_mul_of_nonneg_right hscale
        (OnePin.norm_nonneg _ f (weight_nonneg c))).trans hc
  obtain ⟨w, hw, hd⟩ := Bill.flat (E := E) hb.simple ha hl
  refine ⟨w, hw, le_trans hd ?_⟩
  unfold uniformCharge
  have hp := hb.simple.length_lt
  have hlen : 1 + (p.length : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 1+p.length ≤ Fintype.card V by omega)
  have hprice := ha.trans (z.price_ge ha)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg _))
    (by positivity)

/-- Fallback with the constant-one profile. -/
theorem constant (hb : z.Bands n p) (hP : Precision P) (hL : ∀ i < n, z.size i ≤ L)
    (hm : 1 ≤ M) (hc : 16*(L:ℝ)*OnePin.normSq (weight c) (fun _ => 1) ≤ P.θ*M)
    (hcap : M ≤ (Calibration.clock P.clocks)^2) :
    z.Bill P c D E n p (z.uniformCharge n (Fintype.card V) (effort P M)) := by
  refine common (f := fun _ => 1) hb hP hL (fun _ _ => rfl) ?_ hm hc hcap
  rw [PathEnergy.energy_one]
  exact div_nonneg hP.pos.le (by positivity)

end PathPrinting.Blocks.Inspection.Chart
