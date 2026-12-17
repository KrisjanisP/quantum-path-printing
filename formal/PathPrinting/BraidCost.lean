module

public import PathPrinting.BraidDeed
public import PathPrinting.BraidPlot

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Braid.Setup
open Physical Rail Adversary
variable {n K r q m : ℕ} {hk : K < n} (c : Setup r q m)

def quote (z : Names hk c.hr q × Pick r m) (i : Fin n × Fin n) : ℝ :=
  c.price z.2 (z.1.val.symm i.1) (z.1.val.symm i.2)

theorem quote_sum (y : Names hk c.hr q) (i : Fin n × Fin n) :
    ∑ p, c.quote (y,p) i ≤ 36*((r:ℝ)*r*m) := by
  have hh := fee_sum c.hr c.e m (c.read (y.val.symm i.1),c.read (y.val.symm i.2))
  unfold quote price
  exact_mod_cast hh

private theorem pay_lost (y : Names hk c.hr q) (p : Pick r m) (i : Fin n × Fin n)
    (ha : (Rail.graph c.x).Adj (y.val.symm i.1) (y.val.symm i.2))
    (hb : ¬ (Rail.graph c.x).Adj ((c.turn y p).val.symm i.1) ((c.turn y p).val.symm i.2)) :
    ((r*r*m : ℕ):ℝ) ≤ c.quote (y,p) i * c.quote (c.turn y p,inverse p) i := by
  have hh := c.pay_edge p ha hb
  unfold PaidEdge at hh
  simp only [quote,c.turn_pos]
  exact_mod_cast hh

theorem changed (y : Names hk c.hr q) (p : Pick r m) (i : Fin n × Fin n)
    (h : c.oracle y i ≠ c.oracle (c.turn y p) i) :
    ((r*r*m : ℕ):ℝ) ≤ c.quote (y,p) i * c.quote (c.turn y p,inverse p) i := by
  have he : ¬ ((Rail.graph c.x).Adj (y.val.symm i.1) (y.val.symm i.2) ↔
      (Rail.graph c.x).Adj ((c.turn y p).val.symm i.1) ((c.turn y p).val.symm i.2)) := by
    intro he
    apply h
    funext j
    rw [Subsingleton.elim j 0,Bool.eq_iff_iff]
    exact (matrixRaw_eq (SimpleGraph.comap y.val.symm (Rail.graph c.x)) i.1 i.2).trans
      (he.trans (matrixRaw_eq (SimpleGraph.comap (c.turn y p).val.symm (Rail.graph c.x)) i.1 i.2).symm)
  by_cases ha : (Rail.graph c.x).Adj (y.val.symm i.1) (y.val.symm i.2)
  · exact c.pay_lost y p i ha (fun hb => he (iff_of_true ha hb))
  · rw [mul_comm (c.quote (y,p) i)]
    have hb : (Rail.graph c.x).Adj ((c.turn y p).val.symm i.1) ((c.turn y p).val.symm i.2) :=
      Classical.byContradiction fun hb => he (iff_of_false ha hb)
    simpa only [c.turn_back,inverse_twice] using
      c.pay_lost (c.turn y p) (inverse p) i hb (by rw [c.turn_back]; exact ha)

theorem tariff (hk : K < n) :
    Tariff c.oracle (c.pair hk) c.quote (36*((r:ℝ)*r*m)) (r*r*m) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, c.quote_sum, ?_⟩
  exact fun z i h => c.changed z.1 z.2 i h

end PathPrinting.Hidden.Braid.Setup
