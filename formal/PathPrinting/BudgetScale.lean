module

public import PathPrinting.BudgetOrdinary
public import PathPrinting.BudgetLayer

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open SimpleGraph Slots Balls Paid

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s x y : V}
  {c : V → ℕ} {d : ℕ} {U γ N a η : ℝ} {X : Fin 10 → ℝ}

/-- This function uses the graph, terminals and integer length. It is
for summing estimates in proofs; `grant` still runs the ten experiments. -/
def gauges (G : SimpleGraph V) (c : V → ℕ) (x y : V) (d : ℕ) (U N a : ℝ) :=
  fun i => gauge G c x y d U (theta N a i)

theorem Room.gauges_ok (h : Room (Fintype.card V) N a U γ η)
    (hc : Capacity G c) (hd : 0 < d) :
    Readings G (weight c) x y d U N a (gauges G c x y d U N a) :=
  fun i => gauge_meter hc hd h.reach (h.precision i).1 (h.precision i).2

theorem Readings.upper (h : Readings G (weight c) x y d U N a X)
    (hr : Room (Fintype.card V) N a U γ η) :
    potential N X ≤ potential N (gauges G c x y d U N a) := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (gauge_dominates hr.reach (hr.precision i).1 (h i).upper)
    (pow_nonneg (zero_le_one.trans hr.size) _)

theorem Room.ordinary_scale {n : ℕ} (h : Room n N a U γ η) (hm : 256*U ≤ N^10) :
    256*U*theta N a 0 ≤ theta N a 1 := by
  have hn := zero_lt_one.trans_le h.size
  have hs := mul_le_mul_of_nonneg_right hm (h.precision 0).1.le
  apply hs.trans_eq
  change N^10*(a/N^90) = a/N^80
  rw [show (90:ℕ) = 80+10 from rfl, pow_add]
  field_simp

end PathPrinting.Electrical.Ten
