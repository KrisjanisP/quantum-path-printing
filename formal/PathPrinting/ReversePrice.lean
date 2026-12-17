module

public import PathPrinting.ReversePath
public import PathPrinting.ReverseRate

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Segment
open Adversary Physical
variable {n K r : ℕ} {hk : K < n}

def quote (f : ℕ → ℕ → Cuts r → ℝ) (z : Orders hk × Cuts r) (i : Fin n × Fin n) :=
  let u := (z.1.val i.1).val
  let v := (z.1.val i.2).val
  f (min u v) (max u v) z.2

private theorem either_one {a b : Prop} [Decidable a] [Decidable b] (h : a ∨ b) :
    (1:ℝ) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by
  split_ifs <;> first | norm_num; done | tauto

private theorem new_price (hr : 4*r ≤ K) (x : Orders hk) (d : Cuts r) (i : Fin n × Fin n)
    (hx : ¬ (chain K x.val).Adj i.1 i.2) (hy : (chain K (turn hr x d).val).Adj i.1 i.2) :
    1 ≤ quote heavy (x,d) i ∧ 1 ≤ quote light (turn hr x d,d) i := by
  rw [chain_adj,turn_val,turn_val,rev_limit hr,rev_limit hr] at hy
  have ho := new_edge d _ _ hy.2.2 (fun h => hx (chain_adj.mpr ⟨hy.1,hy.2.1,h⟩))
  have he := new_old d _ _ ho
  exact ⟨either_one ho,either_one he⟩

private theorem oracle_eq {x y : Orders hk} {i : Fin n × Fin n}
    (h : (chain K x.val).Adj i.1 i.2 ↔ (chain K y.val).Adj i.1 i.2) : oracle x i = oracle y i := by
  funext j
  have : j = 0 := Subsingleton.elim _ _
  rw [this,Bool.eq_iff_iff]
  exact (matrixRaw_eq _ i.1 i.2).trans (h.trans (matrixRaw_eq _ i.1 i.2).symm)

/-- In the nonedge input the query determines both cuts up to two
choices. The same address in the edge input determines at least one cut. -/
theorem changed (hr : 4*r ≤ K) (x : Orders hk) (d : Cuts r) (i : Fin n × Fin n)
    (h : oracle x i ≠ oracle (turn hr x d) i) :
    (1 ≤ quote heavy (x,d) i ∧ 1 ≤ quote light (turn hr x d,d) i) ∨
    (1 ≤ quote heavy (turn hr x d,d) i ∧ 1 ≤ quote light (x,d) i) := by
  by_cases hx : (chain K x.val).Adj i.1 i.2
  · right
    have hy : ¬ (chain K (turn hr x d).val).Adj i.1 i.2 :=
      fun hy => h (oracle_eq (iff_of_true hx hy))
    simpa only [turn_twice] using
      new_price hr (turn hr x d) d i hy (by rw [turn_twice]; exact hx)
  · left
    apply new_price hr x d i hx
    by_contra hy
    exact h (oracle_eq (iff_of_false hx hy))

theorem classical_charge (hr : 4*r ≤ K) (z : Orders hk × Cuts r) (i : Fin n × Fin n)
    (h : oracle z.1 i ≠ oracle (flip hk hr z).1 i) :
    1 ≤ quote heavy z i + quote heavy (flip hk hr z) i := by
  rcases changed hr z.1 z.2 i h with h | h
  · exact h.1.trans (le_add_of_nonneg_right (heavy_nonneg _ _ _))
  · exact h.1.trans (le_add_of_nonneg_left (heavy_nonneg _ _ _))

private theorem price_product (z w : Orders hk × Cuts r) (i : Fin n × Fin n)
    (h : 1 ≤ quote heavy z i ∧ 1 ≤ quote light w i) :
    (r:ℝ) ≤ quote tariff z i * quote tariff w i := by
  have hl : (r:ℝ) ≤ quote tariff z i :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg _) h.1) (light_nonneg _ _ _)
  have hr : 1 ≤ quote tariff w i :=
    le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (heavy_nonneg _ _ _)) h.2
  exact hl.trans (le_mul_of_one_le_right (tariff_nonneg _ _ _) hr)

set_option maxHeartbeats 600000 in
theorem quantum_charge (hk : K < n) (hr : 4*r ≤ K) :
    Tariff (oracle (hk := hk)) (flip hk hr) (quote tariff) (4*r) r := by
  refine ⟨?_,?_,?_⟩
  · intro z i
    unfold quote
    exact tariff_nonneg _ _ _
  · intro x i
    unfold quote
    dsimp only
    exact tariff_sum _ _ _
  intro z i h
  rcases changed hr z.1 z.2 i h with h | h
  · exact price_product z (flip hk hr z) i h
  · rw [mul_comm]
    exact price_product (flip hk hr z) z i h

end PathPrinting.Hidden.Segment
