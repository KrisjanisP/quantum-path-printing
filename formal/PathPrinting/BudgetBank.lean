module

public import PathPrinting.BudgetPlan
public import PathPrinting.BudgetMeter
public import PathPrinting.BudgetFamily

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Balls SimpleGraph Paid Slots

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s x y : V}
  {c : V → ℕ} {L d n : ℕ} {U N a M ε : ℝ} {P : Fin 10 → Settings}

def bank (P : Fin 10 → Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (L : ℕ) :=
  collect 10 fun i => measureClock (P i) G c x y L

def overhead (P : Fin 10 → Settings) := ∑ i, rate (P i)

theorem rate_nonneg (P : Settings) : 0 ≤ rate P := by unfold rate; positivity
theorem overhead_nonneg (P : Fin 10 → Settings) : 0 ≤ overhead P :=
  Finset.sum_nonneg fun i _ => rate_nonneg (P i)

theorem Readings.cost {X : Fin 10 → ℝ} (h : Readings G (weight c) x y d U N a X)
    (hn : 1 ≤ N) (P : Fin 10 → Settings) :
    (∑ i, rate (P i)*X i) ≤ overhead P * potential N X := by
  rw [overhead,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hf (j : Fin 10) : 1 ≤ factor N j := one_le_pow₀ hn
  have hx : X i ≤ factor N i * X i := le_mul_of_one_le_left (h i).positive.le (hf i)
  exact mul_le_mul_of_nonneg_left (hx.trans (Finset.single_le_sum
    (fun j _ => mul_nonneg (zero_le_one.trans (hf j)) (h j).positive.le) hi))
    (rate_nonneg _)

theorem Plan.bank_ok (h : Plan P n N a U M ε) (hc : Capacity G c)
    (hx : G.Reachable s x) (hy : G.Reachable s y)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M) (hd : 0 < d) (hn : d ≤ n)
    (hl : d ≤ L) (hu : (L:ℝ) ≤ U*d) :
    Ensures (bank P G c x y L) (fun X t => Readings G (weight c) x y d U N a X ∧
      t ≤ overhead P * potential N X) ε := by
  have hw : 0 ≤ OnePin.mass (cut G s (weight c)) :=
    Finset.sum_nonneg fun v _ => cut_nonneg G s _ (weight_nonneg _) v
  have he := h.confidence
  have hrow := collect_ensures (fun i => measureClock (P i) G c x y L)
    (fun i => Meter G (weight c) x y d U (theta N a i)) (fun i X => rate (P i)*X)
    (by positivity : 0 ≤ ε/10) (by
      intro i
      rw [← h.tolerance i]
      exact (measureClock_ok (h.precise i) hc hx hy hd hl hu (h.cap hw hm hn hu i)).weaken
        (fun _ _ h' => h') (h.risk i))
  apply hrow.weaken _ (by norm_num; linarith)
  rintro X t ⟨hX,ht⟩
  exact ⟨hX,ht.trans (Readings.cost hX h.size P)⟩

end PathPrinting.Electrical.Ten
