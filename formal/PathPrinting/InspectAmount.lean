module

public import PathPrinting.InspectFee

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph

variable {V : Type} [DecidableEq V] {T : SimpleGraph V} {a b : V}
    {p : T.Walk a b} {g : Gauge V} {i j : ℕ} {A : ℝ}

theorem charge_eq (hp : p.IsPath) :
    charge g.key g.cut (fun _ _ => A) i p =
      (1 + (high g.key (g.cut (i+1)) p : ℝ))*A := by
  have hsum (es : List (Sym2 V)) :
      (es.map (fun e => if g.cut (i+1) ≤ g.key e then A else 0)).sum =
        ((es.filter (fun e => g.cut (i+1) ≤ g.key e)).length : ℝ)*A := by
    induction es with
    | nil => simp
    | cons e es ih =>
      by_cases h : g.cut (i+1) ≤ g.key e <;>
        simp [h, ih, Nat.cast_succ, add_mul, add_comm]
  have hhigh : high g.key (g.cut (i+1)) p =
      (p.edges.filter (fun e => g.cut (i+1) ≤ g.key e)).length := by
    rw [high, List.filter_toFinset, List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _)]
  rw [hhigh, add_mul, one_mul, charge]
  congr 1
  simpa only [Walk.edges_eq_map_darts, List.map_map, Function.comp_def] using hsum p.edges

theorem Gauge.due_const (hp : p.IsPath) :
    g.due (fun _ _ => A) j p =
      (∑ i ∈ Finset.range j, (1 + (high g.key (g.cut (i+1)) p : ℝ))) *
        ((g.budget : ℝ)*(g.budget*A+A)) := by
  rw [Gauge.due, toll, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => charge_eq hp

theorem Gauge.due_le (hp : p.IsPath) (hA : 0 ≤ A) :
    g.due (fun _ _ => A) j p ≤
      (j : ℝ)*(1 + (p.length : ℝ))*((g.budget : ℝ)*(g.budget*A+A)) := by
  have hhigh (k : ℕ) : high g.key k p ≤ p.length := by
    rw [high, ← Walk.length_edges p]
    exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le p.edges)
  rw [Gauge.due_const hp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (∑ i ∈ Finset.range j, (1 + (high g.key (g.cut (i+1)) p : ℝ))) ≤
        ∑ _i ∈ Finset.range j, (1 + (p.length : ℝ)) := by
      refine Finset.sum_le_sum fun i _ => add_le_add_right ?_ 1
      exact_mod_cast hhigh (g.cut (i+1))
    _ = _ := by simp [nsmul_eq_mul, mul_add]

end PathPrinting.Blocks.Inspection
