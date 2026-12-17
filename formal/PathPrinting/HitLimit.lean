module

public import PathPrinting.TossRun
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

@[expose] public section
namespace PathPrinting.Hidden
open Filter Topology

/-- On a finite outcome space, a single subsequence gives convergence of
the acceptance probabilities of every Boolean test. -/
theorem pmf_subsequence {Y : Type} [Fintype Y] (p : ℕ → PMF Y) :
    ∃ (q : PMF Y) (k : ℕ → ℕ), StrictMono k ∧
      ∀ (test : Y → Bool), Tendsto (fun j => (((p (k j)).map test) true).toReal)
        atTop (𝓝 ((q.map test) true).toReal) := by
  let x (n : ℕ) (y : Y) : ℝ := (p n y).toReal
  have hx (n : ℕ) : x n ∈ Set.Icc (0 : Y → ℝ) 1 := by
    refine ⟨fun y => ENNReal.toReal_nonneg, fun y => ?_⟩
    change (p n y).toReal ≤ (1 : ℝ)
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top ((p n).coe_le_one y)
  obtain ⟨a, ha, k, hk, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  have ha0 (y : Y) : 0 ≤ a y := ha.1 y
  have hcoord (y : Y) :
      Tendsto (fun j => (p (k j) y).toReal) atTop (𝓝 (a y)) :=
    tendsto_pi_nhds.mp hlim y
  have htotal (r : PMF Y) : ∑ y, (r y).toReal = 1 := by
    have hr := r.tsum_coe
    rw [tsum_fintype] at hr
    rw [← ENNReal.toReal_sum (fun y _ => r.apply_ne_top y), hr, ENNReal.toReal_one]
  have hconst : Tendsto (fun j => ∑ y, (p (k j) y).toReal) atTop (𝓝 (1 : ℝ)) := by
    simp only [htotal]
    exact tendsto_const_nhds
  have hsum : ∑ y, a y = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun y _ => hcoord y) hconst
  let q := PMF.ofFintype (fun y => ENNReal.ofReal (a y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => ha0 y), hsum, ENNReal.ofReal_one])
  have hq (y : Y) : (q y).toReal = a y := by
    simp only [q, PMF.ofFintype_apply, ENNReal.toReal_ofReal (ha0 y)]
  refine ⟨q, k, hk, fun test => ?_⟩
  have hmap (r : PMF Y) : ((r.map test) true).toReal =
      ∑ y ∈ Finset.univ.filter (fun y => true = test y), (r y).toReal := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : true = test y <;> simp [h]
    · intro y _
      split
      · exact r.apply_ne_top y
      · exact ENNReal.zero_ne_top
  simp only [hmap, hq]
  exact tendsto_finsetSum _ fun y _ => hcoord y

end PathPrinting.Hidden
