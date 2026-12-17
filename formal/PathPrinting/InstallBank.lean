module

public import PathPrinting.InstallProbe

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Balls Schedule

variable {R : Rules} {g n L : ℕ} {M : ℝ}

theorem target_pos (N : ℝ) (k : ℕ) : 0 < target N k := by
  unfold target
  positivity

theorem Window.bank (h : Window R g n L) (hr : R.Fit) (hm : M ≤ 2*(n:ℝ)^2) :
    Plan (sensor g n L) n L (1/256) R.reach M (target L (Prefix.levels R n)/3) := by
  have hl : (1:ℝ) ≤ L := by linarith [h.large]
  refine ⟨div_pos (target_pos ..) (by norm_num),by linarith [hr.reach],hl,
    fun i => (h.precise hr hm i).1,fun i => rfl,fun i => (h.precise hr hm i).2.1,?_⟩
  intro i
  let P := sensor g n L i
  have hp : 0 < P.η := (h.precise hr hm i).1.risk
  have hb : 0 ≤ P.batchRisk := by unfold Settings.batchRisk; positivity
  have hc : P.batchRisk ≤ ((P.levels:ℝ)+2)*P.batchRisk :=
    le_mul_of_one_le_left hb (by have := Nat.cast_nonneg (α := ℝ) P.levels; linarith)
  have hq : 0 ≤ (L:ℝ)^6*((mainK n g:ℝ)+5)*P.η := by positivity
  exact (hc.trans ((le_add_of_nonneg_right hq).trans (h.probes i))).trans_eq (by ring)

theorem Window.overhead_bound (h : Window R g n L) (hr : R.Fit) :
    overhead (sensor g n L) ≤ (L:ℝ)^251 := by
  have hs : ∀ i, rate (sensor g n L i) ≤ (L:ℝ)^250 :=
    fun i => (h.precise hr le_rfl i).2.2
  unfold overhead
  apply (Finset.sum_le_sum (fun i _ => hs i)).trans
  rw [show (L:ℝ)^251 = L*(L:ℝ)^250 from pow_succ' _ 250]
  simpa using mul_le_mul_of_nonneg_right
    (by linarith [h.large] : (10:ℝ) ≤ L) (by positivity : 0 ≤ (L:ℝ)^250)

end PathPrinting.Electrical.Ten
