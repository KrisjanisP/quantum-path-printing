module

public import PathPrinting.InstallCalm
public import PathPrinting.InstallClock
public import PathPrinting.InstallShots
public import PathPrinting.InstallError

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Balls Schedule

/-- All eleven settings share bit counts, a clock ceiling, a shot
count and a reading error. The ordinary setting uses i = 1. -/
def sensor (g n L : ℕ) (i : Fin 10) : Settings :=
  let e := Real.exp (-((L:ℝ)^5))
  ⟨g,Nat.clog 2 (2*n),128*L,128*L,L^200,0,theta L (1/256) i,e,e⟩

variable {R : Rules} {g n L : ℕ} {M : ℝ}

theorem theta_floor {N : ℝ} (h : 1 ≤ N) (i : Fin 10) :
    1/(256*N^90) ≤ theta N (1/256) i := by
  have hn := zero_lt_one.trans_le h
  rw [show 1/(256*N^90) = 1/256/N^90 by ring,theta]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ h (Nat.sub_le ..))

namespace Window
variable (h : Window R g n L)
include h

theorem precise (hr : R.Fit) (hm : M ≤ 2*(n:ℝ)^2) (i : Fin 10) :
    Precision (sensor g n L i) ∧
    4*R.reach*(n*M)/(sensor g n L i).θ ≤
      (Calibration.clock (sensor g n L i).clocks)^2 ∧
    rate (sensor g n L i) ≤ (L:ℝ)^250 := by
  have hl : (1:ℝ) ≤ L := by linarith [h.large]
  have ht := theta_floor hl i
  have hL : 0 < L := by exact_mod_cast (zero_lt_one.trans_le hl)
  have hu : 1 ≤ R.reach := by linarith [hr.reach]
  obtain ⟨hb,hc⟩ := clock_size h.large h.size hu h.reach hm ht
  refine ⟨⟨lt_of_lt_of_le (by positivity) ht,?_,hb,pow_pos hL _,Real.exp_pos _,?_⟩,hc,
    rate_size h.large ht ?_ ?_⟩
  · unfold sensor theta
    exact (div_le_self (by norm_num : (0:ℝ) ≤ 1/256) (one_le_pow₀ hl)).trans (by norm_num)
  · simpa only [sensor,Nat.cast_pow] using shot_size h.large ht
  · simp [sensor]
  · simp [sensor]

theorem probes (i : Fin 10) :
    let P := sensor g n L i
    ((P.levels:ℝ)+2)*P.batchRisk + (L:ℝ)^6*((mainK n g:ℝ)+5)*P.η ≤
      target L (Prefix.levels R n)/30 := by
  have hl := h.large
  have h1 : (1:ℝ) ≤ L := by linarith
  have hl' : 0 < (L:ℝ) := by linarith
  let J := Nat.clog 2 (2*n)
  have hj : (J:ℝ)+2 ≤ 2*L := by unfold J; linarith [h.levels]
  have hk : (mainK n g:ℝ)+5 ≤ 3*L := by linarith [h.ceiling]
  have hcard : (Fintype.card (Index (128*L)):ℝ) ≤ 258*L := by
    simp [Index]
    linarith
  have hlow : (L:ℝ)^2 ≤ (L:ℝ)^7 := pow_le_pow_right₀ h1 (by decide)
  have hhigh : (1024:ℝ)*L^7 ≤ (L:ℝ)^10 := by
    apply le_trans (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (L:ℝ)^7))
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have hb : ((J:ℝ)+2)*Fintype.card (Index (128*L)) +
      (L:ℝ)^6*((mainK n g:ℝ)+5) ≤ (L:ℝ)^10 := by
    have h₁ := mul_le_mul hj hcard (by positivity) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (L:ℝ)^6)
    nlinarith
  apply le_trans _ (probe_error hl h.length h.ceiling)
  simp only [sensor,Settings.batchRisk,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

end Window
end PathPrinting.Electrical.Ten
