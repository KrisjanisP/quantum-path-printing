module

public import PathPrinting.InstallBank
public import PathPrinting.InstallTail
public import PathPrinting.LinearTail

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

def kit (R : Rules) (g n L draw run : ℕ) : Kit :=
  ⟨sensor g n L 1,⟨mainK n g,R.batches*L,L^6,n,L^6,draw,run⟩,
    localTrial R.confidence L (mainK n g),1/(L:ℝ)^10⟩

variable {R : Rules} {g n L : ℕ} {M : ℝ}

theorem Window.fits (h : Window R g n L) (hr : R.Fixed) (hg : R.γ = (1/2:ℝ)^g)
    (hu : (R.confidence:ℝ)+810 ≤ L) (hb : R.batches = slope R R.confidence) (hs : R.batches ≤ L)
    (hm : M ≤ 2*(n:ℝ)^2) (draw run : ℕ) :
    (kit R g n L draw run).Fits R M (localTarget R.confidence L/3/2/2) := by
  have hl : (16:ℝ) ≤ L := by linarith [h.large]
  have h1 : (1:ℝ) ≤ L := by linarith
  have hL : 0 < L := by exact_mod_cast (zero_lt_one.trans_le h1)
  have hf := hr.fit
  have hv := target_local hu (Prefix.levels R n)
  have hp : 0 < localTrial R.confidence L (mainK n g) := by
    unfold localTrial localTarget
    positivity
  obtain ⟨hP,hc,_⟩ := h.precise hf hm 1
  obtain ⟨ha,hd,_⟩ := ordinary_precision hl hf.gamma h.scale
  have hlinear := linear_slack (u := R.confidence) hf.quota_pos h.large h.count (hb ▸ hs)
  rw [← hb] at hlinear
  obtain ⟨hq,hlog,hcount⟩ := hlinear
  have hcount' : (↑(R.batches*L):ℝ) ≤ (L:ℝ)^6 := by exact_mod_cast hcount
  have hrep := (count_slack hl (mul_pos (by norm_num) hf.rate_pos) h.repeats h.tests).2.1
  have ht := trial_log h1 h.length h.ceiling
  refine ⟨hr,hg,Nat.le_pow_clog (by decide : 1 < 2) _,rfl,hP,h.calm,ha,hd,
    small_error h.large,hf.tail_size h.large h.tail,hc,hp,?_,?_,pow_pos hL _,?_,?_,?_⟩
  · exact hq
  · exact (local_log h.large h.ceiling R.confidence).trans hlog
  · have hp' : 0 < trial L (Prefix.levels R n) (mainK n g) := by
      unfold trial
      exact div_pos (target_pos ..) (by positivity)
    have htrial : trial L (Prefix.levels R n) (mainK n g) ≤
        localTrial R.confidence L (mainK n g) := by
      unfold trial localTrial
      exact div_le_div_of_nonneg_right hv (by positivity)
    have hh := Real.log_le_log (div_pos (by norm_num : (0:ℝ) < 2) hp)
      ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp' htrial).trans
        (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hp'.le))
    rw [show 4*R.rate/16 = R.rate/4 by ring] at hrep
    simpa only [kit,Nat.cast_pow] using hh.trans (ht.trans hrep)
  · simp only [kit,localTrial]
    apply le_trans (b := ((mainK n g:ℝ)+2+2*(L:ℝ)^6)*
      (localTarget R.confidence L / (24*((mainK n g:ℝ)+2+2*(L:ℝ)^6))))
    · gcongr
      exact hp.le
    · exact le_of_eq (by field_simp; ring)
  · simp only [kit]
    have hlocal : 0 < localTarget R.confidence L := Real.exp_pos _
    apply le_trans _ ((h.probes 1).trans (by linarith only [hv,hlocal]))
    have hη := hP.risk.le
    gcongr

end PathPrinting.Electrical.Ten
