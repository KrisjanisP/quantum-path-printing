module

public import PathPrinting.BudgetWindow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Slots Schedule Balls Forest
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {c : V → ℕ} {L d : ℕ} {θ J U : ℝ} {P : Settings} {i : Fin (P.clocks+1)}
  {est : Index P.clocks → ℝ}

theorem clock_profile (hc : Capacity G c) (hL : 1 ≤ L) (hJ : 2 ≤ J) (ht : θ ≤ 1/100)
    (hplus : ‖(pair G c x y L).twoState L J 1‖^2 ≤ θ) :
    ∃ q : V → ℝ, (∀ v, q v ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v, ClockReuse.Ball G x v L → q v = 1) ∧
      PathEnergy.energy G q ≤ 16*θ/L ∧ OnePin.normSq (weight c) q ≤ 16*θ*J^2/L := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨f,_,hf⟩ := (pair G c x y L).twoState_plus_minimum (weight c) L J
    hl.le hJ (hc.valid le_rfl _ _ hL) (Search.net_ok G)
  obtain ⟨q,_,hq,hb,_,he,hm,_⟩ := ClockReuse.reuse G (weight c) x y L J θ f
    hl hJ (weight_nonneg c) ht (hf.symm.trans_le hplus)
  exact ⟨q,hq,hb,he,hm⟩

theorem clock_upper (hc : Capacity G c) (hL : 1 ≤ L) (hp : Precision P)
    (hfirst : first est (P.θ/2) = some i)
    (hacc : ∀ j, |est j - (pair G c x y L).probeQ P.clocks L j| ≤ P.θ/4)
    (f : V → ℝ) (hx : f x = 1) (hy : f y = 1)
    (he : PathEnergy.energy G f ≤ P.θ/(4*L)) :
    P.θ*(Calibration.clock i)^2 ≤ 16*L*OnePin.normSq (weight c) f := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hn : 1 ≤ OnePin.normSq (weight c) f := by
    have hs : weight c x * (f x)^2 ≤ OnePin.normSq (weight c) f :=
      Finset.single_le_sum (f := fun v => weight c v * (f v)^2)
        (fun v _ => mul_nonneg (weight_nonneg c v) (sq_nonneg _)) (Finset.mem_univ x)
    rw [hx,one_pow,mul_one] at hs
    exact (hc.one x).trans hs
  let M := 4*(L:ℝ)*OnePin.normSq (weight c) f/P.θ
  have hm : 1 ≤ M := by
    apply (le_div_iff₀ hp.pos).mpr
    nlinarith [hp.small,one_le_mul_of_one_le_of_one_le hl hn]
  have hstop (j : Fin (P.clocks+1)) (hj : M ≤ (Calibration.clock j)^2) :
      est (j,false) ≤ P.θ/2 := by
    have hmass := (div_le_iff₀ hp.pos).mp hj
    rw [mul_comm _ P.θ] at hmass
    have hs := (pair G c x y L).profile_quarter (weight c) f L
      (Calibration.clock j) P.θ (zero_lt_one.trans_le hl) (Calibration.clock_ge_two j)
      (weight_nonneg c) (hc.valid le_rfl _ _ hL) (Search.net_ok G) hx hy hp.pos he hmass
    have hu := (abs_le.mp (hacc (j,false))).2
    simp only [Layout.probeQ,probeSign,Bool.false_eq_true,ite_false] at hu
    linarith
  have hs := first_clock_le est (P.θ/2) i hfirst M hm hstop
  have hsq := pow_le_pow_left₀ (zero_le_two.trans (Calibration.clock_ge_two i)) hs 2
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hm)] at hsq
  calc
    _ ≤ P.θ*(2^2*M) := mul_le_mul_of_nonneg_left hsq hp.pos.le
    _ = _ := by unfold M; field_simp [hp.pos.ne']; ring

theorem measured_meter (hc : Capacity G c) (hd : 0 < d) (hl : d ≤ L) (hu : (L:ℝ) ≤ U*d)
    (hp : Precision P) (hfirst : first est (P.θ/2) = some i)
    (hacc : ∀ j, |est j - (pair G c x y L).probeQ P.clocks L j| ≤ P.θ/4)
    (hplus : ‖(pair G c x y L).twoState L (Calibration.clock i) 1‖^2 ≤ P.θ) :
    Meter G (weight c) x y d U P.θ (Real.sqrt P.θ * Calibration.clock i) := by
  have hL : 1 ≤ L := hd.trans_le hl
  have hj := Calibration.clock_ge_two i
  have ht := hp.pos
  have hl' : (d:ℝ) ≤ L := by exact_mod_cast hl
  obtain ⟨q,hq,hb,he,hm⟩ := clock_profile hc hL hj hp.small hplus
  refine ⟨mul_pos (Real.sqrt_pos.mpr ht) (by linarith),⟨q,hq,?_,?_,?_⟩,?_⟩
  · rintro v ⟨w,hw,hv⟩
    exact hb v ⟨w,hw,hv.trans hl'⟩
  · exact he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl')
  · rw [mul_pow,Real.sq_sqrt ht.le,← mul_assoc]
    exact hm.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl')
  · intro f hx hy hf
    have hh : PathEnergy.energy G f ≤ P.θ/(4*L) :=
      hf.trans (div_le_div_of_nonneg_left ht.le (by positivity)
        (mul_le_mul_of_nonneg_left hu (by norm_num)))
    rw [mul_pow,Real.sq_sqrt ht.le,mul_assoc (16:ℝ) U]
    exact (clock_upper hc hL hp hfirst hacc f hx hy hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) (OnePin.norm_nonneg _ _ (weight_nonneg _)))

end PathPrinting.Electrical
