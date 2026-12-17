module

public import PathPrinting.PathEnergy
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace PathPrinting.Calibration

open scoped BigOperators
open PathPrinting.OnePin PathPrinting.PathEnergy

variable {V : Type*} [Fintype V]

def clip (a : ℝ) : ℝ := min 1 (max 0 a)

lemma clip_zero : clip 0 = 0 := by norm_num [clip]
lemma clip_one : clip 1 = 1 := by norm_num [clip]
lemma clip_mem (a : ℝ) : clip a ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _

lemma clip_sq_sub (a b : ℝ) : (clip a - clip b)^2 ≤ (a-b)^2 := by
  apply sq_le_sq.mpr
  apply abs_le.mpr; constructor <;> unfold clip <;> rw [min_def, min_def, max_def, max_def] <;>
    split_ifs <;> linarith [le_abs_self (a-b), neg_le_abs (a-b)]

lemma reading_clip (G : SimpleGraph V) (c : V → ℝ) (H τ : ℝ)
    (x : V) (f : V → ℝ) (hH : 0 ≤ H) (hτ : 0 ≤ τ)
    (hc : ∀ v, 0 ≤ c v) :
    reading H τ c (energy G) x (fun v => clip (f v)) ≤ reading H τ c (energy G) x f := by
  classical
  have he : energy G (fun v => clip (f v)) ≤ energy G f := by
    unfold energy
    apply Finset.sum_le_sum
    intro e _
    induction e using Sym2.ind with | _ a b =>
      simpa using clip_sq_sub (f a) (f b)
  have hn : normSq c (fun v => clip (f v)) ≤ normSq c f := by
    unfold normSq
    apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (hc v)
    simpa [clip_zero] using clip_sq_sub (f v) 0
  have hx : (1 - clip (f x))^2 ≤ (1-f x)^2 := by
    simpa [clip_one] using clip_sq_sub 1 (f x)
  unfold reading
  have ht := mul_le_mul_of_nonneg_left hn hτ
  nlinarith [mul_nonneg (by linarith : 0 ≤ H / 2) (sub_nonneg.mpr (add_le_add he ht))]

lemma continuous_reading (G : SimpleGraph V) (c : V → ℝ) (H τ : ℝ) (x : V) :
    Continuous (reading H τ c (energy G) x) := by
  classical
  have he : Continuous (energy G) := by
    unfold energy
    apply continuous_finsetSum
    intro e _
    induction e using Sym2.ind with | _ a b =>
      simp only [dropSq_mk]
      fun_prop
  have hn : Continuous (normSq c) := by
    unfold normSq
    apply continuous_finsetSum
    intro v _
    exact continuous_const.mul ((continuous_apply v).pow 2)
  unfold reading
  fun_prop

/-- The actual graph objective attains its minimum among functions zero on T. -/
theorem exists_minimizer (G : SimpleGraph V) (c : V → ℝ) (H J : ℝ)
    (x : V) (T : Set V) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) :
    ∃ f, Minimizer H (clockTau J) c (energy G) x T f := by
  classical
  let bounds : V → Set ℝ := fun v => Set.Icc 0 (if v ∈ T then 0 else 1)
  let K := Set.univ.pi bounds
  have hk : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hne : K.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    intro v _
    dsimp [bounds]
    split_ifs <;> norm_num
  obtain ⟨f, hf, hmin⟩ := hk.exists_isMinOn hne (continuous_reading G c H (clockTau J) x).continuousOn
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    have hv' := hf v (Set.mem_univ v)
    simp [bounds, hv] at hv'
    exact hv'
  · intro g hg
    let g' := fun v => clip (g v)
    have hg' : g' ∈ K := by
      intro v _
      by_cases hv : v ∈ T
      · simp [bounds, hv, g', hg v hv, clip_zero]
      · simpa [bounds, hv, g'] using clip_mem (g v)
    have hcomp := hmin hg'
    have ht : 0 ≤ clockTau J := le_trans (by positivity) (clock_tau_bounds hJ).1
    exact hcomp.trans (reading_clip G c H (clockTau J) x g (by linarith) ht hc)

/-- The doubling schedule starts at two. -/
def clock (i : ℕ) : ℝ := (2 : ℝ)^(i+1)

lemma clock_ge_two (i : ℕ) : 2 ≤ clock i := by
  have hp : (1 : ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  simp only [clock, pow_succ]
  nlinarith

lemma clock_succ_half (i : ℕ) : clock (i+1) / 2 = clock i := by
  simp only [clock, pow_succ]
  ring

/-- Any accurately estimated sequence of empty-target minima eventually stops. -/
theorem exists_accepting (G : SimpleGraph V) (c : V → ℝ) (H : ℝ) (x : V)
    (fs : ℕ → V → ℝ) (est : ℕ → ℝ) (hH : 1 ≤ H) (hc : ∀ v, 0 ≤ c v)
    (hmin : ∀ i, Minimizer H (clockTau (clock i)) c (energy G) x ∅ (fs i))
    (hacc : ∀ i, |est i - reading H (clockTau (clock i)) c (energy G) x (fs i)| ≤ 1/512) :
    ∃ i, est i ≤ 1/128 := by
  have hm : 0 ≤ mass c := Finset.sum_nonneg (fun v _ => hc v)
  have hmass : 0 ≤ H * mass c := mul_nonneg (by linarith) hm
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (512 * H * mass c) (show (1:ℝ) < 2 by norm_num)
  refine ⟨i, ?_⟩
  have hp : (1:ℝ) ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hj : 2 ≤ clock i := clock_ge_two i
  have hj2 : 0 < (clock i)^2 := by positivity
  have hbig : 512 * H * mass c < (clock i)^2 := by
    have hclock : clock i = (2:ℝ)^i * 2 := by simp [clock, pow_succ]
    rw [hclock]
    nlinarith [sq_nonneg ((2:ℝ)^i - 1)]
  have hb : H * mass c / (clock i)^2 ≤ 1/512 := by
    apply (div_le_iff₀ hj2).2
    linarith
  have hu := indicator_upper c (energy G) x (fs i) hj (by linarith) hc (energy_one G) (hmin i)
  have ha := (abs_le.mp (hacc i)).2
  linarith

/-- The first accepting index exists and calibrates the graph component volume. -/
theorem first_accepting_calibration (G : SimpleGraph V) (c : V → ℝ) (H : ℝ) (x : V)
    (fs : ℕ → V → ℝ) (est : ℕ → ℝ) (hH : 1 ≤ H) (hc : ∀ v, 0 ≤ c v)
    (hm : 1 ≤ mass c) (hradius : RadiusBound G x H)
    (hmin : ∀ i, Minimizer H (clockTau (clock i)) c (energy G) x ∅ (fs i))
    (hacc : ∀ i, |est i - reading H (clockTau (clock i)) c (energy G) x (fs i)| ≤ 1/512) :
    ∃ i, est i ≤ 1/128 ∧ (∀ j < i, 1/128 < est j) ∧
      H * mass c ≤ (clock i)^2 ∧ (clock i)^2 ≤ 1024 * H * mass c ∧
      7/8 ≤ fs i x ∧ ∀ y, 1/2 ≤ fs i y := by
  classical
  have hex := exists_accepting G c H x fs est hH hc hmin hacc
  let i := Nat.find hex
  have hi : est i ≤ 1/128 := Nat.find_spec hex
  have hearlier : ∀ j < i, 1/128 < est j := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min hex hj)
  have hprev : clock i = 2 ∨ ∃ g e, 2 ≤ clock i/2 ∧
      Minimizer H (clockTau (clock i/2)) c (energy G) x ∅ g ∧
      |e - reading H (clockTau (clock i/2)) c (energy G) x g| ≤ 1/512 ∧
      1/128 < e := by
    cases hi0 : i with
    | zero => left; norm_num [clock]
    | succ k =>
      right
      rw [clock_succ_half]
      exact ⟨fs k, est k, clock_ge_two k, hmin k, hacc k, hearlier k (by simp [hi0])⟩
  exact ⟨i, hi, hearlier,
    calibrated_volume_graph G c x (fs i) H (clock i) (est i) hH (clock_ge_two i)
      hc hm hradius (hmin i) (hacc i) hi hprev⟩

/-- In particular, exact readings and minimizers exist for the whole schedule. -/
theorem exists_first_accepting_exact (G : SimpleGraph V) (c : V → ℝ) (H : ℝ) (x : V)
    (hH : 1 ≤ H) (hc : ∀ v, 0 ≤ c v) (hm : 1 ≤ mass c)
    (hradius : RadiusBound G x H) :
    ∃ (fs : ℕ → V → ℝ) (i : ℕ),
      (∀ j, Minimizer H (clockTau (clock j)) c (energy G) x ∅ (fs j)) ∧
      reading H (clockTau (clock i)) c (energy G) x (fs i) ≤ 1/128 ∧
      (∀ j < i, 1/128 < reading H (clockTau (clock j)) c (energy G) x (fs j)) ∧
      H * mass c ≤ (clock i)^2 ∧ (clock i)^2 ≤ 1024 * H * mass c := by
  classical
  have hex : ∀ j, ∃ f, Minimizer H (clockTau (clock j)) c (energy G) x ∅ f :=
    fun j => exists_minimizer G c H (clock j) x ∅ hH (clock_ge_two j) hc
  choose fs hfs using hex
  let est := fun j => reading H (clockTau (clock j)) c (energy G) x (fs j)
  have hacc : ∀ j, |est j - reading H (clockTau (clock j)) c (energy G) x (fs j)| ≤ 1/512 := by
    intro j
    simp [est]
  obtain ⟨i, hi, hearlier, hlow, hupp, _⟩ :=
    first_accepting_calibration G c H x fs est hH hc hm hradius hfs hacc
  exact ⟨fs, i, hfs, hi, hearlier, hlow, hupp⟩

end PathPrinting.Calibration
