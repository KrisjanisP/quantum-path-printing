module

public import PathPrinting.Component
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

noncomputable section

namespace PathPrinting.Slots

open scoped BigOperators

variable {V D : Type} [Fintype V] [Fintype D]

def cut (G : SimpleGraph V) (x : V) (f : V → ℝ) : V → ℝ := by
  classical
  exact fun v => if G.Reachable x v then f v else 0

def fill (G : SimpleGraph V) (x : V) (f : V → ℝ) : V → ℝ := by
  classical
  exact fun v => if G.Reachable x v then f v else f x

def localEnergy (G : SimpleGraph V) (x : V) (f : V → ℝ) : ℝ :=
  PathEnergy.energy G (cut G x f)

def LocalRadius (G : SimpleGraph V) (x : V) (H : ℝ) : Prop :=
  ∀ y, G.Reachable x y → ∃ p : G.Walk x y, p.IsPath ∧ (p.length : ℝ) ≤ H

omit [Fintype V] in
lemma reach_adj (G : SimpleGraph V) (x a b : V) (h : G.Adj a b) :
    G.Reachable x a ↔ G.Reachable x b :=
  ⟨fun ha => ha.trans h.reachable, fun hb => hb.trans h.symm.reachable⟩

lemma cut_energy_le (G : SimpleGraph V) (x : V) (f : V → ℝ) :
    localEnergy G x f ≤ PathEnergy.energy G f := by
  classical
  unfold localEnergy PathEnergy.energy
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := by simpa using (SimpleGraph.mem_edgeFinset.mp he)
    have hr := reach_adj G x a b hadj
    by_cases ha : G.Reachable x a
    · have hb := hr.mp ha
      simp [cut, ha, hb]
    · have hb : ¬ G.Reachable x b := fun h => ha (hr.mpr h)
      simpa [cut, ha, hb] using (sq_nonneg (f a - f b))

lemma localEnergy_one (G : SimpleGraph V) (x : V) : localEnergy G x (fun _ => 1) = 0 := by
  classical
  unfold localEnergy PathEnergy.energy
  apply Finset.sum_eq_zero
  intro e he
  induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := by simpa using (SimpleGraph.mem_edgeFinset.mp he)
    have hr := reach_adj G x a b hadj
    by_cases ha : G.Reachable x a
    · have hb := hr.mp ha
      simp [cut, ha, hb]
    · have hb : ¬ G.Reachable x b := fun h => ha (hr.mpr h)
      simp [cut, ha, hb]

lemma cut_norm (G : SimpleGraph V) (x : V) (c f : V → ℝ) :
    OnePin.normSq c (cut G x f) = OnePin.normSq (cut G x c) f := by
  classical
  unfold OnePin.normSq
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : G.Reachable x v <;> simp [cut, hv]

lemma cut_norm_le (G : SimpleGraph V) (x : V) (c f : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    OnePin.normSq (cut G x c) f ≤ OnePin.normSq c f := by
  classical
  unfold OnePin.normSq
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : G.Reachable x v
  · simp [cut, hv]
  · simp only [cut, ite_eq_right hv, zero_mul]
    exact mul_nonneg (hc v) (sq_nonneg _)

omit [Fintype V] in
lemma cut_nonneg (G : SimpleGraph V) (x : V) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    ∀ v, 0 ≤ cut G x c v := by
  classical
  intro v
  by_cases hv : G.Reachable x v <;> simp [cut, hv, hc]

omit [Fintype V] in
lemma cut_fill (G : SimpleGraph V) (x : V) (f : V → ℝ) :
    cut G x (fill G x f) = cut G x f := by
  classical
  funext v
  by_cases hv : G.Reachable x v <;> simp [cut, fill, hv]

lemma norm_fill (G : SimpleGraph V) (x : V) (c f : V → ℝ) :
    OnePin.normSq (cut G x c) (fill G x f) = OnePin.normSq (cut G x c) f := by
  classical
  unfold OnePin.normSq
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : G.Reachable x v <;> simp [cut, fill, hv]

lemma local_path (G : SimpleGraph V) (x : V) (H : ℝ) (f : V → ℝ)
    (hr : LocalRadius G x H) (hH : 0 ≤ H) :
    ∀ y, (fill G x f x - fill G x f y)^2 ≤ H * localEnergy G x (fill G x f) := by
  classical
  intro y
  rw [localEnergy, cut_fill]
  by_cases hy : G.Reachable x y
  · obtain ⟨p, hp, hl⟩ := hr y hy
    have hb := PathEnergy.walk_bound G (cut G x f) p hp
    have hn := PathEnergy.energy_nonneg G (cut G x f)
    have hs := mul_le_mul_of_nonneg_right hl hn
    simpa [cut, fill, hy, SimpleGraph.Reachable.rfl] using le_trans hb hs
  · simp [fill, hy, SimpleGraph.Reachable.rfl, mul_nonneg hH (PathEnergy.energy_nonneg G (cut G x f))]

def localTargets (G : SimpleGraph V) (x : V) (T : Set V) : Set V :=
  {v | v ∈ T ∧ G.Reachable x v}

omit [Fintype V] in
lemma cut_idem (G : SimpleGraph V) (x : V) (f : V → ℝ) :
    cut G x (cut G x f) = cut G x f := by
  classical
  funext v
  by_cases hv : G.Reachable x v <;> simp [cut, hv]

lemma local_reading_cut (G : SimpleGraph V) (x : V) (c f : V → ℝ) (H τ : ℝ) :
    OnePin.reading H τ (cut G x c) (localEnergy G x) x f =
      OnePin.reading H τ c (PathEnergy.energy G) x (cut G x f) := by
  classical
  simp [OnePin.reading, localEnergy, cut_norm, cut, SimpleGraph.Reachable.rfl]

lemma local_reading_fill (G : SimpleGraph V) (x : V) (c f : V → ℝ) (H τ : ℝ) :
    OnePin.reading H τ (cut G x c) (localEnergy G x) x (fill G x f) =
      OnePin.reading H τ (cut G x c) (localEnergy G x) x f := by
  classical
  simp [OnePin.reading, localEnergy, cut_fill, norm_fill, fill, SimpleGraph.Reachable.rfl]

lemma local_reading_le (G : SimpleGraph V) (x : V) (c f : V → ℝ) (H τ : ℝ)
    (hH : 0 ≤ H) (hτ : 0 ≤ τ) (hc : ∀ v, 0 ≤ c v) :
    OnePin.reading H τ (cut G x c) (localEnergy G x) x f ≤
      OnePin.reading H τ c (PathEnergy.energy G) x f := by
  classical
  have he := cut_energy_le G x f
  have hn := cut_norm_le G x c f hc
  have ht := mul_le_mul_of_nonneg_left hn hτ
  have hm := mul_le_mul_of_nonneg_left (add_le_add he ht) (show 0 ≤ H/2 by positivity)
  simpa [OnePin.reading, localEnergy] using add_le_add_left hm ((1-f x)^2)

/-- Restriction to the pin component preserves the actual minimum and reading. -/
theorem local_minimum (G : SimpleGraph V) (x : V) (c f : V → ℝ) (H τ : ℝ) (T : Set V)
    (hH : 0 ≤ H) (hτ : 0 ≤ τ) (hc : ∀ v, 0 ≤ c v)
    (hmin : OnePin.Minimizer H τ c (PathEnergy.energy G) x T f) :
    OnePin.Minimizer H τ (cut G x c) (localEnergy G x) x (localTargets G x T) (fill G x f) ∧
      OnePin.reading H τ (cut G x c) (localEnergy G x) x (fill G x f) =
      OnePin.reading H τ c (PathEnergy.energy G) x f := by
  classical
  have hcfeas : ∀ v ∈ T, cut G x f v = 0 := by
    intro v hv
    by_cases hr : G.Reachable x v <;> simp [cut, hr, hmin.1 v hv]
  have heq : OnePin.reading H τ (cut G x c) (localEnergy G x) x (fill G x f) =
      OnePin.reading H τ c (PathEnergy.energy G) x f := by
    apply le_antisymm
    · rw [local_reading_fill]
      exact local_reading_le G x c f H τ hH hτ hc
    · rw [local_reading_fill, local_reading_cut]
      exact hmin.2 (cut G x f) hcfeas
  refine ⟨⟨?_, ?_⟩, heq⟩
  · intro v hv
    exact by simp [localTargets] at hv; simp [fill, hv.2, hmin.1 v hv.1]
  · intro g hg
    rw [heq, local_reading_cut]
    apply hmin.2
    intro v hv
    by_cases hr : G.Reachable x v
    · have hgv := hg v ⟨hv, hr⟩
      simp [cut, hr, hgv]
    · simp [cut, hr]

open scoped PathPrinting.GraphFlow

/-- A volume bound and a local radius suffice to classify targets at clock 4J. -/
theorem Layout.local_target {K : SimpleGraph V} (L : Layout V Unit K.edgeSet D) (c : V → ℝ)
    (H J : ℝ) (T : Set V) (e : ℝ) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hv : L.Valid c H) (hor : GraphFlow.IsOrientation K L.G)
    (hr : LocalRadius K (L.pin ()) H)
    (hvol : H * OnePin.mass (cut K (L.pin ()) c) ≤ J^2)
    (ha : |e - L.oneReading H (4*J) T| ≤ 1/512) :
    e ≤ 1/8 ↔ ¬ ∃ y ∈ T, K.Reachable (L.pin ()) y := by
  classical
  let x := L.pin ()
  let c' := cut K x c
  let E' := localEnergy K x
  have hc' : ∀ v, 0 ≤ c' v := cut_nonneg K x c hc
  have hj4 : 2 ≤ 4 * J := by linarith
  have ht : 0 ≤ OnePin.clockTau (4 * J) :=
    le_trans (by positivity) (OnePin.clock_tau_bounds hj4).1
  obtain ⟨f, hf, hfread⟩ := L.oneReading_minimum c H (4*J) T
    (by linarith) hj4 hv hor
  have hlocal := local_minimum K x c f H (OnePin.clockTau (4*J)) T
    (by linarith) ht hc hf
  have he' : |e - OnePin.reading H (OnePin.clockTau (4*J)) c' E' x
      (fill K x f)| ≤ 1/512 := by
    rw [hlocal.2, ← hfread]
    exact ha
  constructor
  · intro hest ⟨y, hyT, hyr⟩
    have hgap := OnePin.present_minimum_gap c' E' x y (localTargets K x T) (fill K x f)
      hH hJ hc' ⟨hyT, hyr⟩ (local_path K x H f hr (by linarith) y) hlocal.1
    have hb := (abs_le.mp he').1
    linarith
  · intro hnone
    have hT : localTargets K x T = ∅ := by
      ext y
      simp only [localTargets, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      exact hnone ⟨y, hy.1, hy.2⟩
    have hf' := hlocal.1
    rw [hT] at hf'
    have hu := OnePin.absent_gap c' E' x (fill K x f) hH hJ hc'
      (localEnergy_one K x) hvol hf'
    have hb := (abs_le.mp he').2
    linarith

/-- Calibration is local to the pin component, even in a disconnected ambient graph. -/
theorem Layout.local_calibration {G : SimpleGraph V} (L : Layout V Unit G.edgeSet D)
    (c : V → ℝ) (H : ℝ) (est : ℕ → ℝ) (hH : 1 ≤ H)
    (hc : ∀ v, 0 ≤ c v) (hm : 1 ≤ OnePin.mass (cut G (L.pin ()) c))
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation G L.G)
    (hradius : LocalRadius G (L.pin ()) H)
    (hacc : ∀ i, |est i - L.oneReading H (Calibration.clock i) ∅| ≤ 1/512) :
    ∃ i, est i ≤ 1/128 ∧ (∀ j < i, 1/128 < est j) ∧
      H * OnePin.mass (cut G (L.pin ()) c) ≤ (Calibration.clock i)^2 ∧
      (Calibration.clock i)^2 ≤ 1024 * H * OnePin.mass (cut G (L.pin ()) c) ∧
      ∀ (T : Set V) (e : ℝ),
        |e - L.oneReading H (4 * Calibration.clock i) T| ≤ 1/512 →
        (e ≤ 1/8 ↔ ¬ ∃ y ∈ T, G.Reachable (L.pin ()) y) := by
  classical
  let x := L.pin ()
  let c' := cut G x c
  let E' := localEnergy G x
  have hc' : ∀ v, 0 ≤ c' v := cut_nonneg G x c hc
  have hex : ∀ i, ∃ f, OnePin.Minimizer H (OnePin.clockTau (Calibration.clock i)) c
      (PathEnergy.energy G) x ∅ f ∧
      L.oneReading H (Calibration.clock i) ∅ = OnePin.reading H
        (OnePin.clockTau (Calibration.clock i)) c (PathEnergy.energy G) x f := by
    intro i
    exact L.oneReading_minimum c H (Calibration.clock i) ∅ (by linarith)
      (Calibration.clock_ge_two i) hv hor
  choose fs hfs hreads using hex
  have haccfull : ∀ i, |est i - OnePin.reading H (OnePin.clockTau (Calibration.clock i)) c
      (PathEnergy.energy G) x (fs i)| ≤ 1/512 := by
    intro i
    rw [← hreads i]
    exact hacc i
  have hexstop := Calibration.exists_accepting G c H x fs est hH hc hfs haccfull
  let i := Nat.find hexstop
  have hi : est i ≤ 1/128 := Nat.find_spec hexstop
  have hearlier : ∀ j < i, 1/128 < est j := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min hexstop hj)
  have hloc : ∀ j, OnePin.Minimizer H (OnePin.clockTau (Calibration.clock j)) c' E' x ∅
      (fill G x (fs j)) ∧
      L.oneReading H (Calibration.clock j) ∅ = OnePin.reading H
        (OnePin.clockTau (Calibration.clock j)) c' E' x (fill G x (fs j)) := by
    intro j
    have ht : 0 ≤ OnePin.clockTau (Calibration.clock j) :=
      le_trans (by positivity) (OnePin.clock_tau_bounds (Calibration.clock_ge_two j)).1
    have h := local_minimum G x c (fs j) H (OnePin.clockTau (Calibration.clock j)) ∅
      (by linarith) ht hc (hfs j)
    have he : localTargets G x ∅ = ∅ := by ext v; simp [localTargets]
    rw [he] at h
    exact ⟨h.1, (hreads j).trans h.2.symm⟩
  have hacc' : ∀ j, |est j - OnePin.reading H (OnePin.clockTau (Calibration.clock j)) c' E' x
      (fill G x (fs j))| ≤ 1/512 := by
    intro j
    rw [← (hloc j).2]
    exact hacc j
  have hprev : Calibration.clock i = 2 ∨ ∃ g e, 2 ≤ Calibration.clock i/2 ∧
      OnePin.Minimizer H (OnePin.clockTau (Calibration.clock i/2)) c' E' x ∅ g ∧
      |e - OnePin.reading H (OnePin.clockTau (Calibration.clock i/2)) c' E' x g| ≤ 1/512 ∧
      1/128 < e := by
    cases hi0 : i with
    | zero => left; norm_num [Calibration.clock]
    | succ k =>
      right
      rw [Calibration.clock_succ_half]
      exact ⟨fill G x (fs k), est k, Calibration.clock_ge_two k, (hloc k).1,
        hacc' k, hearlier k (by simp [hi0])⟩
  have hcal := OnePin.calibrated_volume c' E' x (fill G x (fs i)) (est i) hH
    (Calibration.clock_ge_two i) hc' hm (localEnergy_one G x)
    (PathEnergy.energy_nonneg G _) (local_path G x H (fs i) hradius (by linarith))
    (hloc i).1 (hacc' i) hi hprev
  refine ⟨i, hi, hearlier, hcal.1, hcal.2.1, ?_⟩
  intro T e he
  exact L.local_target c H (Calibration.clock i) T e hH (Calibration.clock_ge_two i)
    hc hv hor hradius hcal.1 he

end PathPrinting.Slots
