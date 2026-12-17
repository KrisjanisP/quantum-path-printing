module

public import PathPrinting.Precision

@[expose] public section
noncomputable section
namespace PathPrinting.Schedule

/-- The two columns are the calibration trial and the follow-up trial.
The table is a coupling: only the selected follow-up is queried. -/
abbrev Index (K : ℕ) := Fin (K+1) × Bool

def tick (i : ℕ) : ℕ := 2^(i+1)

lemma tick_cast (i : ℕ) : (tick i : ℝ) = Calibration.clock i := by
  simp [tick, Calibration.clock]

lemma tick_ge (i : ℕ) : 2 ≤ tick i := by
  have h := Calibration.clock_ge_two i
  rw [← tick_cast] at h
  exact_mod_cast h

lemma clock_strict : StrictMono Calibration.clock := by
  intro i j hij
  exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.succ_lt_succ hij)

variable {K : ℕ}

def accepted (est : Index K → ℝ) (t : ℝ) : Finset (Fin (K+1)) :=
  Finset.univ.filter fun i => est (i,false) ≤ t

def first (est : Index K → ℝ) (t : ℝ) : Option (Fin (K+1)) :=
  if h : (accepted est t).Nonempty then some ((accepted est t).min' h) else none

lemma first_eq (est : Index K → ℝ) (t : ℝ) (i : Fin (K+1))
    (hi : est (i,false) ≤ t) (hprev : ∀ j < i, t < est (j,false)) :
    first est t = some i := by
  have ha : i ∈ accepted est t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hn : (accepted est t).Nonempty := ⟨i, ha⟩
  rw [first, dite_eq_left hn]
  congr 1
  apply le_antisymm (Finset.min'_le _ _ ha)
  exact le_of_not_gt fun h => (hprev _ h).not_ge
    (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2

lemma first_some (est : Index K → ℝ) (t : ℝ) (i : Fin (K+1))
    (hi : est (i,false) ≤ t) :
    ∃ j ≤ i, first est t = some j ∧ est (j,false) ≤ t := by
  have ha : i ∈ accepted est t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hn : (accepted est t).Nonempty := ⟨i, ha⟩
  exact ⟨_, Finset.min'_le _ _ ha, by rw [first, dite_eq_left hn],
    (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2⟩

/-- Stopping at i needs only the earlier calibration column and its i-th
entry. In particular it need not read the other follow-up trials. -/
theorem first_local (est est' : Index K → ℝ) (t : ℝ) (i : Fin (K+1))
    (h : first est t = some i)
    (he : ∀ j ≤ i, est' (j,false) = est (j,false)) : first est' t = some i := by
  unfold first at h
  split at h
  · rename_i hn
    obtain rfl := Option.some.inj h
    apply first_eq
    · rw [he _ le_rfl]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2
    · intro j hj
      rw [he j hj.le]
      exact lt_of_not_ge fun hle => hj.not_ge
        (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩))
  · contradiction

def steps (J a : ℕ) : ℕ := ∑ b ∈ Finset.range (Slots.precisionStages J a), 2^b

theorem steps_lt (J a : ℕ) (hJ : 2 ≤ J) : steps J a < 2 * (J * (a+2)) := by
  rw [steps, Comparison.walk_steps]
  exact lt_of_le_of_lt (Nat.sub_le _ _) (Slots.precisionStages_bounds J a hJ).2

lemma sum_ticks (i : ℕ) : (∑ j ∈ Finset.range (i+1), tick j) + 2 = 2 * tick i := by
  induction i with
  | zero => norm_num [tick]
  | succ i ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    rw [show tick (i+1) = 2 * tick i by unfold tick; ring]
    ring

/-- Controlled walk powers charged for the prefix through i and one
follow-up at m times that clock, repeated n times. -/
def work (a m n i : ℕ) : ℕ :=
  n * ((∑ j ∈ Finset.range (i+1), steps (tick j) a) + steps (m * tick i) a)

theorem work_le (a m n i : ℕ) (hm : 1 ≤ m) :
    work a m n i ≤ n * (2 * (2+m) * (a+2) * tick i) := by
  have hs : (∑ j ∈ Finset.range (i+1), steps (tick j) a) ≤
      ∑ j ∈ Finset.range (i+1), 2 * (tick j * (a+2)) :=
    Finset.sum_le_sum fun j _ => (steps_lt _ a (tick_ge j)).le
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hs
  have hm' : 2 ≤ m * tick i := (tick_ge i).trans (Nat.le_mul_of_pos_left _ hm)
  apply Nat.mul_le_mul_left
  refine (Nat.add_le_add hs (steps_lt _ a hm').le).trans ?_
  have h := sum_ticks i
  calc
    _ ≤ 2 * (2 * tick i * (a+2)) + 2 * (m * tick i * (a+2)) := by
      gcongr
      omega
    _ = _ := by ring

end PathPrinting.Schedule
