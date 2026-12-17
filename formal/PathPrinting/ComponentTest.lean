module

public import PathPrinting.Schedule
public import PathPrinting.LocalComponent
public import PathPrinting.Batch

@[expose] public section
noncomputable section
namespace PathPrinting.ComponentTest

open Slots Schedule Confidence
open scoped PathPrinting.GraphFlow

variable {K : ℕ} {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V}

/-- Empty-target trials use the doubling clock. The one follow-up query
uses the prescribed target at four times the selected clock. -/
def atClock (i : Index K) := if i.2 then 4 * tick i.1 else tick i.1

lemma atClock_ge (i : Index K) : 2 ≤ atClock i := by
  have := tick_ge i.1
  unfold atClock
  split <;> omega

def ideal (L : Layout V Unit G.edgeSet D) (H : ℝ) (T : Set V) (i : Index K) : ℝ :=
  L.oneReading H (atClock i) (if i.2 then T else ∅)

def prob (L : Layout V Unit G.edgeSet D) (H : ℝ) (T : Set V) (i : Index K) : ℝ :=
  L.finiteOneReading (precisionBits (atClock i) 11) (precisionStages (atClock i) 11)
    H (atClock i) (if i.2 then T else ∅)

lemma prob_range (L : Layout V Unit G.edgeSet D) (H : ℝ) (T : Set V)
    (i : Index K) : prob L H T i ∈ Set.Icc (0:ℝ) 1 := by
  have hJ : (2:ℝ) ≤ atClock i := by exact_mod_cast atClock_ge i
  have hs : ‖start G.edgeSet D 1 (fun _ : Unit => 1)‖ ≤ 1 := by
    have h := start_norm_sq (E := G.edgeSet) (D := D) 1 (fun _ : Unit => 1)
    simp at h
    rcases h with h | h <;> linarith
  have h := L.finiteState_norm_le (precisionBits (atClock i) 11) (precisionStages (atClock i) 11)
    H 1 (1-1/(atClock i:ℝ)) (if i.2 then T else ∅) (fun _ => 1)
    (clock_z hJ).1.le (clock_z hJ).2.le hs
  exact ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)⟩

lemma bias (L : Layout V Unit G.edgeSet D) (H : ℝ) (T : Set V) (i : Index K) :
    |prob L H T i - ideal L H T i| ≤ 1/1024 := by
  have hJ : (2:ℝ) ≤ atClock i := by exact_mod_cast atClock_ge i
  refine (L.finiteOneReading_error _ _ _ _ _ hJ).trans ?_
  linarith [precision_delta (atClock i) 11 (atClock_ge i)]

/-- `none` is a deadline miss. A returned Boolean records the presence
of a reachable target, and the index specifies the volume estimate. -/
def answer (est : Index K → ℝ) : Option (Fin (K+1) × Bool) :=
  (first est (1/128)).map fun i => (i, decide (1/8 < est (i,true)))

def Success (G : SimpleGraph V) (x : V) (c : V → ℝ) (H : ℝ) (T : Set V)
    (n : ℕ) (est : Index K → ℝ) : Prop :=
  ∃ (i : Fin (K+1)) (present : Bool), answer est = some (i,present) ∧
    OnePin.mass (cut G x c) ≤ (tick i : ℝ)^2 / H ∧
    (tick i : ℝ)^2 / H ≤ 1024 * OnePin.mass (cut G x c) ∧
    (present = true ↔ ∃ y ∈ T, G.Reachable x y) ∧
    work 11 4 n i ≤ n * (156 * tick i)

theorem correct (L : Layout V Unit G.edgeSet D) (c : V → ℝ) (H : ℝ) (T : Set V)
    (n : ℕ) (hH : 1 ≤ H) (hc : ∀ v, 0 ≤ c v)
    (hm : 1 ≤ OnePin.mass (cut G (L.pin ()) c))
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation G L.G)
    (hradius : LocalRadius G (L.pin ()) H)
    (hcap : 1024 * H * OnePin.mass (cut G (L.pin ()) c) ≤ (Calibration.clock K)^2)
    (est : Index K → ℝ) (hacc : ∀ i, |est i - ideal L H T i| ≤ 1/512) :
    Success G (L.pin ()) c H T n est := by
  -- The extension is used only in the proof. The first accepted index is
  -- forced inside the finite table by the upper end of the volume bracket.
  let e (j : ℕ) := if hj : j < K+1 then est (⟨j,hj⟩,false)
                  else L.oneReading H (Calibration.clock j) ∅
  have he (j : ℕ) : |e j - L.oneReading H (Calibration.clock j) ∅| ≤ 1/512 := by
    unfold e
    split
    · rename_i hj
      simpa [ideal, atClock, tick_cast] using hacc (⟨j,hj⟩,false)
    · norm_num
  obtain ⟨j, hj, hprev, hl, hu, ht⟩ :=
    L.local_calibration c H e hH hc hm hv hor hradius he
  have hjK : j ≤ K := by
    by_contra! h
    have hlt := clock_strict h
    have hpos := Calibration.clock_ge_two K
    nlinarith
  let i : Fin (K+1) := ⟨j, Nat.lt_succ_of_le hjK⟩
  have he' (k : Fin (K+1)) : e k = est (k,false) := by
    unfold e
    rw [dite_eq_left k.isLt]
  have hfirst : first est (1/128) = some i := by
    apply first_eq
    · rw [← he' i]; exact hj
    · intro k hk
      rw [← he' k]
      exact hprev k hk
  have hac : |est (i,true) - L.oneReading H (4*Calibration.clock j) T| ≤ 1/512 := by
    simpa [ideal, atClock, tick_cast, i] using hacc (i,true)
  have hclass := ht T _ hac
  have hH' : 0 < H := by linarith
  refine ⟨i, decide (1/8 < est (i,true)), by rw [answer, hfirst]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [tick_cast, le_div_iff₀ hH', mul_comm]
    exact hl
  · rw [tick_cast, div_le_iff₀ hH']
    change (Calibration.clock j)^2 ≤ _
    linarith
  · rw [decide_eq_true_eq, ← not_le, hclass, not_not]
  · exact work_le 11 4 n i (by decide)

/-- Fixed finite precision and independent Bernoulli repetitions give a
joint failure bound for stopping, volume, the target bit and prefix cost. -/
theorem failure_le (L : Layout V Unit G.edgeSet D) (c : V → ℝ) (H : ℝ) (T : Set V)
    (K n : ℕ) (η : ℝ) (hH : 1 ≤ H) (hc : ∀ v, 0 ≤ c v)
    (hm : 1 ≤ OnePin.mass (cut G (L.pin ()) c))
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation G L.G)
    (hradius : LocalRadius G (L.pin ()) H)
    (hcap : 1024 * H * OnePin.mass (cut G (L.pin ()) c) ≤ (Calibration.clock K)^2)
    (hn : 0 < n) (hη : 0 < η) (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*(1/1024)^2) :
    (batch (I := Index K) (prob L H T) (prob_range L H T)).real
      {ω | ¬ Success G (L.pin ()) c H T n (estimate n ω)} ≤ 2*((K:ℝ)+1)*η := by
  have h := batch_spec (I := Index K) (prob L H T) (ideal L H T) (prob_range L H T)
    (1/1024) (1/1024) η n hn (by norm_num) hη (bias L H T) hlog
    (Success G (L.pin ()) c H T n) (by
      intro est hacc
      apply correct L c H T n hH hc hm hv hor hradius hcap est
      intro i
      exact (hacc i).trans (by norm_num))
  convert h using 1
  simp [Index, mul_comm]

end PathPrinting.ComponentTest
