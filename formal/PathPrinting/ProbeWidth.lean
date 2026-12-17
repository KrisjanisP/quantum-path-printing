module

public import PathPrinting.ProbeSearch
public import PathPrinting.ProbeSize
public import PathPrinting.ProbeFresh

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} {u K M : ℕ}

theorem rootScan_size (J n : ℕ) (F : ∀ i, Finset ((menu (Fin 1) J n).Answer i)) :
    FitsSize F (rootScan J n) (probeSize J + 2*1) := by
  rw [rootScan,← Fintype.card_bool]
  exact (readAt_size J n _ _ F).finite_bind (fun _ => FitsSize.stop _ _)

theorem scaleScan_size (K J n : ℕ) (F : ∀ i, Finset ((menu (Scales K) J n).Answer i)) :
    FitsSize F (scaleScan K J n) (scaleSize (scaleCap K) J) := by
  have h := through_size (fun i : Scales K => readAt J n i halfBit)
    (fun i => readAt_size J n i halfBit F) (List.finRange (scaleCap K+1))
  rw [List.length_finRange] at h
  have he : Fintype.card (Option (Scales K)) = scaleCap K+2 := by simp [Scales]
  rw [scaleScan,scaleSize,← he]
  exact h.finite_bind (fun _ => FitsSize.stop F _)

/-- This is the one root tested after a live pair draw. -/
theorem root_fixed (Q : CutPlan G) (σ : Fin 1 → Q.Seeds) (c : V → ℕ) (T : ℕ)
    (δ : ℝ) (hu : 20 ≤ u) (hj : clockCap K M ≤ 4*u) :
    FixedCall V (rootCall Q σ c T K M δ) u := by
  let J := clockCap K M
  let n := trials (Fin 1) J δ
  exact probe_fixed _ _ _ _ _ J n _ (rootScan J n) (probeSlack J n _) (rootScan_once J n)
    (rootScan_spec J n) hu (fun F => (rootScan_size J n F).mono
      (probe_sizes hu (Nat.zero_le _) hj).1)

theorem scale_fixed (G : SimpleGraph V) (s t : V) (c : V → ℕ)
    (δ : ℝ) (hu : 20 ≤ u) (hb : scaleCap K ≤ 2*u) (hj : clockCap K M ≤ 4*u) :
    FixedCall V (scaleCall G s t c K M δ) u := by
  let J := clockCap K M
  let n := trials (Scales K) J δ
  exact probe_fixed _ _ _ _ _ J n _ (scaleScan K J n) (probeSlack J n _) (scaleScan_once K J n)
    (scaleScan_spec K J n) hu (fun F => (scaleScan_size K J n F).mono (probe_sizes hu hb hj).2)

end PathPrinting.Forest.Terminal
