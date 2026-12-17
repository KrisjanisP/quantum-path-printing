module

public import PathPrinting.ContestSuccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit

def treeRisk (A : Kit) (δ : ℝ) (k : ℕ) :=
  (12*((A.b.count:ℝ)+1))^k * δ

theorem treeRisk_pos (A : Kit) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    0 < A.treeRisk δ k := by
  unfold treeRisk
  positivity

theorem treeRisk_split (A : Kit) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    δ ≤ A.treeRisk δ (k+1)/2 ∧
    A.dryRisk (A.treeRisk δ (k+1)/2) = A.treeRisk δ k ∧
    A.treeRisk δ (k+1)/2 + (A.treeRisk δ k + A.treeRisk δ k) ≤
      A.treeRisk δ (k+1) := by
  have hb : (12 : ℝ) ≤ 12*((A.b.count:ℝ)+1) := by
    have : (0 : ℝ) ≤ A.b.count := by positivity
    linarith
  have hp : 1 ≤ (12*((A.b.count:ℝ)+1))^k :=
    one_le_pow₀ (by linarith)
  have hx : 0 < A.treeRisk δ k := A.treeRisk_pos hd k
  have hδ : δ ≤ A.treeRisk δ k := by
    unfold treeRisk
    nlinarith
  have hs : A.treeRisk δ (k+1) =
      (12*((A.b.count:ℝ)+1)) * A.treeRisk δ k := by
    simp only [treeRisk, pow_succ]
    ring
  have hc : (6 : ℝ) * ((A.b.count:ℝ)+1) ≠ 0 := by positivity
  constructor
  · rw [hs]
    nlinarith
  constructor
  · rw [hs]
    unfold dryRisk
    field_simp
    ring
  · rw [hs]
    nlinarith

theorem Fits.relax {A : Kit} {R : Rules} {M δ ε : ℝ}
    (h : A.Fits R M δ) (hd : δ ≤ ε) : A.Fits R M ε :=
  { h with
    trials := by linarith [h.trials]
    probes := by linarith [h.probes] }

theorem treeRisk_le (A : Kit) {δ : ℝ} (hd : 0 < δ) (k : ℕ)
    {n : ℕ} (hn : A.b.count ≤ n) {ε : ℝ}
    (he : δ ≤ ε/(12*((n:ℝ)+1))^k) : A.treeRisk δ k ≤ ε := by
  have hp : 0 < (12*((n:ℝ)+1))^k := by positivity
  have hb : (12*((A.b.count:ℝ)+1))^k ≤ (12*((n:ℝ)+1))^k := by
    gcongr
  have hmul := (le_div_iff₀ hp).mp he
  unfold treeRisk
  nlinarith

end PathPrinting.Electrical.Kit
