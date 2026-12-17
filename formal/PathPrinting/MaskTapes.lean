module

public import PathPrinting.MaskPick

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Grid
open Kruskal Electrical SimpleGraph Paid

variable {c : Grid} {j l : ℕ}

/-- Public amplification condition. It bounds the unconditional
risks, without a lower bound on the chance of any chosen crossing. -/
def Accurate (c : Grid) (η : ℝ) :=
  (c.plan c.cap c.cap).error c.n c.δ η + (c.plan c.cap c.cap).lightRisk c.n c.δ ≤ 7/16

def hazard (c : Grid) (η : ℝ) := (c.plan c.cap c.cap).error c.n c.δ η

private theorem mono {i k n w : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hik : i ≤ k) :
    allRisk n w i δ ≤ allRisk n w k δ := by
  unfold allRisk pairRisk
  gcongr

theorem Chosen.error (h : c.Chosen j l) (η : ℝ) :
    (c.plan j l).error c.n c.δ η ≤ c.hazard η := by
  have hd : 0 ≤ c.δ := by unfold δ; positivity
  have h₁ := mono (n := c.n) (w := c.w) hd h.first
  have h₂ := mono (n := c.n) (w := c.w) hd (Nat.add_le_add h.first h.more)
  exact add_le_add (add_le_add h₁ (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) h₂)) le_rfl

theorem Chosen.loss (h : c.Chosen j l) {η : ℝ} (he : c.Accurate η) :
    (c.plan j l).loss c.n c.B c.r c.δ η ≤ 1/2 := by
  have hd : 0 ≤ c.δ := by unfold δ; positivity
  have hl : (c.plan j l).lightRisk c.n c.δ ≤ (c.plan c.cap c.cap).lightRisk c.n c.δ := by
    simp only [Plan.lightRisk,plan]
    have := h.first
    gcongr
  exact h.amplifies ((add_le_add (h.error η) hl).trans he)

end PathPrinting.Blocks.Thin.Grid
