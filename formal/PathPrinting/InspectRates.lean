module

public import PathPrinting.InspectPlan

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical SimpleGraph Balls Paid
variable {c : Sheet} {n : ℕ}

theorem Fits.exists_station (h : c.Fits n) : Nonempty (c.Station n) := by
  obtain ⟨b,hb⟩ := Thin.edge_layer n 1 (gap c.h) (32*c.h) le_rfl (gap_bounds h.wide).1
  exact ⟨b,hb⟩

theorem Fits.time (h : c.Fits n) : c.l < 2^c.h := h.depth.trans_lt Nat.lt_two_pow_self

theorem Fits.drift (h : c.Fits n) : 8*(c.l:ℝ)*c.ν ≤ 1 := by
  rw [ν,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have hl := (Nat.mul_le_mul_left 16 h.depth).trans (gap_bounds h.wide).2.2.1
  have hr : 16*(c.l:ℝ) ≤ 2^gap c.h := by exact_mod_cast hl
  linarith

theorem Fits.decay (h : c.Fits n) (i : ℕ) (hi : i ≤ c.l) : c.r^i * (2:ℝ)^i ≤ 2 := by
  apply rate_error (by unfold ν; positivity) _ h.drift i hi
  unfold ν r Thin.rate
  ring

theorem Fits.few (h : c.Fits n) : c.α n ≤ 1/2^(20*c.h) :=
  wires_error h.wide h.pins h.rank h.depth

theorem Fits.short (h : c.Fits n) : c.H ≤ c.J ∧ c.J ≤ c.L := by
  have h₀ : c.H ≤ (c.w+1)*c.H := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₁ : c.J = 2*((c.w+1)*c.H) := by unfold J; ring
  have h₂ : 2^c.l ≤ c.L := Nat.le_mul_of_pos_right _ c.K_pos
  have := h.path
  omega

theorem Fits.survival (h : c.Fits n) : c.loss ≤ 1/32 := by
  have h0 : 0 ≤ c.r := by
    unfold r Thin.rate
    norm_num
    positivity
  have hc : 64*c.J ≤ 2^c.l := by
    apply le_trans _ h.path
    unfold J
    exact le_of_eq (by ring)
  have hj : 64*(c.J:ℝ) ≤ 2^c.l := by exact_mod_cast hc
  have hp := mul_le_mul_of_nonneg_left hj (pow_nonneg h0 c.l)
  unfold loss
  linarith [h.decay c.l le_rfl]

theorem Fits.cap (h : c.Fits n) : c.tape n ≤ 348*c.h^2 := tape_le h.wide h.pins h.depth

theorem size_le (c : Sheet) (i : ℕ) (hi : i < c.l) : c.size i ≤ c.L :=
  Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) hi)

theorem L_ge (c : Sheet) : 0 < c.L := Nat.mul_pos (by positivity) c.K_pos

theorem Fits.positive (h : c.Fits n) : 1 ≤ c.l := by
  have hu : 1 ≤ (c.w+1)*c.H := h.pos.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have := h.path
  by_contra! hzero
  rw [show c.l = 0 by omega,pow_zero] at this
  omega

end PathPrinting.Blocks.Inspection.Sheet
