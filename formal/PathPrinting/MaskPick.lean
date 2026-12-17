module

public import PathPrinting.MaskNumbers

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Grid
variable {c : Grid} {j l : ℕ}

structure Chosen (c : Grid) (j l : ℕ) : Prop where
  first : j ≤ c.cap
  more : l ≤ c.cap
  sized : (c.plan j l).Sized c.n c.a c.r c.ν c.B c.X c.Y c.R
  path : c.J*c.r^j ≤ 1/32
  rescue : ((5*c.w+3)*c.B:ℕ)*c.r^l ≤ 1/32

/-- Choose both tape lengths before the first measurement. Rounding
the second target is independent of the block that will be selected. -/
theorem Fits.pick (hc : c.Fits) : ∃ j l, c.Chosen j l := by
  have hu : 1 ≤ c.U := Nat.mul_pos (by decide) hc.pos
  have hB : 0 < c.B := by unfold B factor up; positivity
  have hv : 0 < c.V := by unfold V; positivity
  obtain ⟨j,hj,hp,hx⟩ := rate_round hc.d_pos hc.wide hu hc.path
  obtain ⟨l,hl,hq,hy⟩ := rate_round hc.d_pos hc.wide hv hc.fresh
  refine ⟨j,l,hj,hl,hc.shape hj hl hp hx hy,?_,?_⟩
  · unfold U at hp
    change c.J*rate c.d c.g ^ j ≤ 1/32
    push_cast at hp
    linarith
  · unfold V at hq
    unfold r
    rw [Nat.cast_mul,Nat.cast_ofNat] at hq
    linarith

theorem Fits.mask (hc : c.Fits) :
    ∃ b : Mask c.n c.q, Layer b c.r c.ν c.δ c.a :=
  edge_layer _ _ _ _ hc.d_pos hc.wide

theorem Chosen.amplifies {η : ℝ} (h : c.Chosen j l)
    (he : (c.plan j l).error c.n c.δ η + (c.plan j l).lightRisk c.n c.δ ≤ 7/16) :
    (c.plan j l).loss c.n c.B c.r c.δ η ≤ 1/2 := by
  unfold Plan.error at he
  unfold Plan.loss
  have hp : (c.plan j l).J*c.r^(c.plan j l).j ≤ 1/32 := h.path
  have hq : ((5*(c.plan j l).w+3)*c.B:ℕ)*c.r^(c.plan j l).l ≤ 1/32 := h.rescue
  linarith

end PathPrinting.Blocks.Thin.Grid
