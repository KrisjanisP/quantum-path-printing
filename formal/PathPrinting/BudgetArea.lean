module

public import PathPrinting.BudgetTrue

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme.Sound
open SimpleGraph GraphFlow Balls Slots Locality Ten

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ : ℝ} {C : Scheme}
  {X : Fin 10 → ℝ} {z : Prefix V}
  (h : C.Sound p c β μ a M δ) (hw : TrueCall G s t w μ) (hl : 0 < w.length)
  (hx : Readings G (weight c) x y w.length C.R.reach C.N a X)

include h hw hl hx

/-- Ordinary probes are allowed throughout a required invocation.
Every level uses the finest parent profile, with no length saving. -/
theorem ordinary_bill (hz : z.Valid 0 C.R D x y) :
    z.bill (C.ordinaryAt G c) D x y ≤
      C.depth * (C.localFactor (Fintype.card V) * potential C.N X) := by
  obtain ⟨o,ho,hwo⟩ := hw.ambient
  apply hz.bill_le hw.witness h.density h.unit h.balance.2 h.balance.1 (h.length hw.witness)
  intro k
  have ha := (hz.front hw.witness h.density h.unit k).1
  have hp := h.fit.precise
  apply le_trans _ (mul_le_mul_of_nonneg_left (hx.finest h.room.size) (Real.sqrt_nonneg _))
  apply front_local h.room h.path h.positive h.count h.gamma ho (weight_nonneg _) hw.sub
    hw.witness.1 hwo hl ha hx _ hp.pos (by linarith [hp.small]) h.scale
  intro v hv
  have hv' := (hz.width hw.witness h.density h.unit h.balance.2 k v hv).1
  exact gauge_meter h.capacity hv' h.room.reach hp.pos hp.small

/-- The ordinary traversal can mark even a started comparison as fully
spent. Its initial reserve alone bounds the lengths at every depth. -/
theorem heavy_bill (hz : z.Valid C.η C.R D x y)
    (hs : reserve D x y ≤ C.ζ*w.length) :
    z.bill (C.reserveAt G c a) D x y ≤ C.depth * (potential C.N X / C.N^14) := by
  obtain ⟨o,ho,hwo⟩ := hw.ambient
  apply hz.bill_le hw.witness h.density h.unit h.balance.2 h.balance.1 (h.length hw.witness)
  intro k
  obtain ⟨ha,hh⟩ := hz.front hw.witness h.density h.unit k
  have hn := zero_lt_one.trans h.large
  have hb := (ha.heavy_length hh).trans hs
  rw [ζ,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < C.N^32),mul_right_comm] at hb
  rw [le_div_iff₀ (by positivity : 0 < C.N^14),mul_comm]
  apply front_contract (Y := fun v => gauges G c v.src v.dst v.width C.R.reach C.N a)
    h.room h.path h.positive h.count h.gamma ho (weight_nonneg _) hw.sub hw.witness.1
    hwo hl ha hx _ hb
  intro v hv
  exact h.room.gauges_ok h.capacity (hz.width hw.witness h.density h.unit h.balance.2 k v hv).1

end PathPrinting.Electrical.Scheme.Sound
