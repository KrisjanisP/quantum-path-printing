module

public import PathPrinting.BudgetPrefix
public import PathPrinting.PrintRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Paid Ten

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ ε : ℝ} {C : Scheme}

def ticket (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (D : SimpleGraph V) (x y : V) :=
  Ten.rate C.A.P * C.ordinaryAt G c ⟨D,x,y⟩

namespace Sound
variable (h : C.Sound p c β μ a M δ) (hw : TrueCall G s t w μ) (hl : 0 < w.length)
include h hw hl

theorem ordinary_one : 1 ≤ C.ordinaryAt G c ⟨D,x,y⟩ :=
  gauge_one h.capacity (show 0 < D.dist x y from hw.witness.1 ▸ hl)
    h.room.reach h.fit.precise.pos

theorem extra_nonneg : 0 ≤ C.extra G c a D x y := by
  have hd : 0 < D.dist x y := hw.witness.1 ▸ hl
  unfold extra
  split
  · exact ((h.room.gauges_ok (x := x) (y := y) h.capacity hd).positive h.room.size).le
  · exact le_rfl

theorem charge_le :
    C.A.racePrice (C.ticket G c D x y) (overhead C.P * C.extra G c a D x y)
      ((C.B+4)*C.extra G c a D x y) + (1+(C.fee:ℝ)) ≤ C.charge G c a D x y := by
  rw [Kit.race_linear,add_right_comm]
  exact add_le_add_left (C.A.inspect_linear (h.ordinary_one hw hl) (by positivity)) _

/-- This bound uses one deterministic envelope throughout the scale
search and inspection, independently of future changes of optimum. -/
theorem inspect (he : δ ≤ ε) :
    ∃ Z, IsResistance D x y Z ∧
      Meets (C.A.inspect G D c x y C.R)
        (fun z => C.A.Live G c w C.R (C.ticket G c D x y) z.1 ∧
          C.A.Inspected w C.R Z C.ζ z.2)
        (C.A.inspectPrice (C.ticket G c D x y)) (ε/3) := by
  obtain ⟨o,ho,hwo⟩ := hw.ambient
  have hf : C.A.Fits C.R M (ε/3/2/2) := h.fit.relax (by gcongr)
  have hγ := hf.fixed.fit.gamma
  have hr := fun q hq => true_resists hw.sub p h.path h.positive h.count hγ h.gamma o ho
    w q hw.witness hwo hq
  obtain ⟨Z,hZ,_⟩ := hr w hw.witness.1 w ⟨.nil,.nil,by simp⟩ hl
  obtain ⟨r,hR,hlo,hhi⟩ := true_signal hw.sub p h.path h.positive h.count hγ h.gamma ho hwo hl
  have ht : 0 ≤ C.ticket G c D x y :=
    mul_nonneg (rate_nonneg _) (zero_le_one.trans (h.ordinary_one hw hl))
  have hc : C.A.Local G c x y C.R w.length (C.ticket G c D x y) := by
    unfold ticket ordinaryAt Visit.width
    rw [← hw.witness.1]
    exact ordinary hf h.capacity hw.source (hw.source.trans (w.reachable.mono hw.sub))
      h.mass (h.length hw.witness)
  have hp := h.risk.trans_le he
  have hz := h.cutoff.1
  refine ⟨Z,hZ,hf.inspect_meets (by positivity) hz h.gap h.orientation ht hZ hr ?_⟩
  apply hf.screen_meets (by positivity) hw.witness h.density h.quota_eq ht hz h.cutoff.2.1
    (by linarith only [h.orientation,mul_pos hγ hz])
  exact hf.assess_meets ht hc hl (h.length hw.witness) hR hlo hhi hw.sub hw.witness
    (hr w hw.witness.1) h.density h.quota_eq hZ

end Sound
end PathPrinting.Electrical.Scheme
