module

public import PathPrinting.RemovedCoordinate
public import PathPrinting.RemovedBounds
public import PathPrinting.BandRatio

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Tuned
open SimpleGraph Flow GraphFlow Paid Balls

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)} {L H : ℕ} {T : ℝ}
  {N : Net V D.edgeSet} {e : D.edgeSet} {F : D.edgeSet → ℝ} {a : V → ℝ}
  (h : Tuned G x y c L P i T)
include h

theorem removed_signal (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hu : ClockReuse.Ball G x u L) (hv : ClockReuse.Ball G x v L)
    (ho : IsOrientation D N) (hf : Deleted N u v e F a) :
    Meets (ratio P c H i (D.deleteEdges {e.val}) u v)
      (fun z => |z-H/(H+energy F)| ≤ 5*P.θ) T P.η := by
  unfold ratio
  split
  · rename_i he
    subst v
    have hpos : (0:ℝ) < H := by exact_mod_cast hh
    apply ret_meets _ h.nonneg h.precision.risk.le
    rw [deleted_energy hf,sub_self,add_zero,div_self hpos.ne',sub_self,abs_zero]
    exact mul_nonneg (by norm_num) h.precision.pos.le
  · rename_i he
    exact (h.read ((D.deleteEdges_le _).trans hd) hh hl hu hv).weaken
      (fun _ hz => hz.1 _ (removed_resistance ho he hf)) le_rfl le_rfl

/-- In the deletion network the queried vertex need not be on a
shortest walk. Three energy bounds suffice, even for coincident pins. -/
theorem removed_position (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hx : ClockReuse.Ball G x x L) (hy : ClockReuse.Ball G x y L)
    (hv : ClockReuse.Ball G x v L) (ho : IsOrientation D N)
    (hf : Deleted N x y e F a) (hc : energy F ≤ H)
    (hu : ReachCost N x v e H) (hw : ReachCost N y v e H) :
    Meets (coordinate P c H i (D.deleteEdges {e.val}) x y v)
      (fun z => |z-(a x-a v)| ≤ 6*H*(5*P.θ)) (3*T) (3*P.η) := by
  obtain ⟨A,b,hA,hAc⟩ := hu.minimizer
  obtain ⟨B,d,hB,hBc⟩ := hw.minimizer
  have hpos : (0:ℝ) < H := by exact_mod_cast hh
  have hη := h.precision.risk.le
  rw [show 3*T = T+(T+T) by ring, show 3*P.η = P.η+(P.η+P.η) by ring]
  apply (h.removed_signal hd hh hl hx hy ho hf).seq (add_nonneg hη hη)
  intro s hs
  apply (h.removed_signal hd hh hl hx hv ho hA).seq hη
  intro t ht
  apply (h.removed_signal hd hh hl hy hv ho hB).send
  intro z hz
  have h₁ := abs_le.mp (decodeR_error hpos (energy_nonneg F) hc hs)
  have h₂ := abs_le.mp (decodeR_error hpos (energy_nonneg A) hAc ht)
  have h₃ := abs_le.mp (decodeR_error hpos (energy_nonneg B) hBc hz)
  apply abs_le.mpr
  unfold decodeZ
  constructor <;> linarith [hf.coordinate hA hB]

end PathPrinting.Electrical.Tuned
