module

public import PathPrinting.LightBalance

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Tuned
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y a b u v : V}
  {p : D.Walk a b} {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}
  {L H : ℕ} {T : ℝ} {N : Net V D.edgeSet} {F : D.edgeSet → ℝ} {f : V → ℝ}

variable (h : Tuned G x y c L P i T)
include h

theorem read_cost (hd : D ≤ G) (hh : 1 ≤ H) (u v : V) :
    Meets (P.shared c H i D u v) (fun _ => True) T P.η := by
  have hm := (pair D c u v H).estimateAt_spec i P.bits P.shots (Search.net_ok D)
    (h.capacity.valid hd _ _ hh) (weight_nonneg _) (by exact_mod_cast hh)
    h.precision.pos h.precision.bits h.precision.count h.precision.risk h.precision.log
  exact hm.weaken (fun _ _ => trivial) h.work le_rfl

theorem ratio_cost (hd : D ≤ G) (hh : 1 ≤ H) (u v : V) :
    Meets (ratio P c H i D u v) (fun _ => True) T P.η := by
  unfold ratio
  split
  · exact ret_meets trivial h.nonneg h.precision.risk.le
  · exact h.read_cost hd hh u v

theorem coordinate_cost (hd : D ≤ G) (hh : 1 ≤ H) (u v w : V) :
    Meets (coordinate P c H i D u v w) (fun _ => True) (3*T) (3*P.η) := by
  unfold coordinate
  rw [show 3*T = T+(T+T) by ring, show 3*P.η = P.η+(P.η+P.η) by ring]
  have hη := h.precision.risk.le
  apply (h.ratio_cost hd hh u v).seq (add_nonneg hη hη)
  intro s _
  apply (h.ratio_cost hd hh u w).seq hη
  intro t _
  exact (h.ratio_cost hd hh v w).send (fun _ _ => trivial)

end PathPrinting.Electrical.Tuned
