module

public import PathPrinting.Machine
public import PathPrinting.Leaf

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {x y : V}

theorem root_interval (hQ : Q.Valid) (hr : Q.rootOK σ) :
    Q.Interval σ 0 Q.route := by
  classical
  refine ⟨Q.route.isSubwalk_rfl, ?_⟩
  let w := Q.route.toDeleteEdges (Q.cuts σ 0 ∅)
    ((reachable_deleteEdges_iff_path_avoids hQ.forest _ hQ.path _).mp hr)
  intro z
  refine ⟨fun hz => ⟨hz, ?_⟩, fun h => h.1⟩
  have hz' : z ∈ w.support := by simpa [w] using hz
  exact Walk.reachable_of_mem_support w.start_mem_support hz'

theorem Interval.terminal {i : ℕ} {p : G.Walk x y}
    (h : Q.Interval σ i p) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hs : Q.Safe σ) (hi : i = Q.m) (hm : Q.h Q.m = 1) :
    x = y ∧ p.support.tail = [] := by
  obtain ⟨a, b, w, _, hw, _⟩ :=
    Q.realized hQ σ hr x ((h.support x).mp p.start_mem_support).1 i hi.le
  have hg : Q.graph σ x i = ⊥ := (Q.leaf hs hw (by simpa [hi] using hm)).1
  have hxy : x = y := reachable_bot.mp (hg ▸ ((h.support y).mp p.end_mem_support).2)
  subst y
  have hp : p.IsPath := Walk.isPath_of_isSubwalk h.sub hQ.path
  have he : p = Walk.nil :=
    Subtype.mk.inj (hQ.forest.subsingleton_path x x |>.elim ⟨p, hp⟩ ⟨_, by simp⟩)
  simp [he]

theorem Interval.endpoint {i : ℕ} {p : G.Walk x y}
    (h : Q.Interval σ i p) (hQ : Q.Valid) {z : V} (hz : z ∈ p.support)
    (q : G.Walk z Q.target) (hq : q.IsPath) :
    lastOf Q.target (scan (outside (Q.graph σ z i)) q) = y := by
  have hz' := ((h.support z).mp hz).2
  rw [← Q.graph_eq σ i hz']
  exact Forest.endpoint hQ.forest (G.deleteEdges_le _) Q.route hQ.path p h.sub h.support z hz q hq

end PathPrinting.Forest.CutPlan
