module

public import PathPrinting.Machine

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {σ : Q.Seeds}
  {r L : ℕ} {C : Q.Calls r L} {ok : V → Stack r L → Prop} {x y u v : V}

theorem Exact.advance (h : C.Exact σ ok) (hQ : Q.Valid) (s : Stack r L)
    (hi : s.length < Q.m) (p : G.Walk x y) (hp : Q.Interval σ s.length p)
    (hok : ok x s) (e : G.Adj u v) (q : G.Walk v y)
    (hw : (Walk.cons e q).IsSubwalk p)
    (he : outside (Q.graph σ x (s.length+1)) s(u,v) = true) :
    C.cross s (Q.stamps σ x (s.length+1)) u = some (u,v) := by
  have hu : u ∈ p.support := hw.support_subset (Walk.cons e q).start_mem_support
  have hreach := ((hp.support u).mp hu).2
  have hy := ((hp.support y).mp p.end_mem_support).2
  have hedge : s(u,v) ∈ p.edges := hw.edges_subset (by simp)
  have hret := retains_edge hQ.forest (G.deleteEdges_le (Q.state σ x s.length).removed)
    p (Walk.isPath_of_isSubwalk hp.sub hQ.path) hy hedge
  have hadj : (Q.graph σ u s.length).Adj u v := by
    rw [← Q.graph_eq σ s.length hreach]
    exact (mem_edgeSet _).mp hret
  have hchild := Q.sibling_graph σ s.length hreach
  have hstamp := Q.sibling_stamps σ s.length hreach
  have hhit := Q.cross_hit σ s.length u v hadj (by rw [← hchild]; exact he)
  rw [← hstamp, Q.marked_stamps σ x le_rfl] at hhit
  have hscan := h.combined s.length hi p hp (s.length+1) (by omega) (by omega)
    (Walk.cons e q) hw
  have hfinish := h.finish s p hp hok u hu (s.length+1) (by omega) (by omega)
  rw [← hstamp] at hfinish
  unfold cross
  rw [Q.marked_stamps σ x le_rfl, hfinish, hscan]
  simp [scan, hhit]

end PathPrinting.Forest.CutPlan.Calls
