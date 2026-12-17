module

public import PathPrinting.BallSets
public import PathPrinting.Global
public import PathPrinting.Promise
public import PathPrinting.MarkedMass

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} {G : SimpleGraph V} {s t x y z : V}
  {i j k T b r : ℕ} {p : G.Walk s t}

theorem near.symm (h : near G x r y) : near G y r x :=
  ⟨h.1.symm,G.dist_comm.trans_le h.2⟩

theorem near.trans (h : near G x r y) (h' : near G y b z) : near G x (r+b) z :=
  ⟨h.1.trans h'.1,(h.1.dist_triangle_left _).trans (Nat.add_le_add h.2 h'.2)⟩

theorem near.mono (h : near G x r y) (hr : r ≤ b) : near G x b y :=
  ⟨h.1,h.2.trans hr⟩

theorem suffix_dist (p : G.Walk s t) (hp : p.length = G.dist s t) (i : ℕ) :
    G.dist t (p.getVert i) = p.length-i := by
  have hl := length_eq_dist_of_subwalk hp (p.isSubwalk_drop i)
  rw [G.dist_comm,← hl,Walk.drop_length]

theorem interval_distance (hp : p.length = G.dist s t) (hij : i ≤ j) (hj : j ≤ p.length)
    (hx : near G (p.getVert i) T x) (hy : near G (p.getVert j) T y) :
    near G x (j-i+2*T) y ∧ j-i ≤ G.dist x y + 2*T := by
  obtain ⟨w,hw,hl⟩ := segment_exists p hij hj
  have hd := length_eq_dist_of_subwalk hp hw
  have hm : near G (p.getVert i) (j-i) (p.getVert j) :=
    ⟨w.reachable,hd.symm.trans_le hl.le⟩
  refine ⟨((hx.symm.trans hm).trans hy).mono (by omega),?_⟩
  have hxy := (hx.1.symm.trans hm.1).trans hy.1
  have ha := ((hx.trans (show near G x (G.dist x y) y from ⟨hxy,le_rfl⟩)).trans hy.symm).2
  omega

variable [Fintype V] {N : Flow.Net V G.edgeSet}

/-- Every shortest connector stays in the distance ball about its
starting terminal. It therefore avoids the deleted incidence set. -/
theorem connector (hN : IsOrientation G N) (hx : near G s r x)
    (hfar : ¬ near G s (r+b) z) :
    ∃ f, Flow.UnitFlow N s x f ∧ (∀ e ∈ incident G z b, f e = 0) ∧
      Flow.energy f ≤ (r:ℝ) := by
  obtain ⟨w,hw,hl⟩ := hx.1.exists_path_of_dist
  obtain ⟨f,hf,he,hs,_⟩ := exists_path_flow G N hN w hw
  refine ⟨f,hf,?_,he.trans_le (by exact_mod_cast hl.trans_le hx.2)⟩
  intro e h
  by_contra hn
  obtain ⟨v,hv,hz⟩ := (mem_incident G z b e).mp h
  have hvw : v ∈ w.support :=
    Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e.val,(hs e).mp hn,hv⟩)
  obtain ⟨a,rfl,ha⟩ := Walk.mem_support_iff_exists_getVert.mp hvw
  have hd : near G s r (w.getVert a) :=
    ⟨(w.take a).reachable,(prefix_dist w hl ha).trans_le (ha.trans (hl.trans_le hx.2))⟩
  exact hfar (hd.trans hz.symm)

def remove (G : SimpleGraph V) (z : V) (b : ℕ) :=
  G.deleteEdges (Subtype.val '' (↑(incident G z b) : Set G.edgeSet))

/-- Connect both ends of a proposed bypass to the two tested terminals.
The forbidden ball can also be in a different component. -/
theorem bypass_bound (hN : IsOrientation G N) (hst : s ≠ t)
    (hx : near G s i x) (hy : near G t j y)
    (hs : ¬ near G s (i+b) z) (ht : ¬ near G t (j+b) z)
    {L : ℝ} (hL : 0 < L) (hd : ResistanceGE (remove G z b) s t L)
    {f : G.edgeSet → ℝ} (hf : Flow.UnitFlow N x y f)
    (hz : ∀ e ∈ incident G z b, f e = 0) :
    L ≤ (i:ℝ) + Flow.energy f + j := by
  obtain ⟨a,ha,ha0,hea⟩ := connector hN hx hs
  obtain ⟨d,hd',hd0,hed⟩ := connector hN hy ht
  let S := incident G z b
  obtain ⟨g,hg,hg0,heg⟩ := splice_avoiding S ha hf ha0 hz
  obtain ⟨q,hq,hq0,heq⟩ := splice_avoiding S hg (Flow.unitFlow_reverse hd') hg0
    (fun e he => by simp [hd0 e he])
  have hlo := (resistanceGE_delete_finset_iff G N hN hst hL S).mp hd q hq hq0
  rw [Flow.energy_neg] at heq
  linarith

/-- Work directly with avoiding flows. This includes the case that
the deletion disconnects the terminals. -/
theorem local_flow (hp : p.length = G.dist s t) (hN : IsOrientation G N)
    (hj : j ≤ p.length) (hi : i+T+b < k) (hk : k+T+b < j)
    (hx : near G (p.getVert i) T x) (hy : near G (p.getVert j) T y)
    {L : ℝ} (hL : 0 < L) (hd : ResistanceGE (remove G (p.getVert k) b) s t L)
    {f : G.edgeSet → ℝ} (hf : Flow.UnitFlow N x y f)
    (hz : ∀ e ∈ incident G (p.getVert k) b, f e = 0) :
    L ≤ (i:ℝ) + T + Flow.energy f + (p.length - (j:ℝ) + T) := by
  have hsi : near G s i (p.getVert i) :=
    ⟨(p.take i).reachable,(prefix_dist p hp (by omega)).le⟩
  have htj : near G t (p.length-j) (p.getVert j) := by
    exact ⟨(p.drop j).reachable.symm,(suffix_dist p hp j).le⟩
  have hst : s ≠ t := by
    rintro rfl
    rw [SimpleGraph.dist_self] at hp
    omega
  have h := bypass_bound hN hst (hsi.trans hx) (htj.trans hy)
    (fun h => hi.not_ge ((prefix_dist p hp (by omega)).symm.trans_le h.2))
    (fun h => by have ht := (suffix_dist p hp k).symm.trans_le h.2; omega)
    hL hd hf hz
  simpa only [Nat.cast_add,Nat.cast_sub hj] using h

end PathPrinting.Balls
