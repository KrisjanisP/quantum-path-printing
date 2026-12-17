module

public import PathPrinting.Substitution
public import PathPrinting.WitnessMap
public import PathPrinting.Extend
public import PathPrinting.Arms
public import PathPrinting.Series

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y u v : V} {μ : ℝ}

/-- Follow the old witness to the last meeting before the severed edge,
then extend over the bridges of the surviving arm. -/
theorem left_arm (p q : G.Walk x y) (hp : Witness p μ)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hq : q.length = G.dist x y)
    {t : ℕ} (ht : t < q.length) :
    ∃ w : (G.deleteEdges {stepEdge q t}).Walk x (q.getVert t),
      w.length = t ∧ Witness w μ := by
  let D := G.deleteEdges {stepEdge q t}
  have hDG : D ≤ G := G.deleteEdges_le _
  have aux (j : ℕ) (hj : j ≤ t)
      (hnew : ∀ i, j < i → i ≤ t → p.getVert i ≠ q.getVert i) :
      ∃ w : D.Walk x (q.getVert j), w.length = j ∧ DenseMarks w μ := by
    induction j with
    | zero =>
      rw [Walk.getVert_zero]
      exact ⟨.nil, rfl, DenseMarks.nil D x μ⟩
    | succ k ih =>
      by_cases he : p.getVert (k+1) = q.getVert (k+1)
      · rw [← he]
        have hle : k+1 ≤ p.length := by have := hp.1; omega
        have hlen : (p.take (k+1)).length = k+1 := by simp [Nat.min_eq_left hle]
        have ha := short_avoids q hq ht le_rfl (p.take (k+1)) (hlen.trans_le hj)
        have hsub := hp.2.subwalk _ (p.isSubwalk_take (k+1))
        refine ⟨_, ?_, hsub.toDeleteEdge _ ha⟩
        rw [← Walk.length_mapLe hDG]
        simpa [D, hDG] using hlen
      · have hk : ∀ i, k < i → i ≤ t → p.getVert i ≠ q.getVert i := by
          intro i hi hit
          rcases Nat.eq_or_lt_of_le hi with rfl | hi'
          · exact he
          · exact hnew _ hi' hit
        obtain ⟨w,hlen,hw⟩ := ih (by omega) hk
        have hkt : k < q.length := by omega
        have hadj : D.Adj (q.getVert k) (q.getVert (k+1)) := by
          apply deleteEdges_adj.mpr
          exact ⟨q.adj_getVert_succ hkt, fun h =>
            (show k ≠ t by omega) (same_step q q hq hq hkt ht h).1⟩
        have hbridge := (arm_bridge p q hp hμ hq (by omega : k < t) ht hk).symm
        have ha : s(q.getVert (k+1),q.getVert k) ∉ w.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
          exact short_avoids q hq hkt hDG w hlen.le
        have hrev : DenseMarks (Walk.cons hadj.symm w.reverse) μ :=
          hw.reverse.cons_of_count hμ' hadj.symm ha
            (fun _ z _ hz => bridge_marks hadj.symm hbridge z hz)
        exact ⟨_, by simp [hlen], hrev.reverse⟩
  obtain ⟨w,hlen,hw⟩ := aux t le_rfl (fun _ _ _ => by omega)
  exact ⟨w,hlen,shortest_in_subgraph hDG w (hlen.trans (prefix_dist q hq ht.le).symm),hw⟩

/-- Reversal uses the same deleted undirected edge. -/
theorem right_arm (p q : G.Walk x y) (hp : Witness p μ)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hq : q.length = G.dist x y)
    {t : ℕ} (ht : t < q.length) :
    ∃ w : (G.deleteEdges {stepEdge q t}).Walk (q.getVert (t+1)) y,
      w.length = q.length-(t+1) ∧ Witness w μ := by
  let j := q.length-(t+1)
  have hj : j < q.reverse.length := by rw [Walk.length_reverse]; unfold j; omega
  have hqr : q.reverse.length = G.dist y x := by rw [Walk.length_reverse, hq, dist_comm]
  have he : stepEdge q.reverse j = stepEdge q t := by
    rw [stepEdge, Walk.getVert_reverse, Walk.getVert_reverse,
      show q.length-j = t+1 by unfold j; omega,
      show q.length-(j+1) = t by unfold j; omega, Sym2.eq_swap]
    rfl
  have hv : q.reverse.getVert j = q.getVert (t+1) := by
    rw [Walk.getVert_reverse, show q.length-j = t+1 by unfold j; omega]
  have h := left_arm p.reverse q.reverse hp.reverse hμ hμ' hqr hj
  rw [he,hv] at h
  obtain ⟨w,hlen,hw⟩ := h
  exact ⟨w.reverse, by rw [Walk.length_reverse, hlen], hw.reverse⟩

/-- Changing the split path, including a split at the first or last edge.
Both returned witnesses live in the actual edge-deleted graph. -/
theorem change_split (p q : G.Walk x y) (hp : Witness p μ) (hμ : 0 < μ) (hμ' : μ ≤ 1)
    (hq : q.length = G.dist x y) (h : G.Adj u v) (hs : h.toWalk.IsSubwalk q) :
    ∃ (l : (G.deleteEdges {s(u,v)}).Walk x u) (r : (G.deleteEdges {s(u,v)}).Walk v y),
      Witness l μ ∧ Witness r μ ∧ l.length + 1 + r.length = p.length ∧
      ((l.mapLe (G.deleteEdges_le _)).append (Walk.cons h (r.mapLe (G.deleteEdges_le _)))).IsPath := by
  obtain ⟨i,j,hij,hj,hi',hj',hlen⟩ := subwalk_indices q h.toWalk hs
  rw [Adj.length_toWalk] at hlen
  have hji : j = i+1 := by omega
  subst j
  have he : stepEdge q i = s(u,v) := by rw [stepEdge,hi',hj']
  have left := left_arm p q hp hμ hμ' hq (t := i) hj
  have right := right_arm p q hp hμ hμ' hq (t := i) hj
  rw [he,hi'] at left
  rw [he,hj'] at right
  obtain ⟨l,hl,hwl⟩ := left
  obtain ⟨r,hr,hwr⟩ := right
  have ht : l.length + 1 + r.length = p.length := by have := hp.1; omega
  refine ⟨l,r,hwl,hwr,ht,Walk.isPath_of_length_eq_dist _ ?_⟩
  rw [Walk.length_append, Walk.length_cons, Walk.length_mapLe, Walk.length_mapLe]
  have := hp.1
  omega

/-- The two new witnesses replace the old interval on any specified
ambient optimum containing it, with exactly the same outside walks. -/
theorem change_split_on_optimum {D : SimpleGraph V} (hDG : D ≤ G)
    {s t : V} (o : G.Walk s t) (ho : o.length = G.dist s t)
    (p q : D.Walk x y) (hp : Witness p μ) (hμ : 0 < μ) (hμ' : μ ≤ 1)
    (hpo : (p.mapLe hDG).IsSubwalk o)
    (hq : q.length = D.dist x y) (h : D.Adj u v) (hs : h.toWalk.IsSubwalk q) :
    ∃ (l : (D.deleteEdges {s(u,v)}).Walk x u) (r : (D.deleteEdges {s(u,v)}).Walk v y)
      (a : G.Walk s x) (b : G.Walk y t),
      Witness l μ ∧ Witness r μ ∧ l.length + 1 + r.length = p.length ∧
      o = (a.append (p.mapLe hDG)).append b ∧
      let joined := (l.mapLe (D.deleteEdges_le _)).append (Walk.cons h (r.mapLe (D.deleteEdges_le _)))
      ((a.append (joined.mapLe hDG)).append b).length = G.dist s t ∧
      ((a.append (joined.mapLe hDG)).append b).IsPath := by
  obtain ⟨l,r,hl,hr,hlen,_⟩ := change_split p q hp hμ hμ' hq h hs
  let joined := (l.mapLe (D.deleteEdges_le _)).append (Walk.cons h (r.mapLe (D.deleteEdges_le _)))
  have he : joined.length = p.length := by
    simp only [joined, Walk.length_append, Walk.length_mapLe, Walk.length_cons]
    omega
  obtain ⟨a,b,ha,hb,hc⟩ := substitute_optimum hDG o ho p joined hpo he
  exact ⟨l,r,a,b,hl,hr,hlen,ha,hb,hc⟩

end PathPrinting.GraphFlow
