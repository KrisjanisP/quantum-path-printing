module

public import PathPrinting.GraphFlow
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open SimpleGraph

variable {V : Type*} [Fintype V]

attribute [local instance] Classical.propDecidable

/-- Every nonempty contiguous subwalk has enough path-length marks. -/
def HereditaryMarkedCount (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    {x y : V} (p : G.Walk x y) (β : ℝ) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
    ∃ F : G.edgeSet → ℝ, Flow.Electric N a b F ∧
      β * Flow.energy F ≤
        ((Finset.univ.filter fun e : G.edgeSet =>
          e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
            z e = 0 → (w.length : ℝ) ≤ Flow.energy z).card : ℝ)

/-- A combinatorial witness for each nonempty subwalk. -/
def HereditaryAvoidance (G : SimpleGraph V) {x y : V} (p : G.Walk x y) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
    ∃ e ∈ w.edges, ∀ q : G.Walk a b, e ∉ q.edges → w.length ≤ q.length

/-- The hereditary count using strict energy marks. -/
def StrictHereditaryMarkedCount (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    {x y : V} (p : G.Walk x y) (β : ℝ) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
    ∃ F : G.edgeSet → ℝ, Flow.Electric N a b F ∧
      β * Flow.energy F ≤
        ((Finset.univ.filter fun e : G.edgeSet =>
          e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
            z e = 0 → (w.length : ℝ) < Flow.energy z).card : ℝ)

/-- Every nonempty subwalk has an edge whose avoidance strictly increases length. -/
def StrictHereditaryAvoidance (G : SimpleGraph V) {x y : V} (p : G.Walk x y) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
    ∃ e ∈ w.edges, ∀ q : G.Walk a b, e ∉ q.edges → w.length < q.length

omit [Fintype V] in
private lemma split_oriented {G : SimpleGraph V} {a b u v : V}
    (w : G.Walk a b) (q : G.Walk a b) (h : G.Adj u v)
    (hs : h.toWalk.IsSubwalk w) (hq : s(u,v) ∈ q.edges)
    (hlen : 2 ≤ w.length) :
    ∃ (c : V) (l : G.Walk a c) (r : G.Walk c b),
      w = l.append r ∧ 0 < l.length ∧ 0 < r.length ∧ c ∈ q.support := by
  obtain ⟨l, r, hw⟩ := hs
  have hl : w.length = l.length + 1 + r.length := by
    rw [hw, Walk.length_append, Walk.length_append, Adj.length_toWalk]
  by_cases hz : l.length = 0
  · refine ⟨v, l.append h.toWalk, r, ?_, ?_, ?_, q.snd_mem_support_of_mem_edges hq⟩
    · exact hw
    · simp [Walk.length_append]
    · omega
  · refine ⟨u, l, h.toWalk.append r, ?_, ?_, ?_, q.fst_mem_support_of_mem_edges hq⟩
    · rw [Walk.append_assoc]
      exact hw
    · omega
    · simp

omit [Fintype V] in
private lemma split_at_edge {G : SimpleGraph V} {a b : V} (w q : G.Walk a b)
    (e : Sym2 V) (he : e ∈ w.edges) (hq : e ∈ q.edges) (hlen : 2 ≤ w.length) :
    ∃ (c : V) (l : G.Walk a c) (r : G.Walk c b),
      w = l.append r ∧ 0 < l.length ∧ 0 < r.length ∧ c ∈ q.support := by
  induction e using Sym2.ind with
  | _ u v =>
    have h := w.adj_of_mem_edges he
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges h).mpr he with hs | hs
    · exact split_oriented w q h hs hq hlen
    · exact split_oriented w q h.symm hs (by simpa [Sym2.eq_swap] using hq) hlen

omit [Fintype V] in
/-- The hereditary avoidance condition forces every subwalk to be geodesic. -/
theorem subwalk_length_le_of_hereditary_avoidance (G : SimpleGraph V)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (H : HereditaryAvoidance G p)
    {a b : V} (w : G.Walk a b) (hw : w.IsSubwalk p) (q : G.Walk a b) :
    w.length ≤ q.length := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing a b w with
  | ind n ih =>
    have hpath : w.IsPath := Walk.isPath_of_isSubwalk hw hp
    by_cases hsmall : w.length ≤ 1
    · by_cases hzero : w.length = 0
      · omega
      · have hab : a ≠ b := by
          intro hab
          subst b
          have := Walk.isPath_iff_nil.mp hpath
          exact hzero this.length_eq_zero
        have hq : q.length ≠ 0 := fun h => hab (Walk.eq_of_length_eq_zero h)
        omega
    · have hpos : 0 < w.length := by omega
      obtain ⟨e, he, havoid⟩ := H w hw hpos
      by_cases hqe : e ∈ q.edges
      · obtain ⟨c, l, r, hwr, hl, hr, hc⟩ := split_at_edge w q e he hqe (by omega)
        have hlen : w.length = l.length + r.length := by rw [hwr, Walk.length_append]
        have hsl : l.IsSubwalk p := (Walk.isSubwalk_of_append_left hwr).trans hw
        have hsr : r.IsSubwalk p := (Walk.isSubwalk_of_append_right hwr).trans hw
        have hleft := ih l.length (by omega) l hsl (q.takeUntil c hc) rfl
        have hright := ih r.length (by omega) r hsr (q.dropUntil c hc) rfl
        have hq : q.length = (q.takeUntil c hc).length + (q.dropUntil c hc).length := by
          calc
            q.length = ((q.takeUntil c hc).append (q.dropUntil c hc)).length :=
              congrArg Walk.length (q.take_spec hc).symm
            _ = _ := Walk.length_append _ _
        omega
      · simpa [hn] using havoid q hqe

/-- The electrical count condition supplies the combinatorial witnesses. -/
theorem hereditaryAvoidance_of_markedCount (G : SimpleGraph V)
    (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) {β : ℝ} (hβ : 0 < β)
    (H : HereditaryMarkedCount G N p β) : HereditaryAvoidance G p := by
  classical
  intro a b w hw hpos
  have hpath : w.IsPath := Walk.isPath_of_isSubwalk hw hp
  have hab : a ≠ b := by
    intro hab
    subst b
    have hn := (Walk.isPath_iff_nil.mp hpath).length_eq_zero
    omega
  obtain ⟨F, hF, hcount⟩ := H w hw hpos
  have hFpos := Flow.energy_pos hF.1 hab
  let marks := Finset.univ.filter fun e : G.edgeSet =>
    e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
      z e = 0 → (w.length : ℝ) ≤ Flow.energy z
  have hcard : 0 < marks.card := by
    have hreal : (0 : ℝ) < marks.card := lt_of_lt_of_le (mul_pos hβ hFpos) hcount
    exact_mod_cast hreal
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
  have he' := (Finset.mem_filter.mp he).2
  refine ⟨e.val, he'.1, ?_⟩
  intro q hq
  obtain ⟨t, ht, hen, hs, _⟩ :=
    exists_path_flow G N hN q.bypass q.bypass_isPath
  have hz : t e = 0 := by
    by_contra hn
    exact hq (q.edges_bypass_subset_edges ((hs e).mp hn))
  have hl := he'.2 t ht hz
  rw [hen] at hl
  have hl' : w.length ≤ q.bypass.length := by exact_mod_cast hl
  exact hl'.trans q.length_bypass_le_length

/-- A simple path satisfying the hereditary electrical count is geodesic. -/
theorem length_eq_dist_of_hereditaryMarkedCount (G : SimpleGraph V)
    (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) {β : ℝ} (hβ : 0 < β)
    (H : HereditaryMarkedCount G N p β) : p.length = G.dist x y := by
  have ha := hereditaryAvoidance_of_markedCount G N hN p hp hβ H
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  apply Nat.le_antisymm
  · rw [← hq]
    exact subwalk_length_le_of_hereditary_avoidance G p hp ha p (Walk.isSubwalk_rfl p) q
  · exact G.dist_le p

/-- Strict electrical marks give strict avoidance witnesses. -/
theorem strictHereditaryAvoidance_of_markedCount (G : SimpleGraph V)
    (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) {β : ℝ} (hβ : 0 < β)
    (H : StrictHereditaryMarkedCount G N p β) : StrictHereditaryAvoidance G p := by
  classical
  intro a b w hw hpos
  have hpath : w.IsPath := Walk.isPath_of_isSubwalk hw hp
  have hab : a ≠ b := by
    intro hab
    subst b
    have hn := (Walk.isPath_iff_nil.mp hpath).length_eq_zero
    omega
  obtain ⟨F, hF, hcount⟩ := H w hw hpos
  have hFpos := Flow.energy_pos hF.1 hab
  let marks := Finset.univ.filter fun e : G.edgeSet =>
    e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
      z e = 0 → (w.length : ℝ) < Flow.energy z
  have hcard : 0 < marks.card := by
    have hreal : (0 : ℝ) < marks.card := lt_of_lt_of_le (mul_pos hβ hFpos) hcount
    exact_mod_cast hreal
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
  have he' := (Finset.mem_filter.mp he).2
  refine ⟨e.val, he'.1, ?_⟩
  intro q hq
  obtain ⟨t, ht, hen, hs, _⟩ :=
    exists_path_flow G N hN q.bypass q.bypass_isPath
  have hz : t e = 0 := by
    by_contra hn
    exact hq (q.edges_bypass_subset_edges ((hs e).mp hn))
  have hl := he'.2 t ht hz
  rw [hen] at hl
  have hl' : w.length < q.bypass.length := by exact_mod_cast hl
  exact hl'.trans_le q.length_bypass_le_length

omit [Fintype V] in
/-- Strict avoidance in particular implies the non-strict condition. -/
theorem hereditaryAvoidance_of_strict (G : SimpleGraph V) {x y : V}
    (p : G.Walk x y) (H : StrictHereditaryAvoidance G p) : HereditaryAvoidance G p := by
  intro a b w hw hpos
  obtain ⟨e, he, hm⟩ := H w hw hpos
  exact ⟨e, he, fun q hq => (hm q hq).le⟩

omit [Fintype V] in
/-- Every no-longer competing walk equals the indicated subwalk. -/
theorem subwalk_eq_of_strictHereditaryAvoidance (G : SimpleGraph V)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (H : StrictHereditaryAvoidance G p)
    {a b : V} (w : G.Walk a b) (hw : w.IsSubwalk p)
    (q : G.Walk a b) (hq : q.length ≤ w.length) : q = w := by
  classical
  have Hweak := hereditaryAvoidance_of_strict G p H
  induction hn : w.length using Nat.strong_induction_on generalizing a b w q with
  | ind n ih =>
    by_cases hsmall : w.length ≤ 1
    · exact Walk.eq_of_length_le_one (by omega) hsmall
    · have hpos : 0 < w.length := by omega
      obtain ⟨e, he, havoid⟩ := H w hw hpos
      have hqe : e ∈ q.edges := by
        by_contra hnot
        have := havoid q hnot
        omega
      obtain ⟨c, l, r, hwr, hl, hr, hc⟩ := split_at_edge w q e he hqe (by omega)
      have hlen : w.length = l.length + r.length := by rw [hwr, Walk.length_append]
      have hsl : l.IsSubwalk p := (Walk.isSubwalk_of_append_left hwr).trans hw
      have hsr : r.IsSubwalk p := (Walk.isSubwalk_of_append_right hwr).trans hw
      have hleft := subwalk_length_le_of_hereditary_avoidance G p hp Hweak l hsl (q.takeUntil c hc)
      have hright := subwalk_length_le_of_hereditary_avoidance G p hp Hweak r hsr (q.dropUntil c hc)
      have hqsum : q.length = (q.takeUntil c hc).length + (q.dropUntil c hc).length := by
        calc
          q.length = ((q.takeUntil c hc).append (q.dropUntil c hc)).length :=
            congrArg Walk.length (q.take_spec hc).symm
          _ = _ := Walk.length_append _ _
      have hle : (q.takeUntil c hc).length ≤ l.length := by omega
      have hre : (q.dropUntil c hc).length ≤ r.length := by omega
      have hleq := ih l.length (by omega) l hsl (q.takeUntil c hc) hle rfl
      have hreq := ih r.length (by omega) r hsr (q.dropUntil c hc) hre rfl
      calc
        q = (q.takeUntil c hc).append (q.dropUntil c hc) := (q.take_spec hc).symm
        _ = l.append r := by rw [hleq, hreq]
        _ = w := hwr.symm

/-- The strict electrical count makes the path the unique shortest walk. -/
theorem unique_shortest_of_strictHereditaryMarkedCount (G : SimpleGraph V)
    (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) {β : ℝ} (hβ : 0 < β)
    (H : StrictHereditaryMarkedCount G N p β) :
    p.length = G.dist x y ∧
      ∀ q : G.Walk x y, q.length = G.dist x y → q = p := by
  have hs := strictHereditaryAvoidance_of_markedCount G N hN p hp hβ H
  have hw := hereditaryAvoidance_of_strict G p hs
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hd : p.length = G.dist x y := by
    apply Nat.le_antisymm
    · rw [← hq]
      exact subwalk_length_le_of_hereditary_avoidance G p hp hw p (Walk.isSubwalk_rfl p) q
    · exact G.dist_le p
  refine ⟨hd, ?_⟩
  intro q hq
  apply subwalk_eq_of_strictHereditaryAvoidance G p hp hs p (Walk.isSubwalk_rfl p) q
  omega

end PathPrinting.GraphFlow
