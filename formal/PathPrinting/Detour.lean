module

public import PathPrinting.Promise

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open scoped BigOperators
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def defect (f : V → ℝ) : {a b : V} → G.Walk a b → ℝ
  | _, _, .nil => 0
  | _, _, @Walk.cons _ _ u v _ _ w => (f v - f u - 1)^2 + defect f w

private lemma defect_nonneg (f : V → ℝ) {a b : V} (w : G.Walk a b) :
    0 ≤ defect f w := by
  induction w with
  | nil => simp [defect]
  | cons h w ih => exact add_nonneg (sq_nonneg _) ih

private lemma defect_formula (f : V → ℝ) {a b : V} (w : G.Walk a b) :
    defect f w = (w.edges.map (PathEnergy.dropSq f)).sum - 2 * (f b - f a) + w.length := by
  induction w with
  | nil => simp [defect]
  | @cons u v z h w ih =>
    simp only [defect, Walk.edges_cons, List.map_cons, List.sum_cons,
      PathEnergy.dropSq_mk, Walk.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private lemma defect_append (f : V → ℝ) {a b c : V}
    (w : G.Walk a b) (t : G.Walk b c) :
    defect f (w.append t) = defect f w + defect f t := by
  induction w with
  | nil => simp [defect]
  | cons h w ih => simp [Walk.cons_append, defect, ih, add_assoc]

private lemma defect_drop (f : V → ℝ) {a b : V} (w : G.Walk a b)
    (h : defect f w = 0) : f b - f a = w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj w ih =>
    have hn := defect_nonneg f w
    have hs := sq_nonneg (f v - f u - 1)
    have he : defect f w = 0 := by
      simp only [defect] at h
      nlinarith
    have hv : f v - f u = 1 := by
      simp only [defect] at h
      nlinarith
    have ht := ih he
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma dropSq_scale (u : V → ℝ) (c d : ℝ) (e : Sym2 V) :
    PathEnergy.dropSq (fun x => c * (d - u x)) e = c^2 * PathEnergy.dropSq u e := by
  induction e using Sym2.ind with
  | _ x y => simp only [PathEnergy.dropSq_mk]; ring

/-- A tied avoiding path has a unit-slope voltage and every other retained edge is flat. -/
theorem tied_detour_rigidity [Fintype V] (G : SimpleGraph V) {a b : V} (q : G.Walk a b)
    (hq : q.IsPath) (hpos : 0 < q.length) (k : G.edgeSet)
    (hk : k.val ∉ q.edges)
    (hr : ResistanceGE (G.deleteEdges {k.val}) a b (q.length : ℝ)) :
    ∃ f : V → ℝ, f a = 0 ∧ f b = q.length ∧
      (∀ ⦃u v⦄ (w : G.Walk u v), w.IsSubwalk q → f v - f u = w.length) ∧
      (∀ ⦃u v⦄, G.Adj u v → s(u,v) ≠ k.val → s(u,v) ∉ q.edges → f u = f v) := by
  classical
  obtain ⟨u, hu, he⟩ := hr
  let L : ℝ := q.length
  let f : V → ℝ := fun x => L * (u a - u x)
  let H := G.deleteEdges {k.val}
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hpos
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = L := by dsimp [f]; rw [hu]; ring
  have hscale : PathEnergy.energy H f = L^2 * PathEnergy.energy H u := by
    unfold PathEnergy.energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    exact dropSq_scale u L (u a) e
  have htotal : PathEnergy.energy H f ≤ L := by
    rw [hscale]
    have hh := mul_le_mul_of_nonneg_left he (le_of_lt hL)
    dsimp [L, H] at *
    nlinarith
  have hsub : q.edges.toFinset ⊆ H.edgeFinset := by
    intro e heq
    apply SimpleGraph.mem_edgeFinset.mpr
    simp only [H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨q.edges_subset_edgeSet (List.mem_toFinset.mp heq), ?_⟩
    intro heq'
    exact hk (heq' ▸ List.mem_toFinset.mp heq)
  have hqsum : (q.edges.map (PathEnergy.dropSq f)).sum =
      ∑ e ∈ q.edges.toFinset, PathEnergy.dropSq f e := by
    exact (List.sum_toFinset _ hq.isTrail.edges_nodup).symm
  have hle : (∑ e ∈ q.edges.toFinset, PathEnergy.dropSq f e) ≤
      PathEnergy.energy H f := by
    unfold PathEnergy.energy
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ => PathEnergy.dropSq_nonneg f e)
    convert hh using 1
    congr 4
    exact Subsingleton.elim _ _
  have hwalk := PathEnergy.walk_list_bound G f q
  rw [hfa, hfb, hqsum] at hwalk
  have hcost : (∑ e ∈ q.edges.toFinset, PathEnergy.dropSq f e) = L := by
    dsimp [L] at *
    nlinarith
  have hdef : defect f q = 0 := by
    rw [defect_formula, hqsum, hcost, hfa, hfb]
    simp [L]
    ring
  refine ⟨f, hfa, hfb, ?_, ?_⟩
  · intro x y w hw
    obtain ⟨l, r, h⟩ := hw
    have hzero : defect f w = 0 := by
      rw [h, defect_append, defect_append] at hdef
      have hln := defect_nonneg f l
      have hwn := defect_nonneg f w
      have hrn := defect_nonneg f r
      linarith
    exact defect_drop f w hzero
  · intro x y hadj hk' hq'
    have hedge : s(x,y) ∈ H.edgeFinset := by
      apply SimpleGraph.mem_edgeFinset.mpr
      simp [H, SimpleGraph.edgeSet_deleteEdges, hadj, hk']
    have hnmem : s(x,y) ∉ q.edges.toFinset := by simpa using hq'
    have hins : insert s(x,y) q.edges.toFinset ⊆ H.edgeFinset :=
      Finset.insert_subset hedge hsub
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hins
      (fun e _ _ => PathEnergy.dropSq_nonneg f e)
    have hb' : (f x - f y)^2 + L ≤ PathEnergy.energy H f := by
      have hb'' : (f x - f y)^2 + L ≤ ∑ e ∈ H.edgeFinset, PathEnergy.dropSq f e := by
        simpa [Finset.sum_insert hnmem, hcost] using hb
      unfold PathEnergy.energy
      convert hb'' using 1
      congr 4
      exact Subsingleton.elim _ _
    nlinarith [sq_nonneg (f x - f y)]

/-- A walk using neither the deleted edge nor a path edge cannot join two
distinct vertices of the tied path. -/
theorem tied_detour_no_avoiding_walk [Fintype V] (G : SimpleGraph V) {a b : V}
    (q : G.Walk a b) (hq : q.IsPath) (hpos : 0 < q.length)
    (k : G.edgeSet) (hk : k.val ∉ q.edges)
    (hr : ResistanceGE (G.deleteEdges {k.val}) a b (q.length : ℝ))
    {x y : V} (hx : x ∈ q.support) (hy : y ∈ q.support)
    (w : G.Walk x y)
    (havoid : ∀ e ∈ w.edges, e ≠ k.val ∧ e ∉ q.edges) : x = y := by
  classical
  obtain ⟨f, hfa, _, hpath, hflat⟩ := tied_detour_rigidity G q hq hpos k hk hr
  have heq : f x = f y := by
    clear hx hy
    induction w with
    | nil => rfl
    | @cons u v z hadj w ih =>
      have hh := havoid s(u,v) (by simp)
      have huv := hflat hadj hh.1 hh.2
      have hvz := ih (by
        intro e he
        exact havoid e (by simp [he]))
      exact huv.trans hvz
  have hx' := hpath (q.takeUntil x hx) (q.isSubwalk_takeUntil hx)
  have hy' := hpath (q.takeUntil y hy) (q.isSubwalk_takeUntil hy)
  have hlen : (q.takeUntil x hx).length = (q.takeUntil y hy).length := by
    have hreal : ((q.takeUntil x hx).length : ℝ) = (q.takeUntil y hy).length := by
      linarith
    exact_mod_cast hreal
  calc
    x = q.getVert (q.takeUntil x hx).length := (q.getVert_length_takeUntil hx).symm
    _ = q.getVert (q.takeUntil y hy).length := by rw [hlen]
    _ = y := q.getVert_length_takeUntil hy

end PathPrinting.GraphFlow
