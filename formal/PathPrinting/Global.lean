module

public import PathPrinting.FirstMark
public import PathPrinting.BallVoltage

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V]

local instance (priority := 10000) classicalEq (α : Type*) : DecidableEq α := Classical.decEq α

omit [Fintype V] in
private lemma restrict_unit {E : Type*} [Fintype E] {N : Flow.Net V E}
    {x y : V} (S : Finset E) (f : E → ℝ) (hf : Flow.UnitFlow N x y f)
    (hz : ∀ e ∈ S, f e = 0) :
    Flow.UnitFlow (Flow.restrictedNet N S) x y (fun e => f e.val) := by
  classical
  intro q
  change (∑ e : {e : E // e ∉ S}, f e.val * Flow.grad N q e.val) = _
  rw [← Flow.restricted_sum S (fun e => f e * Flow.grad N q e)]
  rw [← hf q]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have he' : e ∈ S := by simpa using he
  simp [hz e he']

private lemma restrict_energy {E : Type*} [Fintype E] (S : Finset E) (f : E → ℝ)
    (hz : ∀ e ∈ S, f e = 0) :
    Flow.energy (fun e : {e : E // e ∉ S} => f e.val) = Flow.energy f := by
  classical
  have he : Flow.extendRestricted S (fun e => f e.val) = f := by
    funext e
    by_cases h : e ∈ S <;> simp [Flow.extendRestricted, h, hz e]
  rw [← Flow.extendRestricted_energy, he]

omit [Fintype V] in
private lemma reverse_electric {E : Type*} [Fintype E] {N : Flow.Net V E}
    {x y : V} {f : E → ℝ} (hf : Flow.Electric N x y f) :
    Flow.Electric N y x (fun e => -f e) := by
  constructor
  · intro q
    simp only [neg_mul, Finset.sum_neg_distrib, hf.1 q]
    ring
  · obtain ⟨q, hq⟩ := hf.2
    refine ⟨fun v => -q v, ?_⟩
    funext e
    rw [hq]
    simp only [Flow.grad]
    ring

omit [Fintype V] in
private lemma electric_of_add {E : Type*} [Fintype E] {N : Flow.Net V E}
    {x y z : V} {f g : E → ℝ} (hf : Flow.UnitFlow N x y f)
    (hg : Flow.UnitFlow N y z g) : ∃ h, Flow.Electric N x z h := by
  apply Flow.exists_electric (t := fun e => f e + g e)
  intro q
  simp only [add_mul, Finset.sum_add_distrib, hf q, hg q]
  ring

omit [Fintype V] in
private lemma electric_le {E : Type*} [Fintype E] {N : Flow.Net V E}
    {x y : V} {f g : E → ℝ} (hf : Flow.Electric N x y f)
    (hg : Flow.UnitFlow N x y g) : Flow.energy f ≤ Flow.energy g := by
  have := Flow.residual_identity hf hg
  have := Flow.energy_nonneg (fun e => g e - f e)
  linarith

omit [Fintype V] in
/-- Concatenate two demands while avoiding a common set of edges. The
minimizer in the restricted network obeys the resistance triangle bound;
adding the two input flows directly would introduce a cross term. -/
theorem splice_avoiding {E : Type*} [Fintype E] {N : Flow.Net V E}
    {x y z : V} (S : Finset E) {f g : E → ℝ}
    (hf : Flow.UnitFlow N x y f) (hg : Flow.UnitFlow N y z g)
    (hf0 : ∀ i ∈ S, f i = 0) (hg0 : ∀ i ∈ S, g i = 0) :
    ∃ h, Flow.UnitFlow N x z h ∧ (∀ i ∈ S, h i = 0) ∧
      Flow.energy h ≤ Flow.energy f + Flow.energy g := by
  have hl := restrict_unit S f hf hf0
  have hr := restrict_unit S g hg hg0
  obtain ⟨L,hL⟩ := Flow.exists_electric hl
  obtain ⟨R,hR⟩ := Flow.exists_electric hr
  obtain ⟨H,hH⟩ := electric_of_add hL.1 hR.1
  refine ⟨Flow.extendRestricted S H, Flow.extendRestricted_unitFlow hH.1,
    fun i hi => by simp [Flow.extendRestricted,hi],?_⟩
  rw [Flow.extendRestricted_energy]
  have ht := Flow.electric_energy_triangle hH hL (reverse_electric hR)
  have he : Flow.energy (fun e => -R e) = Flow.energy R := by simp [Flow.energy]
  rw [he] at ht
  exact ht.trans (add_le_add ((electric_le hL hl).trans_eq (restrict_energy S f hf0))
    ((electric_le hR hr).trans_eq (restrict_energy S g hg0)))

set_option maxHeartbeats 800000 in
private lemma global_edge_subwalk (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {s t a b : V} (p : G.Walk s t) (hp : p.IsPath)
    (H : ∀ e : G.edgeSet, e.val ∈ p.edges → ∀ z, Flow.UnitFlow N s t z →
      z e = 0 → (p.length : ℝ) < Flow.energy z)
    (w : G.Walk a b) (hw : w.IsSubwalk p) (e : G.edgeSet) (he : e.val ∈ w.edges)
    (z : G.edgeSet → ℝ) (hz : Flow.UnitFlow N a b z) (hze : z e = 0) :
    (w.length : ℝ) < Flow.energy z := by
  classical
  obtain ⟨l, r, hsplit⟩ := hw
  have hlpath : l.IsPath := Walk.isPath_of_isSubwalk
    ((Walk.isSubwalk_of_append_left rfl).trans (Walk.isSubwalk_of_append_left hsplit)) hp
  have hrpath : r.IsPath := Walk.isPath_of_isSubwalk (Walk.isSubwalk_of_append_right hsplit) hp
  have htrail : ((l.append w).append r).IsTrail := hsplit ▸ hp.isTrail
  have hdis1 := ((Walk.isTrail_append l w).mp ((Walk.isTrail_append (l.append w) r).mp htrail).1).2.2
  have hdis2 := ((Walk.isTrail_append (l.append w) r).mp htrail).2.2
  have hel : e.val ∉ l.edges := by
    intro h
    exact (List.disjoint_left.mp hdis1) h he
  have her : e.val ∉ r.edges := by
    intro h
    exact (List.disjoint_left.mp hdis2) (by simp [Walk.edges_append, he]) h
  obtain ⟨fl, hfl, hflenergy, hflsupp, _⟩ := exists_path_flow G N hN l hlpath
  obtain ⟨fr, hfr, hfrenergy, hfrsupp, _⟩ := exists_path_flow G N hN r hrpath
  have hflzero : fl e = 0 := by
    by_contra hn
    exact hel ((hflsupp e).mp hn)
  have hfrzero : fr e = 0 := by
    by_contra hn
    exact her ((hfrsupp e).mp hn)
  let S : Finset G.edgeSet := {e}
  obtain ⟨A,hA,hA0,hAenergy⟩ := splice_avoiding S hfl hz
    (by simpa [S] using hflzero) (by simpa [S] using hze)
  obtain ⟨B,hB,hB0,hBenergy⟩ := splice_avoiding S hA hfr hA0 (by simpa [S] using hfrzero)
  have hep : e.val ∈ p.edges := by rw [hsplit, Walk.edges_append, Walk.edges_append]; simp [he]
  have hglobal := H e hep B hB (hB0 e (by simp [S]))
  rw [hsplit, Walk.length_append, Walk.length_append] at hglobal
  push_cast at hglobal
  linarith

/-- Strict deletion bounds along the whole path propagate to every subwalk. -/
theorem strict_count_of_global (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (H : ∀ e : G.edgeSet, e.val ∈ p.edges → ∀ z, Flow.UnitFlow N s t z →
      z e = 0 → (p.length : ℝ) < Flow.energy z) :
    StrictHereditaryMarkedCount G N p 1 := by
  classical
  intro a b w hw _
  have hwp : w.IsPath := Walk.isPath_of_isSubwalk hw hp
  obtain ⟨f, hf, henergy⟩ := exists_electric_le_path G N hN w hwp
  refine ⟨f, hf, ?_⟩
  have hall (e : G.edgeSet) (he : e.val ∈ w.edges) :
      ∀ z, Flow.UnitFlow N a b z → z e = 0 → (w.length : ℝ) < Flow.energy z :=
    global_edge_subwalk G N hN p hp H w hw e he
  have hsets : (Finset.univ.filter fun e : G.edgeSet =>
      e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
        z e = 0 → (w.length : ℝ) < Flow.energy z) =
      Finset.univ.filter (fun e : G.edgeSet => e.val ∈ w.edges) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun he => ⟨he, hall e he⟩⟩
  have hcard : (Finset.univ.filter fun e : G.edgeSet => e.val ∈ w.edges).card =
      w.edges.toFinset.card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      simpa using (Finset.mem_filter.mp he).2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      have hb' : b ∈ w.edges := List.mem_toFinset.mp hb
      refine ⟨⟨b, w.edges_subset_edgeSet hb'⟩, ?_, rfl⟩
      simp [hb']
  have hcount : ((Finset.univ.filter fun e : G.edgeSet =>
      e.val ∈ w.edges ∧ ∀ z, Flow.UnitFlow N a b z →
        z e = 0 → (w.length : ℝ) < Flow.energy z).card : ℝ) = w.length := by
    rw [hsets, hcard, List.toFinset_card_of_nodup hwp.isTrail.edges_nodup, Walk.length_edges]
  convert henergy using 1
  · simp
  · convert hcount using 3; ext e; simp

/-- The global strict deletion promise implies a unique shortest path. -/
theorem unique_shortest_of_global (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (H : ∀ e : G.edgeSet, e.val ∈ p.edges → ∀ z, Flow.UnitFlow N s t z →
      z e = 0 → (p.length : ℝ) < Flow.energy z) :
    p.length = G.dist s t ∧ ∀ q : G.Walk s t, q.length = G.dist s t → q = p := by
  exact unique_shortest_of_strictHereditaryMarkedCount G N hN p hp (by norm_num)
    (strict_count_of_global G N hN p hp H)

end PathPrinting.GraphFlow
