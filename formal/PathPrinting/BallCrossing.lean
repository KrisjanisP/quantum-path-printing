module

public import PathPrinting.BallProfiles
public import PathPrinting.Tables

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t x y z u v : V}
  {p : G.Walk s t} {b A i j k T r : ℕ} {L H η : ℝ} {Z : Finset V}

def coreRadius (b : ℕ) := 2*b+1

/-- A spurious edge can have both ends outside the tested component.
The numerical distance claim applies only once reachability is known. -/
def Far (G : SimpleGraph V) (x z : V) (T : ℕ) (m : ℝ) :=
  ¬ near G x (4*T) z ∧ (G.Reachable x z → m < (G.dist x z : ℝ))

def Hits (G : SimpleGraph V) (x y : V) (Z : Finset V) :=
  ∀ w : G.Walk x y, w.length = G.dist x y → ∃ z ∈ Z, z ∈ w.support

/-- The boundary sets can be chosen after the cut. In particular every
singleton pair used by the printing recursion is covered. -/
structure Divider (p : G.Walk s t) (b A i j : ℕ) (η : ℝ) (Z : Finset V) : Prop where
  nonempty : Z.Nonempty
  card : Z.card ≤ A
  position : ∃ k, i < k ∧ k < j ∧
    η*((j-i : ℕ):ℝ)/2 ≤ ((k-i : ℕ):ℝ) ∧ η*((j-i : ℕ):ℝ)/2 ≤ ((j-k : ℕ):ℝ) ∧
    ∀ z ∈ Z, near G (p.getVert k) (boundaryRadius b) z
  hits : ∀ ⦃u v⦄, near G (p.getVert i) (boundaryRadius b) u →
    near G (p.getVert j) (boundaryRadius b) v → Hits G u v Z

theorem blocked_hits (hp : p.length = G.dist s t) (hij : i ≤ j) (hj : j ≤ p.length)
    (hx : near G (p.getVert i) T x) (hy : near G (p.getVert j) T y)
    (hs : ¬ near G x (4*T) z) (ht : ¬ near G y (4*T) z) (hr : r ≤ T)
    (hL : ((j-i : ℕ):ℝ)+6*T < L) (hd : ResistanceGE (remove G z r) x y L)
    (hu : near G (p.getVert i) T u) (hv : near G (p.getVert j) T v) :
    Hits G u v (vertices G z r) := by
  intro w hw
  by_contra hn
  obtain ⟨N,hN⟩ := exists_orientation G
  obtain ⟨f,hf,he,hf',_⟩ := exists_path_flow G N hN w (w.isPath_of_length_eq_dist hw)
  have hz : ∀ e ∈ incident G z r, f e = 0 := by
    intro e h
    by_contra hne
    obtain ⟨a,ha,haz⟩ := (mem_incident G z r e).mp h
    exact hn ⟨a,(mem_vertices _ _ _ _).mpr haz,
      Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e.val,(hf' e).mp hne,ha⟩)⟩
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨q,hq,_⟩ := hd
    simp at hq
  have hb := bypass_bound hN hxy (hx.symm.trans hu) (hy.symm.trans hv)
    (fun h => hs (h.mono (by omega))) (fun h => ht (h.mono (by omega)))
    (by exact lt_of_le_of_lt (by positivity) hL) hd hf hz
  have hw' : (w.length : ℝ) ≤ ((j-i : ℕ):ℝ)+2*T := by
    exact_mod_cast hw.trans_le (interval_distance hp hij hj hu hv).1.2
  rw [Nat.cast_add] at hb
  linarith

omit [Fintype V] in
private theorem position_bound (hf : Far G x z T (η*H)) (hr : r ≤ T)
    (he : near G x (T+k+r) z) (hm : η*((j-i : ℕ):ℝ) ≤ η*H) :
    0 < k ∧ η*((j-i : ℕ):ℝ)/2 ≤ (k:ℝ) := by
  have h4 : 4*T < G.dist x z :=
    Nat.lt_of_not_ge (fun h => hf.1 ⟨he.1,h⟩)
  have h := he.2
  have hk : (G.dist x z : ℝ) ≤ 2*(k:ℝ) := by
    exact_mod_cast (show G.dist x z ≤ 2*k by omega)
  exact ⟨by omega,by linarith [hf.2 he.1]⟩

/-- A score certificate on the two representatives suffices for *all*
shortest walks and forces an interior index, even if an arbitrary
off-component center was allowed in the candidate pool. -/
theorem divider_of_block (hp : p.length = G.dist s t) (hij : i ≤ j) (hj : j ≤ p.length)
    (hx : near G (p.getVert i) (boundaryRadius b) x)
    (hy : near G (p.getVert j) (boundaryRadius b) y)
    (hs : Far G x z (boundaryRadius b) (η*H))
    (ht : Far G y z (boundaryRadius b) (η*H))
    (hη : 0 ≤ η) (hH : ((j-i : ℕ):ℝ) ≤ H)
    (hc : (vertices G z (4*boundaryRadius b)).card ≤ A)
    (hL : ((j-i : ℕ):ℝ)+6*boundaryRadius b < L)
    (hd : ResistanceGE (remove G z (coreRadius b)) x y L) :
    Divider p b A i j η (vertices G z (coreRadius b)) := by
  have hr : coreRadius b ≤ boundaryRadius b := by unfold coreRadius boundaryRadius; omega
  have hall : ∀ ⦃u v⦄, near G (p.getVert i) (boundaryRadius b) u →
      near G (p.getVert j) (boundaryRadius b) v → Hits G u v (vertices G z (coreRadius b)) :=
    fun _ _ hu hv => blocked_hits hp hij hj hx hy hs.1 ht.1 hr hL hd hu hv
  obtain ⟨w,hw,hl⟩ := segment_exists p hij hj
  obtain ⟨a,ha,ha'⟩ := hall ⟨.rfl,by simp⟩ ⟨.rfl,by simp⟩ w
    (length_eq_dist_of_subwalk hp hw)
  refine ⟨⟨a,ha⟩,(Finset.card_le_card ?_).trans hc,?_,hall⟩
  · intro v hv
    exact (mem_vertices _ _ _ _).mpr (((mem_vertices _ _ _ _).mp hv).mono (by omega))
  obtain ⟨m,rfl,hm⟩ := Walk.mem_support_iff_exists_getVert.mp ha'
  rw [segment_vertex p hp hij hj w hw rfl rfl hm] at ha
  let k := i+m
  have hik : i ≤ k := by unfold k; omega
  have hkj : k ≤ j := by unfold k; omega
  have hz : near G z (coreRadius b) (p.getVert k) := (mem_vertices _ _ _ _).mp ha
  have hseg (a c : ℕ) (hac : a ≤ c) (hc : c ≤ p.length) :
      near G (p.getVert a) (c-a) (p.getVert c) := by
    obtain ⟨q,_,h⟩ := segment_exists p hac hc
    exact ⟨q.reachable,(SimpleGraph.dist_le q).trans_eq h⟩
  have hscale := mul_le_mul_of_nonneg_left hH hη
  obtain ⟨hl',hleft⟩ := position_bound hs hr
    ((hx.symm.trans (hseg i k hik (hkj.trans hj))).trans hz.symm) hscale
  obtain ⟨hr',hright⟩ := position_bound ht hr
    ((hy.symm.trans (hseg k j hkj hj).symm).trans hz.symm) hscale
  refine ⟨k,by omega,by omega,hleft,hright,?_⟩
  intro v hv
  exact (hz.symm.trans ((mem_vertices _ _ _ _).mp hv)).mono
    (by unfold coreRadius boundaryRadius; omega)

omit [Fintype V] in
/-- The exact equality needed by a recursive distance table. -/
theorem Divider.table (h : Divider p b A i j η Z)
    (hu : near G (p.getVert i) (boundaryRadius b) u)
    (hv : near G (p.getVert j) (boundaryRadius b) v) :
    G.dist u v = Z.inf' h.nonempty (fun z => G.dist u z + G.dist z v) ∧
      ∃ z ∈ Z, G.dist u v = G.dist u z + G.dist z v := by
  obtain ⟨k,_,_,_,_,hz⟩ := h.position
  have reach (a c : ℕ) : G.Reachable (p.getVert a) (p.getVert c) :=
    (p.take a).reachable.symm.trans (p.take c).reachable
  obtain ⟨w,hw⟩ := ((hu.1.symm.trans (reach i j)).trans hv.1).exists_walk_length_eq_dist
  obtain ⟨a,ha,ha'⟩ := h.hits hu hv w hw
  refine ⟨Tables.min_plus Z h.nonempty ?_ w hw a ha ha',
    a,ha,Tables.distance_eq_via_support w hw ha'⟩
  intro z hZ
  exact ⟨(hu.1.symm.trans (reach i k)).trans (hz z hZ).1,
    ((hz z hZ).1.symm.trans (reach k j)).trans hv.1⟩

end PathPrinting.Balls
