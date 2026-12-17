module

public import PathPrinting.Visible
public import PathPrinting.Intersection

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

structure State (Q : CutPlan G) where
  disabled : Finset (Fin Q.L)
  removed : Set (Sym2 V)

def update (σ : Q.Seeds) (v : V) (i : ℕ) (s : Q.State) : Q.State := by
  classical
  let D := s.disabled ∪ Finset.univ.filter fun j =>
    (Q.N:ℝ)^16 < hits (Q.visible s.removed v) (Q.bucket (i+1)) (σ j)
  exact ⟨D,s.removed ∪ Q.cuts σ (i+1) D⟩

/-- Canonical state of the branch through v. This is a specification:
computing the visible label set by enumeration is not required of a search. -/
def state (σ : Q.Seeds) (v : V) : ℕ → Q.State
  | 0 => ⟨∅,Q.cuts σ 0 ∅⟩
  | i+1 => Q.update σ v i (state σ v i)

def graph (σ : Q.Seeds) (v : V) (i : ℕ) :=
  G.deleteEdges (Q.state σ v i).removed

lemma graph_step (σ : Q.Seeds) (v : V) (i : ℕ) :
    Q.graph σ v (i+1) ≤ Q.graph σ v i := by
  intro a b h
  simp only [graph,state,update,deleteEdges_adj,Set.mem_union] at h ⊢
  exact ⟨h.1,fun hs => h.2 (.inl hs)⟩

lemma graph_anti (σ : Q.Seeds) (v : V) : Antitone (Q.graph σ v) :=
  antitone_nat_of_succ_le (Q.graph_step σ v)

theorem state_eq (σ : Q.Seeds) {v w : V} (i : ℕ)
    (h : (Q.graph σ v i).Reachable v w) : Q.state σ v i = Q.state σ w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hr := h.mono (Q.graph_step σ v i)
    rw [state,state,← ih hr]
    unfold update
    rw [Q.visible_congr _ hr]

lemma update_piece (hQ : Q.Valid) (σ : Q.Seeds) (v : V) (i : ℕ)
    {a b : V} (p : G.Walk a b) (hp : p.IsSubwalk Q.route)
    (hs : ∀ z, z ∈ p.support ↔ z ∈ Q.route.support ∧ (Q.graph σ v i).Reachable v z) :
    Q.state σ v (i+1) =
      let s := Q.state σ v i
      let D := Q.disable σ i p s.disabled
      ⟨D,s.removed ∪ Q.cuts σ (i+1) D⟩ := by
  rw [state,update,Q.visible_eq hQ _ v p hp hs]
  rfl

/-- At every anchor on the route the canonical state is realized by a
surviving interval containing exactly the route vertices in the component.
The child in the induction is cut out of that very parent interval. -/
theorem realized (hQ : Q.Valid) (σ : Q.Seeds) (hr : Q.rootOK σ)
    (v : V) (hv : v ∈ Q.route.support) (i : ℕ) (hi : i ≤ Q.m) :
    ∃ (a b : V) (p : G.Walk a b), p.IsSubwalk Q.route ∧
      Q.Piece σ i (Q.state σ v i).disabled (Q.state σ v i).removed p ∧
      ∀ z, z ∈ p.support ↔ z ∈ Q.route.support ∧ (Q.graph σ v i).Reachable v z := by
  induction i with
  | zero =>
    refine ⟨_,_,Q.route,Q.route.isSubwalk_rfl,.root hr,?_⟩
    let w := Q.route.toDeleteEdges (Q.cuts σ 0 ∅)
      ((reachable_deleteEdges_iff_path_avoids hQ.forest _ hQ.path _).mp hr)
    intro z
    refine ⟨fun hz => ⟨hz,?_⟩,fun h => h.1⟩
    have hvw : v ∈ w.support := by simpa [w] using hv
    have hzw : z ∈ w.support := by simpa [w] using hz
    exact Walk.reachable_of_mem_support hvw hzw
  | succ i ih =>
    obtain ⟨a,b,p,hp,hpc,hps⟩ := ih (by omega)
    have hvp : v ∈ p.support := (hps v).mpr ⟨hv,Reachable.rfl⟩
    obtain ⟨x,y,w,hw,hreach,hws⟩ := intersection hQ.forest p
      (Walk.isPath_of_isSubwalk hp hQ.path) v hvp (Q.state σ v (i+1)).removed
    refine ⟨x,y,w,hw.trans hp,?_,?_⟩
    · rw [Q.update_piece hQ σ v i p hp hps] at hreach ⊢
      exact .child hpc hi hw hreach
    · intro z
      rw [hws,hps]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.mono (Q.graph_step σ v i)⟩,h.2⟩⟩

end PathPrinting.Forest.CutPlan
