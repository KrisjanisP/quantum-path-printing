module

public import PathPrinting.GraphDeletion
public import PathPrinting.Intervals

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*}

def near (G : SimpleGraph V) (x : V) (b : ℕ) (y : V) : Prop :=
  G.Reachable x y ∧ G.dist x y ≤ b

def vertices [Fintype V] (G : SimpleGraph V) (x : V) (b : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (near G x b)

def incident [Fintype V] (G : SimpleGraph V) (x : V) (b : ℕ) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => ∃ v ∈ e.val, near G x b v)

theorem mem_vertices [Fintype V] (G : SimpleGraph V) (x : V) (b : ℕ) (v : V) :
    v ∈ vertices G x b ↔ near G x b v := by
  classical
  simp [vertices]

theorem mem_incident [Fintype V] (G : SimpleGraph V) (x : V) (b : ℕ)
    (e : G.edgeSet) :
    e ∈ incident G x b ↔ ∃ v ∈ e.val, near G x b v := by
  classical
  simp [incident]

private theorem near_step {G : SimpleGraph V} {x u v : V} {b : ℕ}
    (h : near G x b u) (huv : G.Adj u v) : near G x (b + 1) v := by
  have hd : G.dist u v ≤ 1 := by
    simpa using (SimpleGraph.dist_le (huv.toWalk))
  exact ⟨h.1.trans huv.reachable, by
    have ht := huv.reachable.dist_triangle_right x
    have hb := h.2
    omega⟩

theorem endpoint_near [Fintype V] {G : SimpleGraph V} {x : V} {b : ℕ}
    {e : G.edgeSet} (he : e ∈ incident G x b) {v : V} (hv : v ∈ e.val) :
    near G x (b + 1) v := by
  obtain ⟨u, hu, hn⟩ := (mem_incident G x b e).mp he
  have hex : ∃ a c : V, s(a, c) = e.val := by
    induction e.val using Sym2.ind with
    | _ a c => exact ⟨a, c, rfl⟩
  obtain ⟨a, c, hac⟩ := hex
  have hadj : G.Adj a c := by
    have hh := e.property
    rw [← hac] at hh
    exact hh
  rw [← hac, Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨hn.1, hn.2.trans (Nat.le_succ b)⟩
  · exact near_step hn hadj
  · exact near_step hn hadj.symm
  · exact ⟨hn.1, hn.2.trans (Nat.le_succ b)⟩

theorem incident_card [Fintype V] (G : SimpleGraph V) (x : V) (b : ℕ) :
    (incident G x b).card ≤ (vertices G x (b+1)).card^2 := by
  classical
  obtain ⟨N, hN⟩ := exists_orientation G
  let f : G.edgeSet → V × V := fun e => (N.tail e, N.head e)
  have h := Finset.card_le_card_of_injOn (s := incident G x b)
    (t := (vertices G x (b+1)) ×ˢ (vertices G x (b+1))) f
    (by
      intro e he
      change f e ∈ (vertices G x (b+1)) ×ˢ (vertices G x (b+1))
      simp only [Finset.mem_product, mem_vertices, f]
      constructor <;> apply endpoint_near he
      · rw [← hN e]; exact Sym2.mem_mk_left _ _
      · rw [← hN e]; exact Sym2.mem_mk_right _ _)
    (by
      intro e he d hd hed
      apply Subtype.ext
      rw [← hN e, ← hN d]
      exact congrArg (fun z : V × V => s(z.1, z.2)) hed)
  simpa [Finset.card_product, pow_two] using h

theorem incident_disjoint [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (hp : p.length = G.dist s t) {i j b : ℕ}
    (hij : i+(2*b+3) ≤ j) (hj : j ≤ p.length) :
    Disjoint (incident G (p.getVert i) b) (incident G (p.getVert j) b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e hi he
  obtain ⟨v, hv, _⟩ := (mem_incident G _ _ e).mp hi
  have h1 := endpoint_near hi hv
  have h2 := endpoint_near he hv
  have htri := h2.1.symm.dist_triangle_right (p.getVert i)
  have hcomm : G.dist v (p.getVert j) = G.dist (p.getVert j) v := G.dist_comm
  have hseg := segment_exists p (show i ≤ j by omega) hj
  obtain ⟨w, hw, hwlen⟩ := hseg
  have hdist := length_eq_dist_of_subwalk hp hw
  have hb1 := h1.2
  have hb2 := h2.2
  rw [hwlen] at hdist
  rw [hcomm] at htri
  omega

end PathPrinting.Balls
