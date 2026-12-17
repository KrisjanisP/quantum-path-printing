module

public import PathPrinting.TreeTrial
public import PathPrinting.ContestCheck

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Paid

/-- A fixed list of possibly dependent requirements on the same
draw. The charge cap is paid only once, including for the empty list. -/
theorem all_meet {X E : Type} {p : Paid X} {v : ℕ} {δ : ℝ} {P : E → X → Prop}
    (hp : Bound p v) (s : Finset E)
    (h : ∀ e ∈ s, Meets p (P e) v δ) :
    Meets p (fun x => ∀ e ∈ s, P e x) v (s.card*δ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hp.certain (by simp) (by simp)
  | insert e s he ih =>
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    apply ((h e (by simp)).also hs).weaken _ le_rfl
    · rw [Finset.card_insert_of_notMem he,Nat.cast_succ,add_mul,one_mul,add_comm]
    · simpa only [Finset.forall_mem_insert] using
        (fun x (h : P e x ∧ ∀ i ∈ s, P i x) => h)

variable {V X Y : Type} {G : SimpleGraph V} {x y : V} {a b : Deck V} {J u : ℕ} {p : ℝ}

theorem Extends.sub (h : Extends a b) (G : SimpleGraph V) : a.graph G ≤ b.graph G := by
  intro x y he
  obtain ⟨hxy,hk⟩ := below_adj.mp he
  exact below_adj.mpr ⟨hxy,h.same _ hk ▸ hk.trans_le h.larger⟩

theorem survive {s : Paid X} {old : X → Deck V} (hs : Bound s u)
    (hp : 0 ≤ p) (h : ∀ e ∈ G.edgeSet, Meets s (fun a => e ∈ ((old a).graph G).edgeSet) u p)
    (hn : Near G x y J) : Meets s (fun a => Near ((old a).graph G) x y J) u (J*p) := by
  classical
  obtain ⟨w,hw⟩ := hn
  have he := all_meet (P := fun e a => e ∈ ((old a).graph G).edgeSet)
    hs w.edges.toFinset (fun e he => h e (w.edges_subset_edgeSet (List.mem_toFinset.mp he)))
  apply he.weaken _ le_rfl
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (w.edges.toFinset_card_le.trans (by rwa [Walk.length_edges]))) hp
  · intro a ha
    exact ⟨w.transfer _ (fun e he => ha e (List.mem_toFinset.mpr he)),by rwa [Walk.length_transfer]⟩

def missed [DecidableEq V] (a : Deck V) (w : G.Walk x y) : Finset (Sym2 V) :=
  w.edges.toFinset.filter fun e => a.limit ≤ a.key e

variable [DecidableEq V]

theorem missed_spec {w : G.Walk x y} {e : Sym2 V} :
    e ∈ missed a w ↔ e ∈ w.edges ∧ a.limit ≤ a.key e := by simp [missed]

theorem repaired {w : G.Walk x y} (h : Extends a b)
    (hm : ∀ e ∈ missed a w, e ∈ (b.graph G).edgeSet) :
    ∀ e ∈ w.edges, e ∈ (b.graph G).edgeSet := by
  intro e he
  by_cases hk : a.limit ≤ a.key e
  · exact hm e (missed_spec.mpr ⟨he,hk⟩)
  · apply edgeSet_mono (h.sub G)
    rw [Deck.graph,below,edgeSet_deleteEdges]
    exact ⟨w.edges_subset_edgeSet he,hk⟩

end PathPrinting.Blocks.Kruskal
