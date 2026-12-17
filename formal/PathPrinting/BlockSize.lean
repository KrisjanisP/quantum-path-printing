module

public import PathPrinting.BlockSpan
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G H : SimpleGraph V} {S T : Set V} {x y : V} {w : ℕ}

/-- Edges of the induced subgraph, retaining their original names. -/
def inside (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∀ z ∈ e, z ∈ S}

@[simp] theorem inside_mk : s(x,y) ∈ inside G S ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  simp [inside,Sym2.mem_iff]

theorem inside_mono (h : H ≤ G) (ht : T ⊆ S) : inside H T ⊆ inside G S :=
  fun _ he => ⟨edgeSet_mono h he.1,fun v hv => ht (he.2 v hv)⟩

theorem inside_card (G : SimpleGraph V) (S : Set V) :
    (inside G S).ncard = (G.induce S).edgeSet.ncard := by
  symm
  apply Set.ncard_congr (fun e _ => Sym2.map (Subtype.val : S → V) e)
  · intro e he
    induction e using Sym2.ind with
    | _ a b => exact inside_mk.mpr ⟨he,a.property,b.property⟩
  · exact fun _ _ _ _ he => Sym2.map.injective Subtype.val_injective he
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab,ha,hb⟩ := inside_mk.mp he
      exact ⟨s((⟨a,ha⟩ : S),(⟨b,hb⟩ : S)),hab,rfl⟩

def Joined (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ ⦃x y⦄, x ∈ S → y ∈ S → Link G S x y

theorem Joined.connected (h : Joined G S) : (G.induce S).Connected := by
  let _ : Nonempty S := h.1.to_subtype
  constructor
  intro a b
  obtain ⟨p,hp⟩ := h.2 a.property b.property
  exact ⟨p.induce S hp⟩

theorem Block.joined (h : Block G S) : Joined G S :=
  ⟨h.1.nonempty,fun _ _ => h.2.1.link⟩

/-- On connected sets this is exactly cycle rank at most w. -/
def RankLE (G : SimpleGraph V) (S : Set V) (w : ℕ) : Prop :=
  (inside G S).ncard + 1 ≤ S.ncard + w

def Bounded (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∀ ⦃S⦄, Block G S → RankLE G S w

theorem Joined.size (h : Joined G S) : S.ncard ≤ (inside G S).ncard + 1 := by
  rw [inside_card,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact h.connected.card_vert_le_card_edgeSet_add_one

theorem RankLE.removals [Finite V] (h : RankLE G S w) {F : Set (Sym2 V)}
    (he : F ⊆ inside G S) (hj : Joined (G.deleteEdges F) S) : F.ncard ≤ w := by
  have hr : inside (G.deleteEdges F) S = inside G S \ F := by
    ext e
    simp only [inside,Set.mem_ofPred_eq,edgeSet_deleteEdges,Set.mem_sdiff]
    tauto
  have ht := hj.size
  rw [hr] at ht
  have := Set.ncard_sdiff_add_ncard_of_subset he
  unfold RankLE at h
  omega

end PathPrinting.Blocks
