module

public import PathPrinting.MaskCable
public import PathPrinting.MaskBurst
public import PathPrinting.MaskDepth

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {s t x y : V} {S : Set V}
    {key f : Sym2 V → ℕ} {cut : ℕ → ℕ} {l a j w A : ℕ} {r : ℝ}

/-- Only the prefix at the end of each batch needs an interpretation
as a mask. Within a batch the actual injective key is used. -/
structure Batches (G : SimpleGraph V) (f key : Sym2 V → ℕ) (cut : ℕ → ℕ) (l : ℕ) : Prop where
  unique : Set.InjOn key (below G f l).edgeSet
  zero : cut 0 = 0
  compare : ∀ j, ∀ e, key e < cut j ↔ f e < j

variable {p : (tree (below G f l) key).Walk s t}

theorem Batches.at_step (h : Batches G f key cut l) (hp : p.IsPath) (hj : j ≤ l) :
    (below G f j).Reachable s t ↔ ∀ e ∈ p.edges, f e < j := by
  have he : below G f j = below (below G f l) key (cut j) := by
    ext u v
    simp only [below_adj,h.compare]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans_le hj⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,route h.unique hp]
  simp only [h.compare]

variable [Fintype V]

theorem Batches.blocked (h : Batches G f key cut l) (hp : p.IsPath)
    (hs : Block (core G s t) S) (hj : j ≤ l) {e : Sym2 V}
    (he : e ∈ p.edges) (hi : e ∈ inside G S) (hge : j ≤ f e) :
    S ∈ closed G s t (below G f j) := by
  obtain ⟨x,y,hS⟩ := hs.passage
  obtain ⟨q,hq,heq⟩ := block_walk hS ((tree_le _ _).trans (below_le _ _ _)) hp
  exact in_closed.mpr ⟨x,y,hS,fun hr =>
    hge.not_gt ((h.at_step hq hj).mp hr _ ((heq _).mpr ⟨he,hi⟩))⟩

variable [DecidableEq V]

/-- Assign every tree edge the last restoration time in its *block*.
An edge restored early can lie on a long wire that is still cut. -/
theorem Batches.assign (h : Batches G f key cut l) (hp : p.IsPath) :
    ∃ g : Sym2 V → ℕ, ∀ e ∈ p.edges, g e < l ∧
      ∃ S ∈ closed G s t (below G f (g e)), e ∈ inside G S ∧
        ∀ z ∈ p.edges, z ∈ inside G S → f z < g e+1 := by
  classical
  have ht := (tree_le (below G f l) key).trans (below_le _ _ _)
  have hl := (h.at_step hp le_rfl).mp (p.reachable.mono (tree_le _ _))
  have hx (e : Sym2 V) : ∃ j, e ∈ p.edges → j < l ∧
      ∃ S ∈ closed G s t (below G f j), e ∈ inside G S ∧
        ∀ z ∈ p.edges, z ∈ inside G S → f z < j+1 := by
    by_cases he : e ∈ p.edges
    · have hm : e ∈ (core G s t).edgeSet :=
        core_edge.mpr ⟨p.mapLe ht,hp.mapLe ht,by rwa [Walk.edges_mapLe_eq_edges]⟩
      obtain ⟨S,⟨hs,hi⟩,_⟩ := unique_block hm
      let E := p.edges.toFinset ∩ collect (inside G S)
      obtain ⟨u,hu,hmax⟩ := E.exists_max_image f
        ⟨e,mem_inter.mpr ⟨List.mem_toFinset.mpr he,mem_collect.mpr hi⟩⟩
      obtain ⟨hu,hu'⟩ := mem_inter.mp hu
      have hu := List.mem_toFinset.mp hu
      exact ⟨f u,fun _ => ⟨hl u hu,S,h.blocked hp hs (hl u hu).le hu (mem_collect.mp hu')
        le_rfl,hi,fun z hz hi => Nat.lt_succ_of_le
          (hmax _ (mem_inter.mpr ⟨List.mem_toFinset.mpr hz,mem_collect.mpr hi⟩))⟩⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose g hg using hx
  exact ⟨g,hg⟩

def width (a w A : ℕ) := 2*a*(3*w+1)*(5*A)

theorem Batches.batch (h : Batches G f key cut l) (hp : p.IsPath)
    (hw : Bounded (core G s t) w) (hr : 1/2 ≤ r)
    (hc : Rods G s t f r A l) (hf : Few G s t f l a)
    (hj : j < l) (hs : ∀ e ∈ p.edges, key e < cut (j+1)) :
    (p.edges.toFinset.filter (fun e => cut j ≤ key e)).card ≤ width a w A := by
  let E := p.edges.toFinset.filter (fun e => cut j ≤ key e)
  have ht := (tree_le (below G f l) key).trans (below_le _ _ _)
  have hl (e) (he : e ∈ p.edges) := (h.compare _ _).mp (hs e he)
  have hn := hf j hj ((h.at_step hp hj).mpr hl)
  have hm (e) (he : e ∈ E) : e ∈ p.edges ∧ j ≤ f e :=
    ⟨List.mem_toFinset.mp (mem_filter.mp he).1,
      le_of_not_gt fun h' => (mem_filter.mp he).2.not_gt ((h.compare _ _).mpr h')⟩
  have he : (1:ℝ)*E.card ≤ (closed G s t (below G f j)).card * (3*w+1:ℕ) * (5*A:ℕ) := by
    apply hc.cost hw ht hp (by norm_num) (by positivity)
    · intro e he
      obtain ⟨he,hj'⟩ := hm e he
      have hmem : e ∈ (core G s t).edgeSet :=
        core_edge.mpr ⟨p.mapLe ht,hp.mapLe ht,by rwa [Walk.edges_mapLe_eq_edges]⟩
      obtain ⟨S,⟨hs,hi⟩,_⟩ := unique_block hmem
      exact ⟨he,S,h.blocked hp hs hj.le he hi hj',hi,fun z hz _ => hl z hz⟩
    · intro F hF hf
      rw [one_mul,Nat.cast_le]
      apply le_trans _ (hF.cleared hr hj hf).2
      apply card_le_card
      intro e he
      obtain ⟨he,hf⟩ := mem_inter.mp he
      exact mem_filter.mpr ⟨hf,(hm e he).2⟩
  rw [one_mul] at he
  refine le_trans ?_ (Nat.mul_le_mul_right (5*A) (Nat.mul_le_mul_right (3*w+1) hn))
  exact_mod_cast he

end PathPrinting.Blocks.Thin
