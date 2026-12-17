module

public import PathPrinting.MaskWire
public import PathPrinting.MaskRemain

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset

def collect {I : Type} [Finite I] (s : Set I) := s.toFinite.toFinset

@[simp] theorem mem_collect {I : Type} [Finite I] {s : Set I} {x : I} :
    x ∈ collect s ↔ x ∈ s := s.toFinite.mem_toFinset

theorem size_collect {I : Type} [Finite I] (s : Set I) : (collect s).card = s.ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
    {S : Set V} {f : Sym2 V → ℕ} {j : ℕ}

def sites (G : SimpleGraph V) (s t : V) := collect {S | Block (core G s t) S}

def closed (G : SimpleGraph V) (s t : V) (D : SimpleGraph V) :=
  collect {S | ∃ x y, Passage G s t S x y ∧ ¬ D.Reachable x y}

theorem in_closed : S ∈ closed G s t D ↔ ∃ x y, Passage G s t S x y ∧ ¬ D.Reachable x y :=
  mem_collect

theorem closed_block (h : S ∈ closed G s t D) : Block (core G s t) S := by
  obtain ⟨_,_,h,_⟩ := in_closed.mp h
  exact h.block

/-- Every failed block can be charged to a different edge of any
set which intersects the interior edge set of all those blocks. -/
theorem charge {U : Finset (Set V)} {E : Finset (Sym2 V)}
    (hu : ∀ S ∈ U, Block (core G s t) S)
    (he : ∀ S ∈ U, ∃ e ∈ E, e ∈ inside G S) : U.card ≤ E.card := by
  have hit (S : ↥U) : ∃ e : ↥E, e.val ∈ inside G S.val := by
    obtain ⟨e,he,h⟩ := he _ S.property
    exact ⟨⟨e,he⟩,h⟩
  choose g hg using hit
  have hinj : Function.Injective g := by
    intro S T h
    have hS := hg S
    rw [h] at hS
    have joint (e : Sym2 V) (hs : e ∈ inside G S.val) (ht : e ∈ inside G T.val) :
        (S.val ∩ T.val).Nontrivial := by
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨huv,hu,hv⟩ := inside_mk.mp hs
        obtain ⟨_,hu',hv'⟩ := inside_mk.mp ht
        exact ⟨u,⟨hu,hu'⟩,v,⟨hv,hv'⟩,huv.ne⟩
    exact Subtype.ext ((hu _ S.property).unique (hu _ T.property) (joint _ hS (hg T)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj

theorem sites_bound (G : SimpleGraph V) (s t : V) :
    (sites G s t).card ≤ Fintype.card V := by
  classical
  by_cases hr : G.Reachable s t
  · obtain ⟨q,hq⟩ := hr.exists_isPath
    apply le_trans _ (q.edges.toFinset_card_le.trans ((Walk.length_edges q).trans_le hq.length_lt.le))
    apply charge (s := s) (t := t) (fun _ h => mem_collect.mp h)
    intro S h
    obtain ⟨x,y,hS⟩ := (show Block (core G s t) S from mem_collect.mp h).passage
    obtain ⟨u,hu,he⟩ := block_walk hS le_rfl hq
    obtain ⟨e,he'⟩ := u.edges.exists_mem_of_ne_nil
      (fun h => hS.distinct (hu.nil_iff_eq.mp (Walk.edges_eq_nil.mp h)))
    exact ⟨e,List.mem_toFinset.mpr ((he e).mp he').1,((he e).mp he').2⟩
  · have h0 : sites G s t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S h
      have hS : Block (core G s t) S := mem_collect.mp h
      obtain ⟨v,hv,_,_,_⟩ := hS.1
      obtain ⟨q,_⟩ := hS.onRoute hv
      exact hr q.reachable
    simp [h0]

theorem charge_path [DecidableEq V] {q : G.Walk s t} (hq : q.IsPath) :
    (closed G s t (below G f j)).card ≤ (pending f j q.edges.toFinset).card := by
  apply charge (G := G) (s := s) (t := t) (fun _ h => closed_block h)
  intro S hs
  obtain ⟨x,y,hS,hn⟩ := in_closed.mp hs
  obtain ⟨u,_,he⟩ := block_walk hS le_rfl hq
  by_contra! h
  apply hn
  refine (u.transfer _ (before u le_rfl ?_)).reachable
  intro e hm
  obtain ⟨h₁,h₂⟩ := (he e).mp hm
  exact lt_of_not_ge (fun hj => h _ (mem_filter.mpr ⟨List.mem_toFinset.mpr h₁,hj⟩) h₂)

end PathPrinting.Blocks.Thin
