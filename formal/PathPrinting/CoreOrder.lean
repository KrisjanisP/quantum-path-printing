module

public import PathPrinting.CoreOutside
public import PathPrinting.BondRank

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} [Finite V] {G : SimpleGraph V} {s t x y a b : V} {S : Set V}
    {w : ℕ}

theorem Passage.split (h : Passage G s t S a b) {p : G.Walk s t} (hp : p.IsPath) :
    ∃ (l : G.Walk s a) (q : G.Walk a b) (r : G.Walk b t),
      p = l.append (q.append r) ∧ (∀ v ∈ l.support, v ∈ S → v = a) ∧
      (∀ v ∈ q.support, v ∈ S) ∧ (∀ v ∈ r.support, v ∈ S → v = b) :=
  h.entry.split h.exit h.block.full h.distinct hp

theorem Passage.vertices (h : Passage G s t S a b) : {v | OnRoute G a b v} = S := by
  ext v
  constructor
  · rintro ⟨p,hp,hv⟩
    exact h.block.full h.entry.1 h.exit.1 hp _ hv
  · intro hv
    obtain ⟨p,hp,hm⟩ := h.block.onRoute hv
    obtain ⟨l,q,r,rfl,hl,_,hr⟩ := h.split hp
    refine ⟨q,hp.of_append_right.of_append_left,?_⟩
    simp only [Walk.mem_support_append_iff] at hm
    rcases hm with hm|hm|hm
    · exact (hl v hm hv).symm ▸ q.start_mem_support
    · exact hm
    · exact (hr v hm hv).symm ▸ q.end_mem_support

/-- More than vertex coverage: every edge internal to the block
belongs to a simple path between its two fixed gates. -/
theorem Passage.edges (h : Passage G s t S a b) :
    (core G a b).edgeSet = inside G S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [inside_mk,← h.vertices]
    rfl

theorem Passage.rank (h : Passage G s t S a b) (hw : Bounded (core G s t) w) :
    (core G a b).edgeSet.ncard + 1 ≤ S.ncard + w := by
  have he : inside (core G s t) S = inside G S := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [inside_mk,inside_mk]
      exact ⟨fun ⟨he,hx,hy⟩ => ⟨he.1,hx,hy⟩,fun ⟨he,hx,hy⟩ =>
        ⟨⟨he,h.block.onRoute hx,h.block.onRoute hy⟩,hx,hy⟩⟩
  rw [h.edges,← he]
  exact hw h.block

end PathPrinting.Blocks
