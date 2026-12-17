module

public import PathPrinting.CoreBand

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {s t a b : V} {S : Set V}
    {p : G.Walk s t} {i j : ℕ}

def Required (G : SimpleGraph V) (s t x : V) : Prop :=
  ∀ p : G.Walk s t, x ∈ p.support

def Leads (G : SimpleGraph V) (s x y : V) : Prop :=
  ∀ p : G.Walk s y, x ∈ p.support

theorem Passage.required [Finite V] (h : Passage G s t S a b) :
    Required G s t a ∧ Required G s t b := by
  have f := h.entry.meet h.exit h.block.full h.distinct
  refine ⟨fun p => h.entry.touch h.block.full (f p),?_⟩
  intro p
  have ht := h.exit.meet h.entry h.block.full h.distinct.symm p.reverse
  simpa using h.exit.touch h.block.full ht

/-- A compulsory vertex occurring first on one route lies on every
walk to the later vertex, by splicing with the original suffix. -/
theorem Required.leads (h : Required G s t a) (hp : p.IsPath)
    (hi : p.getVert i = a) (hj : p.getVert j = b) (hb : j ≤ p.length)
    (he : i ≤ j) : Leads G s a b := by
  subst a b
  intro q
  rcases he.eq_or_lt with rfl|hlt
  · exact q.end_mem_support
  have hm := h (q.append (p.drop j))
  rw [Walk.mem_support_append_iff] at hm
  exact hm.resolve_right fun h' => hlt.not_ge (final_index hp (he.trans hb) hb h')

theorem Leads.ordered (h : Leads G s a b) (hp : p.IsPath)
    (hi : p.getVert i = a) (hj : p.getVert j = b)
    (hia : i ≤ p.length) (hjb : j ≤ p.length) : i ≤ j := by
  subst a b
  exact initial_index hp hia hjb (h (p.take j))

end PathPrinting.Blocks
