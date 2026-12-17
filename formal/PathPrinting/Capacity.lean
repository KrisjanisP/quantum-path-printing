module

public import PathPrinting.Layout
public import PathPrinting.GraphFlow

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open SimpleGraph
open scoped PathPrinting.GraphFlow

variable {V : Type} [Fintype V] {G K : SimpleGraph V}

noncomputable def ports (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : G.edgeSet => v ∈ e.val).card

theorem inc_le_ports (hKG : K ≤ G) (N : Flow.Net V K.edgeSet)
    (hor : GraphFlow.IsOrientation K N) (v : V) : Layout.inc N v ≤ ports G v := by
  classical
  unfold Layout.inc ports
  apply Finset.card_le_card_of_injOn
    (fun p : K.edgeSet × Bool => (⟨p.1.val, (edgeSet_subset_edgeSet.mpr hKG) p.1.property⟩ : G.edgeSet))
  · intro ⟨e, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hor e, Sym2.mem_iff]
    cases b <;> simp [Layout.endpoint] at hp <;> simp [hp]
  · intro ⟨e, b⟩ hp ⟨f, c⟩ hq heq
    have hef : e = f := Subtype.ext (congrArg (fun x : G.edgeSet => x.val) heq)
    subst f
    have hn : N.tail e ≠ N.head e := by
      intro h
      have ha : K.Adj (N.tail e) (N.head e) := (mem_edgeSet K).mp (hor e ▸ e.property)
      exact ha.ne h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    cases b <;> cases c <;> simp_all [Layout.endpoint]

theorem ports_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ports G v = G.degree v := by
  classical
  have h : ports G v = (G.incidenceFinset v).card := by
    unfold ports
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      rw [incidenceFinset_eq_filter]
      simp only [Finset.mem_filter, mem_edgeFinset]
      exact ⟨e.property, (Finset.mem_filter.mp he).2⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro e he
      rw [incidenceFinset_eq_filter] at he
      have he' := Finset.mem_filter.mp he
      refine ⟨⟨e, ?_⟩, ?_, rfl⟩
      · simpa using he'.1
      · simpa using he'.2
  rw [h, card_incidenceFinset_eq_degree]

theorem ports_le (G : SimpleGraph V) (v : V) : ports G v ≤ Fintype.card V := by
  classical
  rw [ports_eq_degree]
  exact Nat.le_of_lt (degree_lt_card_verts v)

end PathPrinting.Forest
