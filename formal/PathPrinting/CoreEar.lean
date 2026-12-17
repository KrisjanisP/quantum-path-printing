module

public import PathPrinting.CoreTails

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {s t a b c : V}

theorem join_simple {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ v ∈ p.support, v ∈ q.support → v = b) : (p.append q).IsPath := by
  refine (Walk.isPath_append _ _).mpr ⟨hp,hq.tail,List.disjoint_left.mpr ?_⟩
  intro v hv hqv
  have he := h v hv (List.mem_of_mem_tail hqv)
  subst v
  cases q with
  | nil => simp at hqv
  | cons _ q =>
    have hn := hq.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at hn
    exact hn.1 hqv

/-- Extend a path with no internal core vertex in the direction
selected by the disjoint tails. -/
theorem Tails.ear (h : Tails G s t a b) {p : G.Walk a b} (hp : p.IsPath)
    (he : ∀ v ∈ p.support, OnRoute G s t v → v = a ∨ v = b) :
    ∃ q : G.Walk s t, q.IsPath ∧ p.support ⊆ q.support ∧ p.edges ⊆ q.edges := by
  obtain ⟨l,r,hl,hr,hd,hlc,hrc⟩ := h
  have left : (l.append p).IsPath := by
    apply join_simple hl hp
    intro v hv hvp
    rcases he v hvp (hlc v hv) with e|rfl
    · exact e
    · exact (List.disjoint_left.mp hd hv r.start_mem_support).elim
  refine ⟨(l.append p).append r,join_simple left hr ?_,?_,?_⟩
  · intro v hv hvr
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv|hv
    · exact (List.disjoint_left.mp hd hv hvr).elim
    rcases he v hv (hrc v hvr) with rfl|e
    · exact (List.disjoint_left.mp hd l.end_mem_support hvr).elim
    · exact e
  · intro v hv
    simp only [Walk.mem_support_append_iff]
    exact Or.inl (Or.inr hv)
  · intro e he
    simp only [Walk.edges_append,List.mem_append]
    exact Or.inl (Or.inr he)

theorem ear (ha : OnRoute G s t a) (hb : OnRoute G s t b) (hne : a ≠ b)
    {p : G.Walk a b} (hp : p.IsPath)
    (he : ∀ v ∈ p.support, OnRoute G s t v → v = a ∨ v = b) :
    ∃ q : G.Walk s t, q.IsPath ∧ p.support ⊆ q.support ∧ p.edges ⊆ q.edges := by
  rcases disjoint_tails ha hb hne with h|h
  · exact h.ear hp he
  · obtain ⟨q,hq,hs,hd⟩ := h.ear hp.reverse
      (fun v hv hc => (he v (by simpa using hv) hc).symm)
    exact ⟨q,hq,fun _ hv => hs (by simpa using hv),fun _ hv => hd (by simpa using hv)⟩

/-- The terminal core is closed under simple paths in the full graph.
The endpoints need not occur on the same terminal path. -/
theorem on_path {a b : V} (ha : OnRoute G s t a) (hb : OnRoute G s t b)
    {p : G.Walk a b} (hp : p.IsPath) : ∀ v ∈ p.support, OnRoute G s t v := by
  by_cases hab : a = b
  · subst b
    cases p with
    | nil => simpa using ha
    | cons h q =>
      have hn := hp.support_nodup
      rw [Walk.support_cons,List.nodup_cons] at hn
      exact (hn.1 q.end_mem_support).elim
  by_cases he : ∀ v ∈ p.support, OnRoute G s t v → v = a ∨ v = b
  · obtain ⟨q,hq,hs,_⟩ := ear ha hb hab hp he
    exact fun v hv => ⟨q,hq,hs hv⟩
  push Not at he
  obtain ⟨v,hv,hc,hva,hvb⟩ := he
  obtain ⟨l,r,hs⟩ := Walk.mem_support_iff_exists_append.mp hv
  rw [hs] at hp ⊢
  have hl : l.length ≠ 0 := fun h => hva (Walk.length_eq_zero_iff.mp h).eq.symm
  have hr : r.length ≠ 0 := fun h => hvb (Walk.length_eq_zero_iff.mp h).eq
  intro z hz
  rw [Walk.mem_support_append_iff] at hz
  exact hz.elim (on_path ha hc hp.of_append_left z) (on_path hc hb hp.of_append_right z)
termination_by p.length
decreasing_by all_goals rw [hs,Walk.length_append]; omega

end PathPrinting.Blocks
