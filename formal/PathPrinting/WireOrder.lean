module

public import PathPrinting.WireTrace

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {H : SimpleGraph V} {K : Set V} {a b c d x y : V}
    {p : H.Walk a b} {q : H.Walk c d}

theorem first_edge (p : H.Walk a b) (hne : a ≠ b) : s(a,p.snd) ∈ p.edges := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

/-- Local constancy at unkept vertices propagates along the whole
segment, including both end edges. -/
theorem Segment.constant (hp : Segment K p) {P : Sym2 V → Prop}
    (step : ∀ ⦃u v z⦄, v ∉ K → H.Adj u v → H.Adj v z → (P s(u,v) ↔ P s(v,z)))
    {e f : Sym2 V} (he : e ∈ p.edges) (hf : f ∈ p.edges) : P e ↔ P f := by
  suffices all : ∀ {u v t : V} (h : H.Adj u v) (r : H.Walk v t),
      (∀ z ∈ r.support, z ∈ K → z = t) → r.IsPath →
      ∀ g ∈ (r.cons h).edges, P g ↔ P s(u,v) by
    cases p with
    | nil => simp at he
    | @cons u v t h r =>
      obtain ⟨hr,hn⟩ := (Walk.cons_isPath_iff _ _).mp hp.1
      have ha := all h r (fun z hz hzk =>
        (hp.2.2.2.2 z (List.mem_cons_of_mem _ hz) hzk).resolve_left
          (fun he => hn (he ▸ hz))) hr
      exact (ha e he).trans (ha f hf).symm
  intro u v t h r
  induction r generalizing u with
  | nil => simp
  | @cons v z t hv r ih =>
    intro hk hr g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · rfl
    have hn : v ∉ K := fun hkv =>
      ((Walk.cons_isPath_iff _ _).mp hr).2
        ((hk _ (Walk.start_mem_support _) hkv).symm ▸ r.end_mem_support)
    exact (ih hv (fun _ hz => hk _ (List.mem_cons_of_mem _ hz)) hr.of_cons g hg).trans
      (step hn h hv).symm

attribute [local instance] Classical.propDecidable
variable [Fintype V]

/-- At an internal vertex of degree at most two, a simple path uses
every incident edge. Its ends must lie elsewhere. -/
theorem use_neighbor (hp : p.IsPath) (hx : x ∈ p.support)
    (ha : x ≠ a) (hb : x ≠ b) (hd : H.degree x ≤ 2) (hy : H.Adj x y) :
    s(x,y) ∈ p.edges := by
  obtain ⟨l,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  have hl := Walk.adj_snd (p := l.reverse) (Walk.not_nil_of_ne ha)
  have hr := Walk.adj_snd (p := r) (Walk.not_nil_of_ne hb)
  have hne : l.reverse.snd ≠ r.snd := by
    intro he
    have h₁ : l.reverse.snd ∈ l.support := by simp
    have h₂ : r.snd ∈ r.support :=
      List.mem_of_mem_tail (Walk.snd_mem_tail_support (Walk.not_nil_of_ne hb))
    exact hl.ne (eq_join_of_mem_support l r hp h₁ (he.symm ▸ h₂)).symm
  rw [Walk.edges_append,List.mem_append]
  by_cases he : l.reverse.snd = y
  · subst y
    exact Or.inl (by simpa using first_edge l.reverse ha)
  · rw [← next_eq_of_degree_le_two hd hl hr hy hne he]
    exact Or.inr (first_edge r hb)

theorem Segment.used (hp : Segment K p) (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    (hq : q.IsPath) (hc : c ∈ K) (hd : d ∈ K) {e : Sym2 V}
    (he : e ∈ p.edges) (heq : e ∈ q.edges) : p.edges ⊆ q.edges := by
  have step : ∀ ⦃u v z⦄, v ∉ K → H.Adj u v → H.Adj v z →
      (s(u,v) ∈ q.edges ↔ s(v,z) ∈ q.edges) := by
    intro u v z hv huv hvz
    have f (hm : v ∈ q.support) {w : V} (he : H.Adj v w) : s(v,w) ∈ q.edges :=
      use_neighbor hq hm (fun h => hv (h.symm ▸ hc)) (fun h => hv (h.symm ▸ hd)) (hk _ hv) he
    constructor
    · exact fun h => f (Walk.mem_support_of_mem_edges h (by simp)) hvz
    · intro h
      rw [Sym2.eq_swap]
      exact f (Walk.mem_support_of_mem_edges h (by simp)) huv.symm
  exact fun _ h => (hp.constant (P := fun e => e ∈ q.edges) step he h).mp heq

theorem Segment.shared (hp : Segment K p) (hq : Segment K q)
    (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    {e : Sym2 V} (he : e ∈ p.edges) (heq : e ∈ q.edges) : traceOf p = traceOf q :=
  Set.Subset.antisymm (hp.used hk hq.1 hq.2.2.1 hq.2.2.2.1 he heq)
    (hq.used hk hp.1 hp.2.2.1 hp.2.2.2.1 heq he)

theorem Segment.traverse (hp : Segment K p) (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    (hq : q.IsPath) (hc : c ∈ K) (hd : d ∈ K)
    (hx : x ∈ p.support) (hn : x ∉ K) (hxq : x ∈ q.support) : p.edges ⊆ q.edges := by
  have ne {z : V} (hz : z ∈ K) : x ≠ z := fun he => hn (he.symm ▸ hz)
  obtain ⟨l,r,he⟩ := Walk.mem_support_iff_exists_append.mp hx
  have hxy := Walk.adj_snd (p := r) (Walk.not_nil_of_ne (ne hp.2.2.2.1))
  exact hp.used hk hq hc hd (use_neighbor hp.1 hx (ne hp.2.2.1) (ne hp.2.2.2.1) (hk _ hn) hxy)
    (use_neighbor hq hxq (ne hc) (ne hd) (hk _ hn) hxy)

end PathPrinting.Blocks
