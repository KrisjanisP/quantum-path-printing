module

public import PathPrinting.CoreEar
public import PathPrinting.BlockSize

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G D : SimpleGraph V} {s t a b x y : V}

/-- Keep the vertex type fixed, isolating everything off the core.
`core_edge` identifies the edges with the union of simple terminal paths. -/
def core (G : SimpleGraph V) (s t : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ OnRoute G s t x ∧ OnRoute G s t y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem core_le (G : SimpleGraph V) (s t : V) : core G s t ≤ G := fun _ _ h => h.1

theorem core_edge {e : Sym2 V} :
    e ∈ (core G s t).edgeSet ↔ ∃ p : G.Walk s t, p.IsPath ∧ e ∈ p.edges := by
  induction e using Sym2.ind with
  | _ x y =>
    constructor
    · rintro ⟨h,hx,hy⟩
      let p : G.Walk x y := .cons h .nil
      have hp : p.IsPath := Walk.IsPath.cons .nil (by simpa using h.ne)
      obtain ⟨q,hq,_,he⟩ := ear hx hy h.ne hp (by simp [p])
      exact ⟨q,hq,he (by simp [p])⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨p.edges_subset_edgeSet he,⟨p,hp,Walk.mem_support_of_mem_edges he (by simp)⟩,
        ⟨p,hp,Walk.mem_support_of_mem_edges he (by simp)⟩⟩

theorem path_vertices (h : D ≤ G) (ha : OnRoute G s t a) (hb : OnRoute G s t b)
    {p : D.Walk a b} (hp : p.IsPath) : ∀ v ∈ p.support, OnRoute G s t v := by
  simpa only [Walk.support_mapLe_eq_support] using on_path ha hb (hp.mapLe h)

theorem path_edges (h : D ≤ G) (ha : OnRoute G s t a) (hb : OnRoute G s t b)
    {p : D.Walk a b} (hp : p.IsPath) : ∀ e ∈ p.edges, e ∈ (core G s t).edgeSet := by
  have hv := path_vertices h ha hb hp
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    exact ⟨h (D.mem_edgeSet.mp (p.edges_subset_edgeSet he)),
      hv x (Walk.mem_support_of_mem_edges he (by simp)),
      hv y (Walk.mem_support_of_mem_edges he (by simp))⟩

theorem core_subgraph (h : D ≤ G) (ha : OnRoute G s t a) (hb : OnRoute G s t b) :
    core D a b ≤ core G s t := by
  intro x y he
  obtain ⟨p,hp,hm⟩ := core_edge.mp (show s(x,y) ∈ (core D a b).edgeSet from he)
  exact path_edges h ha hb hp _ hm

theorem core_vertices (h : D ≤ G) (ha : OnRoute G s t a) (hb : OnRoute G s t b)
    (hx : OnRoute D a b x) : OnRoute G s t x := by
  obtain ⟨p,hp,hm⟩ := hx
  exact path_vertices h ha hb hp _ hm

theorem core_joined (hab : G.Reachable a b) :
    Joined (core G a b) {v | OnRoute G a b v} := by
  have f : ∀ {v}, OnRoute G a b v → Link (core G a b) {v | OnRoute G a b v} a v := by
    classical
    rintro v ⟨p,hp,hv⟩
    let l := p.takeUntil v hv
    have he : ∀ e ∈ l.edges, e ∈ (core G a b).edgeSet :=
      fun _ h => core_edge.mpr ⟨p,hp,(p.isSubwalk_takeUntil hv).edges_subset h⟩
    refine ⟨l.transfer _ he,?_⟩
    rw [Walk.support_transfer]
    exact fun z hz => ⟨p,hp,p.support_takeUntil_subset_support hv hz⟩
  obtain ⟨q,hq⟩ := hab.exists_isPath
  exact ⟨⟨a,q,hq,q.start_mem_support⟩,fun _ _ hx hy => (f hx).symm.trans (f hy)⟩

theorem Block.onRoute {S : Set V} (h : Block (core G s t) S) (hx : x ∈ S) :
    OnRoute G s t x := by
  obtain ⟨y,hy,hne⟩ := h.1.exists_ne x
  obtain ⟨p,_⟩ := h.2.1.link hx hy
  cases p with
  | nil => exact (hne rfl).elim
  | cons h _ => exact h.2.1

theorem Block.stays [Finite V] {S : Set V} (hs : Block (core G s t) S)
    (h : D ≤ G) (ha : a ∈ S) (hb : b ∈ S)
    {p : D.Walk a b} (hp : p.IsPath) : ∀ v ∈ p.support, v ∈ S := by
  have he := path_edges h (hs.onRoute ha) (hs.onRoute hb) hp
  simpa only [Walk.support_transfer] using hs.path ha hb (hp.transfer he)

end PathPrinting.Blocks
