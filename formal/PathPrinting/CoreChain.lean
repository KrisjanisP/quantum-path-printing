module

public import PathPrinting.CoreLead
public import PathPrinting.CoreSides

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} [Finite V] {G : SimpleGraph V} {s t a b c d : V} {S T : Set V}
    {p q : G.Walk s t} {i j k l : ℕ}

theorem Band.separate (h : Band p S a b i j) (g : Band p T c d k l) (hne : S ≠ T) :
    j ≤ k ∨ l ≤ i := by
  by_contra! hn
  have hr : max i k < j := max_lt h.lt hn.1
  have ht : max i k < l := max_lt hn.2 g.lt
  have both (u : ℕ) (hl : max i k ≤ u) (hj : u ≤ j) (hu : u ≤ l) :
      p.getVert u ∈ S ∩ T :=
    ⟨(h.mem u (hj.trans h.bound)).mpr ⟨(le_max_left _ _).trans hl,hj⟩,
     (g.mem u (hu.trans g.bound)).mpr ⟨(le_max_right _ _).trans hl,hu⟩⟩
  exact hne (h.passage.block.unique g.passage.block
    ⟨_,both _ le_rfl hr.le ht.le,_,both _ (Nat.le_succ _) hr ht,
      (p.adj_getVert_succ (hr.trans_le h.bound)).ne⟩)

theorem Band.contact (h : Band p S a b i j) (g : Band p T c d k l)
    (hne : S ≠ T) (hjk : j ≤ k) : (S ∩ T).Nonempty ↔ j = k := by
  constructor
  · rintro ⟨z,hzs,hzt⟩
    obtain ⟨m,hm,hm'⟩ : ∃ m ≤ j, p.getVert m = z := by
      rcases h.passage.contact g.passage.block hne hzs hzt with rfl|rfl
      · exact ⟨i,h.lt.le,h.entry⟩
      · exact ⟨j,le_rfl,h.exit⟩
    have := ((g.mem m (hm.trans h.bound)).mp (hm'.symm ▸ hzt)).1
    omega
  · rintro rfl
    exact ⟨_,(h.mem j h.bound).mpr ⟨h.lt.le,le_rfl⟩,
      (g.mem j h.bound).mpr ⟨le_rfl,g.lt.le⟩⟩

/-- Every reference route gives the same order of the blocks, even
when their internal segments have different lengths on other routes. -/
theorem Band.order (h : Band p S a b i j) (g : Band p T c d k l)
    (hp : p.IsPath) (hjk : j ≤ k) {i' j' k' l' : ℕ}
    (h' : Band q S a b i' j') (g' : Band q T c d k' l') (hq : q.IsPath) : j' ≤ k' :=
  (h.passage.required.2.leads hp h.exit g.entry (g.lt.le.trans g.bound) hjk).ordered
    hq h'.exit g'.entry h'.bound (g'.lt.le.trans g'.bound)

theorem unique_block {e : Sym2 V} (he : e ∈ (core G s t).edgeSet) :
    ∃! S, Block (core G s t) S ∧ e ∈ inside G S := by
  induction e using Sym2.ind with
  | _ x y =>
    have hc := (core G s t).mem_edgeSet.mp he
    obtain ⟨S,hs,hx,hy⟩ := edge_block hc
    refine ⟨S,⟨hs,inside_mk.mpr ⟨hc.1,hx,hy⟩⟩,?_⟩
    rintro T ⟨ht,he⟩
    obtain ⟨_,hx',hy'⟩ := inside_mk.mp he
    exact ht.unique hs ⟨x,⟨hx',hx⟩,y,⟨hy',hy⟩,hc.ne⟩

/-- The edge intervals of the core blocks partition any simple
terminal path. In particular every block occurs, with positive length. -/
theorem chain (hp : p.IsPath) :
    (∀ S, Block (core G s t) S → ∃ a b i j, Band p S a b i j) ∧
    (∀ k < p.length, ∃! S, ∃ a b i j, Band p S a b i j ∧ i ≤ k ∧ k < j) := by
  have f (S : Set V) (hs : Block (core G s t) S) : ∃ a b i j, Band p S a b i j := by
    obtain ⟨a,b,h⟩ := hs.passage
    exact ⟨a,b,h.band hp⟩
  refine ⟨f,fun k hk => ?_⟩
  have he := p.adj_getVert_succ hk
  have hc : s(p.getVert k,p.getVert (k+1)) ∈ (core G s t).edgeSet :=
    ⟨he,⟨p,hp,p.getVert_mem_support _⟩,⟨p,hp,p.getVert_mem_support _⟩⟩
  obtain ⟨S,⟨hs,hm⟩,hu⟩ := unique_block hc
  obtain ⟨a,b,i,j,h⟩ := f S hs
  refine ⟨S,⟨a,b,i,j,h,(h.edge hk).mp hm⟩,?_⟩
  rintro T ⟨c,d,u,v,g,hk'⟩
  exact hu T ⟨g.passage.block,(g.edge hk).mpr hk'⟩

end PathPrinting.Blocks
