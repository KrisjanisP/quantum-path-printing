module

public import PathPrinting.WireOrder
public import PathPrinting.WireMouth
public import PathPrinting.WireRoutes

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G H : SimpleGraph V} {s t a b c d : V} {K : Set V}
    {p : H.Walk a b} {q : H.Walk c d} {F J : Set (Sym2 V)}

def points (F : Set (Sym2 V)) : Set V := {x | ∃ e ∈ F, x ∈ e}

theorem Segment.points_eq (hp : Segment K p) : points (traceOf p) = {v | v ∈ p.support} := by
  ext v
  constructor
  · rintro ⟨e,he,hv⟩
    exact Walk.mem_support_of_mem_edges (p := p) he hv
  · intro hv
    by_cases h : v = a
    · subst v
      exact ⟨_,first_edge p hp.2.1,by simp⟩
    obtain ⟨l,r,he⟩ := Walk.mem_support_iff_exists_append.mp (show v ∈ p.support from hv)
    refine ⟨s(v,l.reverse.snd),?_,by simp⟩
    change _ ∈ p.edges
    rw [he,Walk.edges_append,List.mem_append]
    exact Or.inl (by simpa using first_edge l.reverse h)

theorem wire_inside (h : F ∈ wires H K) : F.Nonempty ∧ F ⊆ H.edgeSet := by
  obtain ⟨x,y,p,hp,rfl⟩ := h
  exact ⟨⟨_,first_edge p hp.2.1⟩,fun _ he => p.edges_subset_edgeSet he⟩

attribute [local instance] Classical.propDecidable
variable [Fintype V]

theorem wire_intersection (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    (h : F ∈ wires H K) (g : J ∈ wires H K) (hne : F ≠ J) :
    Disjoint F J ∧ points F ∩ points J ⊆ K := by
  obtain ⟨a,b,p,hp,rfl⟩ := h
  obtain ⟨c,d,q,hq,rfl⟩ := g
  have hd : Disjoint (traceOf p) (traceOf q) :=
    Set.disjoint_left.mpr fun _ he hf => hne (hp.shared hq hk he hf)
  refine ⟨hd,?_⟩
  rw [hp.points_eq,hq.points_eq]
  rintro x ⟨hx,hx'⟩
  by_contra hn
  have he := first_edge p hp.2.1
  exact Set.disjoint_left.mp hd he (hp.traverse hk hq.1 hq.2.2.1 hq.2.2.2.1 hx hn hx' he)

theorem wire_partition {e : Sym2 V} :
    e ∈ (core G s t).edgeSet ↔ ∃! F, F ∈ cabling G s t ∧ e ∈ F := by
  let K := kept (core G s t) s t
  constructor
  · intro he
    obtain ⟨x,y,p,hp,hm⟩ := core_segment (show s ∈ K from Or.inl rfl)
      (show t ∈ K from Or.inr (Or.inl rfl)) he
    refine ⟨_,⟨hp.wire,hm⟩,?_⟩
    rintro J ⟨⟨_,_,q,hq,rfl⟩,hj⟩
    exact hq.shared hp (unkept _ _ _) hj hm
  · rintro ⟨_,⟨h,he⟩,_⟩
    exact (wire_inside h).2 he

/-- Every visit to a wire by edge contains it as a contiguous interval,
in one of its two orientations. -/
theorem wire_interval (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    (h : F ∈ wires H K) (hp : p.IsPath) (ha : a ∈ K) (hb : b ∈ K)
    {e : Sym2 V} (he : e ∈ p.edges) (hf : e ∈ F) :
    ∃ (x y : V) (r : H.Walk x y), Segment K r ∧ traceOf r = F ∧ r.IsSubwalk p := by
  obtain ⟨_,_,q,hq,rfl⟩ := h
  obtain ⟨_,_,r,hr,her,hs⟩ := route_segment hp ha hb he
  exact ⟨_,_,r,hr,hr.shared hq hk her hf,hs⟩

theorem wire_interior (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    (h : F ∈ wires H K) (hp : p.IsPath) (ha : a ∈ K) (hb : b ∈ K)
    {x : V} (hx : x ∈ points F) (hn : x ∉ K) (hv : x ∈ p.support) :
    F ⊆ traceOf p ∧ points F ⊆ {v | v ∈ p.support} := by
  obtain ⟨_,_,q,hq,rfl⟩ := h
  rw [hq.points_eq] at hx
  have hsub := hq.traverse hk hp ha hb hx hn hv
  exact ⟨hsub,fun _ ⟨_,he,hm⟩ => Walk.mem_support_of_mem_edges (hsub he) hm⟩

end PathPrinting.Blocks
