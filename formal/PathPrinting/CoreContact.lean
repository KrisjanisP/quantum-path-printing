module

public import PathPrinting.CoreGate

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {s t x y a b : V} {S : Set V}

theorem Gate.only (h : Gate G S x a) (hs : Closed G S)
    {p : G.Walk x a} (hp : p.IsPath) : ∀ v ∈ p.support, v ∈ S → v = a := by
  intro v hv hvs
  obtain ⟨l,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  exact (eq_join_of_mem_support l r hp (h.hit hs hvs) r.end_mem_support).symm

theorem Gate.touch (h : Gate G S x a) (hs : Closed G S)
    {p : G.Walk x y} (hp : ∃ v ∈ p.support, v ∈ S) : a ∈ p.support := by
  obtain ⟨v,hv,hvs⟩ := hp
  obtain ⟨l,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (h.hit hs hvs))

theorem Gate.same (h : Gate G S s a) (k : Gate G S t a) (hs : Closed G S)
    (hx : OnRoute G s t x) (hxs : x ∈ S) : x = a := by
  obtain ⟨p,hp,hv⟩ := hx
  obtain ⟨l,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  have hr := k.hit (p := r.reverse) hs hxs
  exact (eq_join_of_mem_support l r hp (h.hit hs hxs) (by simpa using hr)).symm

/-- Every simple walk passes the two different gates in order,
visiting S exactly on the closed interval between them. -/
theorem Gate.split (h : Gate G S s a) (k : Gate G S t b) (hs : Closed G S)
    (hne : a ≠ b) {p : G.Walk s t} (hp : p.IsPath) :
    ∃ (l : G.Walk s a) (q : G.Walk a b) (r : G.Walk b t),
      p = l.append (q.append r) ∧ (∀ v ∈ l.support, v ∈ S → v = a) ∧
      (∀ v ∈ q.support, v ∈ S) ∧ (∀ v ∈ r.support, v ∈ S → v = b) := by
  obtain ⟨l,d,rfl⟩ := Walk.mem_support_iff_exists_append.mp (h.touch hs (h.meet k hs hne p))
  have hb : b ∈ d.support := by simpa using k.hit (p := d.reverse) hs h.1
  obtain ⟨q,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hb
  refine ⟨l,q,r,rfl,h.only hs hp.of_append_left,
    hs h.1 k.1 hp.of_append_right.of_append_left,?_⟩
  simpa using k.only hs hp.of_append_right.of_append_right.reverse

/-- A core block has distinct entrance and exit vertices independent
of which route is used. Even routes through the ambient graph obey them. -/
structure Passage (G : SimpleGraph V) (s t : V) (S : Set V) (a b : V) : Prop where
  block : Block (core G s t) S
  entry : Gate G S s a
  exit : Gate G S t b
  distinct : a ≠ b

theorem Block.passage [Finite V] (h : Block (core G s t) S) :
    ∃ a b, Passage G s t S a b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h.1
  obtain ⟨p,_,hp⟩ := h.onRoute hx
  obtain ⟨a,ha⟩ := gate_exists (Walk.reachable_of_mem_support p.start_mem_support hp) hx
  obtain ⟨b,hb⟩ := gate_exists (Walk.reachable_of_mem_support p.end_mem_support hp) hx
  refine ⟨a,b,h,ha,hb,?_⟩
  rintro rfl
  exact hxy ((ha.same hb h.full (h.onRoute hx) hx).trans
    (ha.same hb h.full (h.onRoute hy) hy).symm)

theorem Passage.unique [Finite V] (h : Passage G s t S a b) (k : Passage G s t S x y) :
    a = x ∧ b = y :=
  ⟨h.entry.unique k.entry h.block.full,h.exit.unique k.exit h.block.full⟩

end PathPrinting.Blocks
