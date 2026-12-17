module

public import PathPrinting.BlockLink

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S T U : Set V} {a b x : V}

/-- After one deletion, each surviving vertex of a simple path
can still reach at least one of its endpoints along that path. -/
theorem escape (hu : U.Subsingleton) {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hn : x ∉ U) :
    Link G Uᶜ x a ∨ Link G Uᶜ x b := by
  obtain ⟨l,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  by_cases h : ∀ z ∈ l.support, z ∈ Uᶜ
  · exact Or.inl (Link.symm ⟨l,h⟩)
  push Not at h
  obtain ⟨z,hz,hzu⟩ := h
  have hz' : z ∈ U := by simpa using hzu
  refine Or.inr ⟨r,fun v hv hvu => ?_⟩
  exact hp.ne_of_mem_support_of_append (fun he => hn (he ▸ hvu)) hz hv (hu hz' hvu)

theorem Link.left (h : Link G S a b) : a ∈ S := by
  obtain ⟨p,hp⟩ := h
  exact hp _ p.start_mem_support

theorem Link.right (h : Link G S a b) : b ∈ S := h.symm.left

theorem Together.extend (h : Together G S) (ha : a ∈ S) (hb : b ∈ S)
    {p : G.Walk a b} (hp : p.IsPath) :
    Together G (S ∪ {x | x ∈ p.support}) := by
  intro U hu
  have f : ∀ ⦃v⦄, v ∈ S ∪ {x | x ∈ p.support} → v ∉ U →
      ∃ z ∈ S, Link G Uᶜ v z := by
    rintro v (hv|hv) hn
    · exact ⟨v,hv,Link.refl _ hn⟩
    · exact (escape hu hp hv hn).elim (fun e => ⟨a,ha,e⟩) (fun e => ⟨b,hb,e⟩)
  intro x y hx hy hxu hyu
  obtain ⟨u,hus,hl⟩ := f hx hxu
  obtain ⟨v,hvs,hr⟩ := f hy hyu
  exact hl.trans ((h U hu hus hvs hl.right hr.right).trans hr.symm)

theorem confines (h : Maximal (Together G) S) (ha : a ∈ S) (hb : b ∈ S)
    {p : G.Walk a b} (hp : p.IsPath) : ∀ v ∈ p.support, v ∈ S :=
  fun _ hv => h.2 (h.1.extend ha hb hp) Set.subset_union_left (Or.inr hv)

theorem intrinsic (h : Maximal (Together G) S) : Robust G S := by
  intro U hu x y hx hy hxu hyu
  obtain ⟨p,hp,hn⟩ := (h.1 U hu hx hy hxu hyu).simple
  exact ⟨p,fun v hv => ⟨confines h hx hy hp v hv,hn v hv⟩⟩

theorem Together.enlarge [Finite V] (h : Together G S) :
    ∃ T, S ⊆ T ∧ Maximal (Together G) T := by
  let F : Set (Set V) := {T | S ⊆ T ∧ Together G T}
  obtain ⟨T,ht,hm⟩ := F.toFinite.exists_maximal ⟨S,Set.Subset.rfl,h⟩
  exact ⟨T,ht.1,ht.2,fun _ hu he => hm ⟨ht.1.trans he,hu⟩ he⟩

theorem Together.block [Finite V] (h : Together G S) (hs : S.Nontrivial) :
    ∃ T, S ⊆ T ∧ Block G T := by
  obtain ⟨T,ht,hm⟩ := h.enlarge
  exact ⟨T,ht,hs.mono ht,intrinsic hm,fun _ hr => hm.2 hr.together⟩

variable [Finite V]

theorem Block.maximal (h : Block G S) : Maximal (Together G) S := by
  refine ⟨h.2.1.together,?_⟩
  intro T ht he
  obtain ⟨W,hw,hm⟩ := ht.enlarge
  exact hw.trans (h.2.2 (intrinsic hm) (he.trans hw))

theorem Block.path (h : Block G S) (ha : a ∈ S) (hb : b ∈ S)
    {p : G.Walk a b} (hp : p.IsPath) : ∀ v ∈ p.support, v ∈ S :=
  confines h.maximal ha hb hp

theorem Block.unique (h : Block G S) (k : Block G T) (hi : (S ∩ T).Nontrivial) :
    S = T := by
  have ht := h.maximal.1.join k.maximal.1 hi
  exact Set.Subset.antisymm
    (Set.subset_union_left.trans (k.maximal.2 ht Set.subset_union_right))
    (Set.subset_union_right.trans (h.maximal.2 ht Set.subset_union_left))

theorem edge_block (h : G.Adj a b) : ∃ S, Block G S ∧ a ∈ S ∧ b ∈ S := by
  have ht : Together G {a,b} := by
    intro U _ x y hx hy hxu hyu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact Link.refl _ hxu
    · exact Link.edge h hxu hyu
    · exact Link.edge h.symm hxu hyu
    · exact Link.refl _ hxu
  obtain ⟨S,hs,hb⟩ := ht.block ⟨a,by simp,b,by simp,h.ne⟩
  exact ⟨S,hb,hs (by simp),hs (by simp)⟩

end PathPrinting.Blocks
