module

public import PathPrinting.CoreContact

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {s t x y a b : V} {S T : Set V}

/-- Every inseparable set meeting a closed set twice lies inside it:
otherwise deleting the outside vertex's unique gate separates it
from one of the two contacts. -/
theorem Closed.absorb (hs : Closed G S) (ht : Together G T)
    (hi : (S ∩ T).Nontrivial) : T ⊆ S := by
  intro v hv
  obtain ⟨x,hx,y,hy,hxy⟩ := hi
  obtain ⟨p,_⟩ := ht ∅ Set.subsingleton_empty hv hx.2 (by simp) (by simp)
  obtain ⟨a,ha⟩ := gate_exists p.reachable hx.1
  by_contra hn
  obtain ⟨z,hz,hza⟩ : ∃ z ∈ S ∩ T, z ≠ a := by
    by_cases h : x = a
    · exact ⟨y,hy,h ▸ hxy.symm⟩
    · exact ⟨x,hx,h⟩
  have hva : v ∉ ({a} : Set V) := fun h => hn ((Set.mem_singleton_iff.mp h).symm ▸ ha.1)
  obtain ⟨q,hq⟩ := ht {a} Set.subsingleton_singleton hv hz.2 hva hza
  exact hq _ (ha.hit hs hz.1) rfl

/-- A block of the terminal core is an entire block of the original
graph. Its outside attachments cannot enlarge it. -/
theorem Block.ambient [Finite V] (hs : Block (core G s t) S) : Block G S := by
  have hm : Together G S := by
    intro U hu x y hx hy hxu hyu
    exact (hs.maximal.1 U hu hx hy hxu hyu).replace fun {_ _} a b e =>
      Link.edge (core_le G s t e) a b
  obtain ⟨T,ht,hb⟩ := hm.block hs.1
  have ht' := hs.full.absorb hb.maximal.1
    (hs.1.mono (Set.subset_inter Set.Subset.rfl ht))
  rwa [ht.antisymm ht']

theorem core_attachment (ha : OnRoute G s t a) (hb : OnRoute G s t b)
    (h : (G.deleteEdges (core G s t).edgeSet).Reachable a b) : a = b := by
  have he : (core G s t).edgeSet = inside G {v | OnRoute G s t v} := by
    ext e
    induction e using Sym2.ind with
    | _ x y => rw [inside_mk]; rfl
  rw [he] at h
  exact (core_closed G s t).attachment ha hb h

theorem Block.of_meets [Finite V] (hs : Block G S)
    (hi : (S ∩ {v | OnRoute G s t v}).Nontrivial) : Block (core G s t) S := by
  have hall := (core_closed G s t).absorb hs.maximal.1 (by rwa [Set.inter_comm])
  have hc : Robust (core G s t) S := by
    intro U hu x y hx hy hxu hyu
    exact (hs.2.1 U hu hx hy hxu hyu).replace fun {_ _} a b e =>
      Link.edge ⟨e,hall a.1,hall b.1⟩ a b
  refine ⟨hs.1,hc,fun T ht he => hs.2.2 ?_ he⟩
  intro U hu x y hx hy hxu hyu
  exact (ht U hu hx hy hxu hyu).replace fun {_ _} a b e =>
    Link.edge (core_le G s t e) a b

end PathPrinting.Blocks
