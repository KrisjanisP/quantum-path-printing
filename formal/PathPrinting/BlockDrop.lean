module

public import PathPrinting.BlockSize

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} [Finite V] {G H : SimpleGraph V} {S T : Set V} {w : ℕ}

omit [Finite V] in
private theorem crossing {a b : V} (h : Link G S a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∈ T, ∃ y ∈ S \ T, G.Adj x y := by
  obtain ⟨p,hp⟩ := h
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v z huv p ih =>
    have hq : ∀ t ∈ p.support, t ∈ S := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    by_cases hv : v ∈ T
    · exact ih hv hb hq
    · exact ⟨u,ha,v,⟨hq v p.start_mem_support,hv⟩,huv⟩

/-- Passing to a nonempty vertex subset of a joined set and deleting edges
does not increase the rank bound. -/
theorem RankLE.subgraph (hw : RankLE G S w) (hc : Joined G S) (hle : H ≤ G)
    (ht : T ⊆ S) (hnt : T.Nonempty) : RankLE H T w := by
  suffices h : RankLE G T w from
    (Nat.add_le_add_right (Set.ncard_mono (inside_mono hle Set.Subset.rfl)) 1).trans h
  generalize hn : (S \ T).ncard = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hst : S ⊆ T
    · simpa only [ht.antisymm hst] using hw
    obtain ⟨a,ha⟩ := hnt
    obtain ⟨b,hb,hbt⟩ := Set.not_subset.mp hst
    obtain ⟨x,hx,y,hy,hxy⟩ := crossing (hc.2 (ht ha) hb) ha hbt
    have hsub : insert y T ⊆ S := Set.insert_subset hy.1 ht
    have hlt : (S \ insert y T).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ?_
      exact (Set.ssubset_iff_of_subset (Set.sdiff_subset_sdiff_right
        (Set.subset_insert y T))).mpr ⟨y,hy,fun h => h.2 (Set.mem_insert _ _)⟩
    have hr := ih _ hlt hsub ⟨a,Set.mem_insert_of_mem y ha⟩ rfl
    have he : s(x,y) ∉ inside G T := fun h => hy.2 (inside_mk.mp h).2.2
    have hg : (inside G T).ncard + 1 ≤ (inside G (insert y T)).ncard := by
      rw [← Set.ncard_insert_of_notMem he]
      apply Set.ncard_mono
      exact Set.insert_subset (inside_mk.mpr
        ⟨hxy,Set.mem_insert_of_mem y hx,Set.mem_insert _ _⟩)
        (inside_mono le_rfl (Set.subset_insert y T))
    unfold RankLE at hr ⊢
    rw [Set.ncard_insert_of_notMem hy.2] at hr
    omega

theorem Bounded.mono (hw : Bounded G w) (hle : H ≤ G) : Bounded H w := by
  intro T hT
  have hg : Together G T := by
    intro U hu x y hx hy hxu hyu
    exact (hT.maximal.1 U hu hx hy hxu hyu).replace fun {_ _} ha hb hab =>
      Link.edge (hle hab) ha hb
  obtain ⟨S,ht,hS⟩ := hg.block hT.1
  exact (hw hS).subgraph hS.joined hle ht hT.1.nonempty

end PathPrinting.Blocks
