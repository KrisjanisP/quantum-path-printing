module

public import PathPrinting.BlockSpan
public import PathPrinting.BondEnergy

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {C D : SimpleGraph V} {U T : Set V} {a b x y : V}

/-- Every crossing in D belongs to C, with paths in C from its
endpoints to the respective pins on their own sides. -/
def Across (C D : SimpleGraph V) (U : Set V) (a b : V) : Prop :=
  ∀ ⦃x y⦄, D.Adj x y → x ∉ U → y ∈ U →
    C.Adj x y ∧ Link C Uᶜ a x ∧ Link C U y b

def rim (D : SimpleGraph V) (U : Set V) : Set V :=
  {x | ∃ y, D.Adj x y ∧ ¬ (x ∈ U ↔ y ∈ U)}

theorem Across.flip (h : Across C D U a b) : Across C D Uᶜ b a := by
  intro x y he hx hy
  obtain ⟨hc,hl,hr⟩ := h he.symm hy (by simpa using hx)
  exact ⟨hc.symm,by simpa using hr.symm,hl.symm⟩

@[simp] theorem rim_compl (D : SimpleGraph V) (U : Set V) : rim D Uᶜ = rim D U := by
  ext x
  simp [rim,not_iff_not]

theorem Across.from_left (h : Across C D U a b) (hx : x ∈ rim D U) (hn : x ∉ U) :
    Link C Uᶜ a x := by
  obtain ⟨y,he,hc⟩ := hx
  exact (h he hn (by by_contra hy; exact hc (iff_of_false hn hy))).2.1

theorem Across.from_right (h : Across C D U a b) (hx : x ∈ rim D U) (hn : x ∈ U) :
    Link C U b x := by
  simpa only [compl_compl] using
    h.flip.from_left (by simpa using hx) (show x ∉ Uᶜ from fun e => e hn)

/-- If the removed vertices all lie on the far side, each surviving
rim vertex can reach the source. It needs at most one crossing. -/
theorem Across.escape (h : Across C D U a b) (ht : T ⊆ U)
    (hx : x ∈ rim D U) (hn : x ∉ T) : Link C Tᶜ a x := by
  by_cases hu : x ∈ U
  · obtain ⟨y,he,hc⟩ := hx
    have hy : y ∉ U := fun e => hc (iff_of_true hu e)
    obtain ⟨hed,hl,_⟩ := h he.symm hy hu
    exact (hl.mono (Set.compl_subset_compl.mpr ht)).trans
      (Link.edge hed (fun hv => hy (ht hv)) hn)
  · exact (h.from_left hx hu).mono (Set.compl_subset_compl.mpr ht)

theorem Across.together (h : Across C D U a b) : Together C (rim D U) := by
  intro T ht x y hx hy hxt hyt
  by_cases hu : T ⊆ U
  · exact (h.escape hu hx hxt).symm.trans (h.escape hu hy hyt)
  · obtain ⟨z,hz,hzu⟩ := Set.not_subset.mp hu
    have htu : T ⊆ Uᶜ := fun v hv => (ht hz hv) ▸ hzu
    exact (h.flip.escape htu (by simpa using hx) hxt).symm.trans
      (h.flip.escape htu (by simpa using hy) hyt)

theorem boundary_pair {e : Sym2 V} (he : e ∈ boundary D U) :
    ∃ x y, e = s(x,y) ∧ D.Adj x y ∧ x ∉ U ∧ y ∈ U := by
  induction e using Sym2.ind with
  | _ x y =>
    have hd := D.mem_edgeSet.mp he.1
    have hc := (cross_mk _ _ _).mp he.2
    by_cases hx : x ∈ U
    · exact ⟨y,x,Sym2.eq_swap,hd.symm,fun hy => hc (iff_of_true hx hy),hx⟩
    · exact ⟨x,y,rfl,hd,hx,by by_contra hy; exact hc (iff_of_false hx hy)⟩

theorem rim_pair (he : D.Adj x y) (hx : x ∉ U) (hy : y ∈ U) :
    x ∈ rim D U ∧ y ∈ rim D U :=
  ⟨⟨y,he,fun h => hx (h.mpr hy)⟩,⟨x,he.symm,fun h => hx (h.mp hy)⟩⟩

end PathPrinting.Blocks
