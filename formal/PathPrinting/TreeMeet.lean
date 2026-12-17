module

public import PathPrinting.TreeOrder
public import PathPrinting.CoreChain
public import PathPrinting.CrossVertex

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G T : SimpleGraph V} {x y z m u v : V} {S : Set V}

/-- A detour step crossing the clipped projection test in the first
forest. The detour itself can be chosen in any smaller graph. -/
structure Move (G T : SimpleGraph V) (x y z m u v : V) : Prop where
  edge : (core G x y).Adj u v
  skip : u ≠ z ∧ v ≠ z
  bypass : ¬Required G x y z
  early : Median T x z u m
  strict : m ≠ z
  late : Median T x z v z

theorem Move.through (h : Move G T x y z m u v) (ht : T.IsAcyclic) :
    OnRoute T u v z :=
  Median.divides ht h.early h.strict h.late

theorem Move.outside (h : Move G T x y z m u v) (ht : T.IsAcyclic) :
    ¬ T.Adj u v := by
  intro he
  have hp : (Walk.cons he .nil).IsPath := Walk.IsPath.cons .nil (by simpa using he.ne)
  have hz := (on_unique ht hp).mp (h.through ht)
  simp [h.skip.1.symm,h.skip.2.symm] at hz

/-- The core block of the detour edge contains z by confinement.
Different blocks can meet there only if z is a compulsory gate. -/
theorem Move.inside [Finite V] (h : Move G T x y z m u v) (ht : T.IsAcyclic)
    (hle : T ≤ G) (hs : Block (core G x y) S) (hz : z ∈ S) :
    u ∈ S ∧ v ∈ S ∧ m ∈ S := by
  obtain ⟨R,hr,hu,hv⟩ := edge_block h.edge
  obtain ⟨p,hp,hzp⟩ := h.through ht
  have hzr := hr.stays hle hu hv hp z hzp
  have he : S = R := by
    by_contra hn
    obtain ⟨a,b,ha⟩ := hs.passage
    rcases ha.contact hr hn hz hzr with h'|h'
    · exact h.bypass (h'.symm ▸ ha.required.1)
    · exact h.bypass (h'.symm ▸ ha.required.2)
  subst R
  obtain ⟨q,hq,hm⟩ := h.early.2.2
  exact ⟨hu,hv,hs.stays hle hz hu hq m hm⟩

end PathPrinting.Blocks
