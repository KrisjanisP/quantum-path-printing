module

public import PathPrinting.BallScore

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open GraphFlow Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {N : Net V G.edgeSet} {x y : V} {e : G.edgeSet} {H ε a : ℝ}

theorem large_blocks (ho : IsOrientation G N) (hne : x ≠ y) (hh : 0 < H)
    (he : ε < 1/24) (ha : Accurate (G.deleteEdges {e.val}) x y H ε a)
    (hl : a ≤ 5/12) :
    ∀ z, UnitFlow N x y z → z e = 0 → H < energy z := by
  have hs : H / (H + H) = (1 : ℝ) / 2 := by
    field_simp
    ring
  have hscore : a + ε < H / (H + H) := by rw [hs]; linarith
  obtain ⟨L, hL, hres⟩ := ha.strict hh hne hh hscore
  intro z hz hzero
  exact hL.trans_le ((resistanceGE_delete_iff G N ho hne (hh.trans hL) e).mp hres z hz hzero)

theorem small_flow (ho : IsOrientation G N) (hne : x ≠ y) (hh : 0 < H)
    (he : ε < 1/24) (ha : Accurate (G.deleteEdges {e.val}) x y H ε a)
    (hs : 5/12 < a) :
    ∃ z, UnitFlow N x y z ∧ z e = 0 ∧ energy z < 2*H := by
  by_contra! h
  have hp : 0 < 2 * H := by positivity
  have hr : ResistanceGE (G.deleteEdges {e.val}) x y (2*H) :=
    (resistanceGE_delete_iff G N ho hne hp e).mpr h
  have hu := ha.upper hh hp hr
  have hs' : H / (H + 2*H) = (1 : ℝ) / 3 := by
    field_simp
    ring
  rw [hs'] at hu
  linarith

theorem large_of_block (ho : IsOrientation G N) (hne : x ≠ y) (hh : 0 < H)
    (he : ε < 1/24) (ha : Accurate (G.deleteEdges {e.val}) x y H ε a)
    (hb : ∀ z, UnitFlow N x y z → z e = 0 → 2*H ≤ energy z) :
    a ≤ 5/12 := by
  by_contra! hs
  obtain ⟨z, hz, hzero, henergy⟩ := small_flow ho hne hh he ha hs
  exact (not_lt_of_ge (hb z hz hzero)) henergy

end PathPrinting.Electrical
