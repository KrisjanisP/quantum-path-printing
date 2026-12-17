module

public import PathPrinting.RailPoint

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n : ℕ}

private theorem tag_inj_of_source_eq {x : Board r q b} {u u' v w : Point r q n}
    (hv : (graph x).Adj u v) (hw : (graph x).Adj u' w) :
    u = u' → tag u v = tag u' w → v = w := by
  rcases adj.mp hv with hv | hv <;> rcases adj.mp hw with hw | hw <;>
    cases hv <;> cases hw <;> simp [hub, rail, tag]
  -- The parent index is the quotient by two, and a child tag records the remainder.
  case inl.inl.fork.fork =>
    intro hs hu he
    refine ⟨hs, Fin.ext ?_⟩
    have := congrArg Fin.val hu
    split_ifs at he <;> omega
  case inr.inr.fork.fork =>
    intro hs hchild _
    refine ⟨hs, Fin.ext ?_⟩
    have := congrArg Fin.val hchild
    omega
  case inl.inr.fork.fork | inr.inl.fork.fork =>
    intro _ _ he
    split_ifs at he <;> omega
  -- A leaf cannot have a child, and its dock tag differs from the parent tag.
  case inl.inl.fork.dock =>
    rename_i row
    intro _ hu
    have := congrArg Fin.val hu
    have := leaf_range row
    omega
  case inl.inl.dock.fork =>
    rename_i row _ _ _ _ _
    intro _ hu
    have := congrArg Fin.val hu
    have := leaf_range row
    omega
  case inl.inr.dock.fork | inr.inl.fork.dock =>
    intro _ _ he
    split_ifs at he
    omega
  case inl.inl.dock.dock =>
    intro hs hleaf
    exact ⟨leaf_inj hleaf, congrArg (endAt q) hs⟩
  -- Along a step, the row and column recover the digit and addition is cancellable.
  case inl.inl.step.step =>
    rintro rfl rfl rfl
    simp
  case inr.inr.step.step =>
    rintro rfl rfl ha
    exact ⟨rfl, rfl, add_right_cancel ha⟩
  -- A dock points out of the rail; a step with that tag would cross its boundary.
  case inl.inr.step.dock | inr.inl.dock.step =>
    intro _ hj _
    by_contra hs
    have hs' := Bool.eq_true_of_not_eq_false hs
    simp [endAt, Fin.ext_iff, hs'] at hj
    omega
  case inr.inr.dock.step | inr.inr.step.dock =>
    intro _ hj _
    by_contra hs
    have hs' := Bool.eq_false_of_not_eq_true hs
    simp [endAt, Fin.ext_iff, hs'] at hj
  -- The side is recovered from the tag even if q = 0 and the ends coincide.
  case inr.inr.dock.dock =>
    rintro rfl _ he
    refine ⟨?_, rfl⟩
    split_ifs at he <;> simp_all

theorem tag_inj {x : Board r q b} {u v w : Point r q n}
    (hv : (graph x).Adj u v) (hw : (graph x).Adj u w)
    (he : tag u v = tag u w) : v = w :=
  tag_inj_of_source_eq hv hw rfl he

end PathPrinting.Hidden.Rail
