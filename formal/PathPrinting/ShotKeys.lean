module

public import PathPrinting.ShotSwitch

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- Every possible choice of the measured bypass index is covered
before looking at the graph. The row at index zero covers the fallback. -/
abbrev Shelf (m L : ℕ) := Fin (L+3) → Switches m L

noncomputable def shelf (m L : ℕ) (R : Rules) : Shelf m L :=
  fun i => switches m L R (2^i.val)

def slot {K L : ℕ} (h : K ≤ L) (j : Fin (K+3)) : Fin (L+3) :=
  ⟨j.val,by omega⟩

/-- Only these four predicates on the same recorded observations are
visible to the bracket compiler. -/
@[ext] structure Gates (m L : ℕ) where
  more : Datum m L → Bool
  final : Datum m L → Bool
  steer : Datum m L → Bool
  band : Bool → Datum m L → Bool → Triple m → Bool

def gates {m L : ℕ} (k : Switches m L) : Gates m L :=
  ⟨again k,extraJump k,aim k,inBand k⟩

/-- A single supplier of numerical decisions for all sizes and scales.
In particular, no vertex or graph occurs in this interface. -/
@[ext] structure Keys where
  row : ∀ m L : ℕ, Fin (L+3) → Gates m L
  screen : ∀ m : ℕ, Cut m
  amplify : ∀ m : ℕ, Cut m
  keep : ℕ → ℕ

noncomputable def presets (R : Rules) : Keys where
  row m L i := gates (shelf m L R i)
  screen m := balanceCut m (margin R.q R.γ)
  amplify m := rejectCut m R.rate
  keep b := ⌈R.q*b⌉₊

abbrev Control (R : Rules) := {u : Keys // u = presets R}

namespace Control
variable {R : Rules} (c : Control R)

noncomputable def standard (R : Rules) : Control R := ⟨presets R,rfl⟩

theorem eq_standard : c = standard R := Subtype.ext c.property

theorem row_eq (m : ℕ) {K L : ℕ} (h : K ≤ L) (i : Fin (K+3)) :
    c.val.row m L (slot h i) = gates (switches m L R (2^i.val)) := by
  rw [c.property]
  rfl

theorem screen_eq (m : ℕ) : c.val.screen m = balanceCut m (margin R.q R.γ) := by
  rw [c.property]
  rfl

theorem amplify_eq (m : ℕ) : c.val.amplify m = rejectCut m R.rate := by
  rw [c.property]
  rfl

theorem keep_eq (b : Batch) : c.val.keep b.count = b.keep R := by
  rw [c.property]
  rfl

end Control
end PathPrinting.Electrical.Board
