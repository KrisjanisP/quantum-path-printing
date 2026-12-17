module

public import PathPrinting.StatePool

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Recipe

variable {P : Pricing} {X : Type} {W : Finset (Recipe P X)}
variable {t u : Recipe P X}

inductive Child : Recipe P X → Recipe P X → Prop where
  | reserve (w : ℕ) (t : Recipe P X) : Child t (.reserve w t)
  | ask {Y : Type} (p : PMF Y) (w : ℕ) (ok : P Y p w)
      (k : Y → Recipe P X) (x : Y) (hx : x ∈ p.support) :
      Child (k x) (.ask p w ok k)

theorem child_wellFounded : WellFounded (@Child P X) := by
  constructor
  intro t
  induction t with
  | stop a =>
    constructor
    intro y h
    cases h
  | reserve w t ih =>
    constructor
    intro y h
    cases h
    exact ih
  | ask p w ok k ih =>
    constructor
    intro y h
    cases h with
    | ask _ _ _ _ x hx => exact ih x

theorem child_transGen_irrefl (t : Recipe P X) : ¬ Relation.TransGen Child t t :=
  @Std.Irrefl.irrefl _ _ child_wellFounded.transGen.irrefl t

theorem Covered.root (h : t.Covered W) : t ∈ W := by
  cases t with
  | stop => exact h
  | reserve => exact h.1
  | ask => exact h.1

private theorem covered_erase_of_transGen (h : u.Covered W)
    (ht : Relation.TransGen Child u t) : u.Covered (W.erase t) := by
  induction u with
  | stop a =>
    exact Finset.mem_erase.mpr ⟨by
      intro e
      subst t
      exact child_transGen_irrefl _ ht, h⟩
  | reserve w u ih =>
    refine ⟨Finset.mem_erase.mpr ⟨?_, h.1⟩, ih h.2 ?_⟩
    · intro e
      subst t
      exact child_transGen_irrefl _ ht
    · exact Relation.TransGen.head (Child.reserve w u) ht
  | ask p w ok k ih =>
    refine ⟨Finset.mem_erase.mpr ⟨?_, h.1⟩, ?_⟩
    · intro e
      subst t
      exact child_transGen_irrefl _ ht
    · intro x hx
      exact ih x (h.2 x hx) (Relation.TransGen.head (Child.ask p w ok k x hx) ht)

theorem Covered.erase (h : t.Covered W) (hc : Child u t) : u.Covered (W.erase t) := by
  apply covered_erase_of_transGen _ (Relation.TransGen.single hc)
  cases hc with
  | reserve => exact h.2
  | ask _ _ _ _ x hx => exact h.2 x hx

end PathPrinting.Recipe
