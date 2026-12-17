module

public import PathPrinting.Layout

@[expose] public section
namespace PathPrinting.Physical
open Slots

abbrev Loc (p q : ℕ) := Fin (2^p) ⊕ Fin (2^(p+q))

def auxiliary {p q : ℕ} : Loc p q → Bool
  | .inl _ => false
  | .inr _ => true

/-- Local indices can be assigned arbitrarily within each vertex and
branch. The reciprocal oracle must refer to the chosen assignment. -/
structure Wiring {V A E D : Type} (L : Slots.Layout V A E D) (p q : ℕ) where
  index : Idx A E D ≃ V × Loc p q
  owner : ∀ i, (index i).1 = L.owner i
  aux : ∀ i, auxiliary (index i).2 = L.isAux i

variable {V A E D : Type} {L : Slots.Layout V A E D} {p q : ℕ}

theorem Wiring.vertex (e : Wiring L p q) (v : V) (j : Loc p q) :
    L.owner (e.index.symm (v,j)) = v := by
  rw [← e.owner,Equiv.apply_symm_apply]

theorem Wiring.branch (e : Wiring L p q) (v : V) (j : Loc p q) :
    L.isAux (e.index.symm (v,j)) = auxiliary j := by
  rw [← e.aux,Equiv.apply_symm_apply]

end PathPrinting.Physical
