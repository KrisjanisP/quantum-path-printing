module

public import PathPrinting.ArborSelector

@[expose] public section

namespace PathPrinting.Physical.Selector

variable {n u p : ℕ} (h : n ≤ 2 ^ u)

theorem pick_lead (x : Request (Fin n) p) :
    pick n (Fin.castLE h x.1, true, zero u, digits p x.2) =
      joined (indexLabel h) p x := by
  have hx : (Fin.castLE h x.1).val < n := x.1.isLt
  simp only [pick, hx, decide_true, Bool.and_self, ite_true]
  rfl

theorem pick_indexed (x : Request (Fin n) p) :
    pick n (Fin.castLE h x.1, true, zero u, digits p x.2) =
      joined (indexLabel h) p ((Adapter.indexed h p).first x) :=
  pick_lead h x

theorem pick_indexedList (x : Request (Fin n) p) :
    pick n (Fin.castLE h x.1, true, zero u, digits p x.2) =
      joined (indexLabel h) p ((Adapter.indexedList h p).first x) :=
  pick_lead h x

def candidate (y : Word (1 + u)) : Fin (2 ^ u) :=
  indexBits u ((SeedWalk.joinDigits 1 u).symm y).2

def flag (y : Word (1 + u)) : Bool :=
  ((SeedWalk.joinDigits 1 u).symm y).1 0

theorem candidate_bit (y : Word (1 + u)) (i : Fin u) :
    (candidate y).val.testBit i.val = y (Fin.natAdd 1 i) := by
  rw [← indexBits_symm_testBit, candidate, Equiv.symm_apply_apply]
  rfl

theorem flag_bit (y : Word (1 + u)) :
    flag y = y (Fin.castAdd u (0 : Fin 1)) := rfl

theorem pick_rest (x : Request (Fin n) p) (y : Word (1 + u)) (j : Fin (2 ^ p)) :
    pick n (candidate y, flag y, indexLabel h x.1, digits p j) =
      joined (indexLabel h) p ((Adapter.indexedList h p).rest x y j) := by
  change SeedWalk.joinDigits u p
    (if flag y && decide ((candidate y).val < n) then digits u (candidate y)
      else indexLabel h x.1, digits p j) =
    SeedWalk.joinDigits u p (indexLabel h ((readFlag h y).getD x.1), digits p j)
  have hr : readFlag h y =
      if flag y then
        if hy : (candidate y).val < n then some ⟨(candidate y).val, hy⟩ else none
      else none := rfl
  by_cases hf : flag y = true <;> by_cases hy : (candidate y).val < n <;>
    simp [hr, hf, hy, indexLabel, digits]

/-- Matrix addresses place the selected column before the unchanged row. -/
def matrix : Fin n × Fin n ↪ Word (u + u) where
  toFun x := joined (indexLabel h) u (x.2, Fin.castLE h x.1)
  inj' := by
    intro x y he
    have hp := (joined (indexLabel h) u).injective he
    exact Prod.ext ((Fin.castLEEmb h).injective (congrArg Prod.snd hp)) (congrArg Prod.fst hp)

theorem pick_indexedBit (fallback : Fin n) (x : Request (Fin n) u) :
    pick n (x.2, true, indexLabel h fallback, indexLabel h x.1) =
      matrix h ((Adapter.indexedBit h fallback).first x) := by
  change SeedWalk.joinDigits u u
    (if true && decide (x.2.val < n) then digits u x.2 else indexLabel h fallback,
      indexLabel h x.1) =
    SeedWalk.joinDigits u u (indexLabel h ((Adapter.column x.2).getD fallback), indexLabel h x.1)
  by_cases hx : x.2.val < n <;> simp [Adapter.column, hx, indexLabel, digits]

end PathPrinting.Physical.Selector
